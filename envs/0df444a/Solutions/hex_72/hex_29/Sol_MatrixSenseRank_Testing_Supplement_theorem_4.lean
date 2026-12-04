-- Prove2me | solution 1 for MatrixSenseRank.Testing.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:10:49.006841+00:00
-- url     : https://prove2.me/submissions/ff06dc69-2bb7-46c1-87d0-165cd389f44e

import Mathlib
import Definitions.hex_f9.hex_ed.Def_MatrixSenseRank_Testing_Geometry
import Theorems.hex_8e.hex_f8.Thm_MatrixSenseRank_Testing_Supplement_theorem_15

section
set_option autoImplicit false
open scoped BigOperators Matrix InnerProductSpace

namespace MatrixSenseRank.Testing.Dev.Eq4

open ProjLikeRetr.FixedRank

variable {n m : ℕ}

def ip (X Y : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

lemma ip_eq_trace (X Y : Matrix (Fin n) (Fin m) ℝ) : ip X Y = (Xᵀ * Y).trace := by
  unfold ip Matrix.trace
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]

lemma frob_eq (X : Matrix (Fin n) (Fin m) ℝ) : frobenius X = Real.sqrt (ip X X) := by
  unfold frobenius ip
  simp only [sq]

lemma ip_self_nonneg (X : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ ip X X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ip_orth {d : ℕ} (X Y : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin d) ℝ)
    (h : Y * V * Vᵀ = Y) : ip (X * V) (Y * V) = ip X Y := by
  rw [ip_eq_trace, ip_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, h]

lemma ip_cs (X Y : Matrix (Fin n) (Fin m) ℝ) : ip X Y ≤ Real.sqrt (ip X X) * Real.sqrt (ip Y Y) := by
  have h : ∀ Z W : Matrix (Fin n) (Fin m) ℝ, ip Z W = ∑ p : Fin n × Fin m, Z p.1 p.2 * W p.1 p.2 :=
    fun Z W => by unfold ip; rw [Fintype.sum_prod_type]
  rw [h, h, h]
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : Fin n × Fin m => X p.1 p.2)
    (fun p => Y p.1 p.2)
  simpa only [sq] using this

/-- Weights in `[0,1]` summing to at most `k` cannot beat the `k` largest values. -/
lemma top_k (k : ℕ) (hk : k < m ∨ k = m) (lam c : Fin m → ℝ) (hmono : Antitone lam)
    (hlam : ∀ i, 0 ≤ lam i) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (hc : ∑ i, c i ≤ k) :
    ∑ i, lam i * c i ≤ ∑ i, if i.val < k then lam i else 0 := by
  rcases hk with hk | hk
  swap
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [if_pos (hk ▸ i.isLt)]
    exact mul_le_of_le_one_right (hlam i) (h1 i)
  set t := lam ⟨k, hk⟩ with ht
  have key : ∀ i : Fin m, lam i * c i - (if i.val < k then lam i else 0)
      ≤ t * c i - (if i.val < k then t else 0) := by
    intro i
    by_cases hi : i.val < k
    · rw [if_pos hi, if_pos hi]
      have : t ≤ lam i := hmono (show i ≤ ⟨k, hk⟩ from le_of_lt hi)
      nlinarith [h1 i]
    · rw [if_neg hi, if_neg hi]
      have : lam i ≤ t := hmono (show ⟨k, hk⟩ ≤ i from le_of_not_gt hi)
      nlinarith [h0 i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hcount : (∑ i : Fin m, if i.val < k then t else 0) = t * k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
      rw [Fin.card_filter_val_lt]; omega
    rw [this, mul_comm]
  rw [hcount] at hsum
  have : t * ∑ i, c i ≤ t * k := mul_le_mul_of_nonneg_left hc (hlam _)
  linarith

/-- An isometry spanning the row space. -/
lemma exists_rowIsometry (D : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (d : ℕ) (Q : Matrix (Fin m) (Fin d) ℝ), d = D.rank ∧ Qᵀ * Q = 1 ∧ D * Q * Qᵀ = D := by
  classical
  set L := Matrix.toEuclideanLin Dᵀ with hL
  set W := LinearMap.range L with hW
  set b := stdOrthonormalBasis ℝ W with hb
  set d := Module.finrank ℝ W with hd
  set Q : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i r => (b r : EuclideanSpace ℝ (Fin m)) i
    with hQ
  have hrank : d = D.rank := by
    rw [← Matrix.rank_transpose D, hd, hW, hL]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.rank_eq_finrank_range_toLin Dᵀ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin m), ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
    intro x y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have horth : Qᵀ * Q = 1 := by
    ext r s
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    have h1 := this r s
    rw [Submodule.coe_inner, hinner] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ, Matrix.of_apply, Matrix.one_apply]
    exact h1
  refine ⟨d, Q, hrank, horth, ?_⟩
  have key : Q * Qᵀ * Dᵀ = Dᵀ := by
    ext i j
    have hmem : L (EuclideanSpace.single j 1) ∈ W := LinearMap.mem_range_self _ _
    have hrep := b.sum_repr ⟨_, hmem⟩
    have hco : ∀ i', (L (EuclideanSpace.single j (1:ℝ))) i' = Dᵀ i' j := by
      intro i'
      rw [hL, Matrix.toLpLin_apply]
      simp [Matrix.mulVec_single_one, Matrix.col]
    have := congrArg (fun z : W => (z : EuclideanSpace ℝ (Fin m)) i) hrep
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [hco] at this
    rw [← this, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [b.repr_apply_apply, Submodule.coe_inner, hinner, Matrix.mul_apply, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.transpose_apply Q, hco]
    rfl
  have := congrArg Matrix.transpose key
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using this

lemma isometry_weights {d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ) (h : Qᵀ * Q = 1) :
    (∀ i, ∑ r, Q i r ^ 2 ≤ 1) ∧ ∑ i, ∑ r, Q i r ^ 2 = d := by
  constructor
  · intro i
    set P := Q * Qᵀ with hP
    have hPP : P * P = P := by
      rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, h, Matrix.one_mul]
    have hsym : ∀ a b, P a b = P b a := by
      intro a b
      simp [hP, Matrix.mul_apply, mul_comm]
    have hii : P i i = ∑ r, Q i r ^ 2 := by
      simp [hP, Matrix.mul_apply, sq]
    have h2 : P i i ^ 2 ≤ P i i := by
      have h3 : (P * P) i i = ∑ a, P i a ^ 2 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [hsym a i, sq]
      rw [hPP] at h3
      conv_rhs => rw [h3]
      exact Finset.single_le_sum (f := fun a => P i a ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [← hii]
    nlinarith
  · rw [Finset.sum_comm]
    have : ∀ r, ∑ i, Q i r ^ 2 = 1 := by
      intro r
      have := congrFun (congrFun h r) r
      simpa [Matrix.mul_apply, sq] using this
    simp [this]

end MatrixSenseRank.Testing.Dev.Eq4

namespace MatrixSenseRank.Testing

end MatrixSenseRank.Testing

end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval Matrix

namespace MatrixSenseRank.Testing.Supplement.Dev.T4

open MatrixSenseRank.Testing.Dev.Eq4

local notation "γ" => gaussianReal 0 1

instance pn_prob : IsProbabilityMeasure productNormal := by
  unfold productNormal
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- Resampling the two Gaussian factors given their product, with explicit uniform randomness. -/
lemma resample : ∃ Φ : ℝ × I → ℝ × ℝ, Measurable Φ ∧
    MeasurePreserving Φ (productNormal.prod volume) (Measure.prod γ γ) ∧
    ∀ᵐ q ∂productNormal.prod (volume : Measure I), (Φ q).1 * (Φ q).2 = q.1 := by
  set X : ℝ × ℝ → ℝ := fun p => p.1 * p.2 with hX
  have hXm : Measurable X := by simp only [hX]; fun_prop
  set κ := condDistrib (fun p : ℝ × ℝ => p) X (Measure.prod γ γ) with hκ
  obtain ⟨F, hF, hFκ⟩ := κ.exists_measurable_map_eq_unitInterval
  set Φ : ℝ × I → ℝ × ℝ := fun q => F q.1 q.2 with hΦ
  have hΦm : Measurable Φ := hF
  have hpair : Measurable (fun q : ℝ × I => (q.1, Φ q)) := measurable_fst.prodMk hΦm
  have hD : Measure.map X (Measure.prod γ γ) = productNormal := rfl
  have h1 : Measure.map (fun q : ℝ × I => (q.1, Φ q)) (productNormal.prod volume)
      = Measure.map (fun p => (X p, p)) (Measure.prod γ γ) := by
    have h2 : Measure.map X (Measure.prod γ γ) ⊗ₘ condDistrib (fun p : ℝ × ℝ => p) X
        (Measure.prod γ γ) = Measure.map (fun p => (X p, p)) (Measure.prod γ γ) :=
      compProd_map_condDistrib aemeasurable_id
    rw [hD, ← hκ] at h2
    rw [← h2]
    ext s hs
    rw [Measure.map_apply hpair hs, Measure.compProd_apply hs, Measure.prod_apply (hpair hs)]
    refine lintegral_congr fun x => ?_
    have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
    rw [← hFκ x, Measure.map_apply hFx (measurable_prodMk_left hs)]
    rfl
  have h3 : Measurable (fun p : ℝ × ℝ => (X p, p)) := hXm.prodMk measurable_id
  refine ⟨Φ, hΦm, ⟨hΦm, ?_⟩, ?_⟩
  · have := congrArg (Measure.map Prod.snd) h1
    rw [Measure.map_map measurable_snd hpair, Measure.map_map measurable_snd h3] at this
    exact this.trans Measure.map_id
  · have hset : MeasurableSet {r : ℝ × (ℝ × ℝ) | r.2.1 * r.2.2 = r.1} :=
      measurableSet_eq_fun (by fun_prop) measurable_fst
    have h4 : ∀ᵐ r ∂Measure.map (fun p => (X p, p)) (Measure.prod γ γ), r.2.1 * r.2.2 = r.1 :=
      (ae_map_iff h3.aemeasurable hset).mpr (Filter.Eventually.of_forall fun p => rfl)
    rw [← h1] at h4
    exact (ae_map_iff hpair.aemeasurable hset).mp h4

variable {n T : ℕ}

noncomputable abbrev Un (n : ℕ) : Measure (Fin n → I) := Measure.pi (fun _ => volume)

noncomputable abbrev Dn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => productNormal)

noncomputable abbrev Gn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => γ)

/-- The vector version of the resampling. -/
lemma resample_vec (n : ℕ) : ∃ Ψ : (Fin n → ℝ) × (Fin n → I) → (Fin n → ℝ) × (Fin n → ℝ),
    MeasurePreserving Ψ ((Dn n).prod (Un n)) ((Gn n).prod (Gn n)) ∧
    ∀ᵐ q ∂(Dn n).prod (Un n), ∀ i, (Ψ q).1 i * (Ψ q).2 i = q.1 i := by
  obtain ⟨Φ, hΦm, hΦ, hae⟩ := resample
  have m1 := measurePreserving_arrowProdEquivProdArrow ℝ I (Fin n)
    (fun _ => productNormal) (fun _ => volume)
  have m2 : MeasurePreserving (fun (z : Fin n → ℝ × I) i => Φ (z i))
      (Measure.pi (fun _ => productNormal.prod volume)) (Measure.pi (fun _ => Measure.prod γ γ)) :=
    measurePreserving_pi _ _ (fun _ => hΦ)
  have m3 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)
  have m := m3.comp (m2.comp (m1.symm _))
  refine ⟨_, m, ?_⟩
  have h : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => productNormal.prod (volume : Measure I)),
      ∀ i, (Φ (z i)).1 * (Φ (z i)).2 = (z i).1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => productNormal.prod (volume : Measure I))
      i).quasiMeasurePreserving.ae hae
  exact (m1.symm _).quasiMeasurePreserving.ae h

/-- One resampled sample has the law of the matrix experiment with a diagonal target. -/
lemma one_sample (n : ℕ) : ∃ Θ : ((Fin n → ℝ) × ℝ) × (Fin n → I) → Observation n n,
    Measurable Θ ∧ ∀ w : Fin n → ℝ,
      Measure.map Θ ((vectorObservationLaw w).prod (Un n))
        = observationLaw γ (Matrix.diagonal w) := by
  obtain ⟨Ψ, hΨ, hae⟩ := resample_vec n
  set M : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → Mat n n := fun r => measurement r.1.1 r.1.2 with hM
  have hMm : Measurable M := by
    have h2 : Measurable (fun r : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        fun i j => r.1.1 i * r.1.2 j) := by fun_prop
    have hc : Continuous (Matrix.of : (Fin n → Fin n → ℝ) → Mat n n) := continuous_id
    exact hc.measurable.comp h2
  set Θ : ((Fin n → ℝ) × ℝ) × (Fin n → I) → Observation n n :=
    fun q => (M (Ψ (q.1.1, q.2), 0), q.1.2) with hΘ
  have hΨm := hΨ.measurable
  have hΘm : Measurable Θ := by
    have h1 : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → I) =>
        ((Ψ (q.1.1, q.2), (0 : ℝ)) : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)) :=
      (hΨm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        measurable_const
    exact (hMm.comp h1).prodMk (measurable_snd.comp measurable_fst)
  refine ⟨Θ, hΘm, fun w => ?_⟩
  set h : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun q => (q.1, linearLabel w q) with hh
  have hm : Measurable h := by
    simp only [hh]
    unfold linearLabel
    fun_prop
  have hlaw : vectorObservationLaw w = Measure.map h ((Dn n).prod γ) := rfl
  have : IsProbabilityMeasure (Measure.map h ((Dn n).prod γ)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  -- reorder `((x, noise), u)` into `((x, u), noise)`
  have r1 := measurePreserving_prodAssoc (Dn n) γ (Un n)
  have r2 : MeasurePreserving (Prod.map id Prod.swap)
      ((Dn n).prod (Measure.prod γ (Un n))) ((Dn n).prod ((Un n).prod γ)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have r3 := (measurePreserving_prodAssoc (Dn n) (Un n) γ).symm _
  have r4 : MeasurePreserving (Prod.map Ψ id) (((Dn n).prod (Un n)).prod γ)
      (((Gn n).prod (Gn n)).prod γ) := hΨ.prod (MeasurePreserving.id _)
  have r := r4.comp (r3.comp (r2.comp r1))
  have hobs : observationLaw γ (Matrix.diagonal w)
      = Measure.map (matrixObservation (Matrix.diagonal w)) (((Gn n).prod (Gn n)).prod γ) := rfl
  have hmo : Measurable (matrixObservation (n := n) (m := n) (Matrix.diagonal w)) := by
    have e : matrixObservation (n := n) (m := n) (Matrix.diagonal w)
        = fun r => (M r, (∑ i, ∑ j, Matrix.diagonal w i j * (r.1.1 i * r.1.2 j)) + r.2) := rfl
    rw [e]
    refine hMm.prodMk ?_
    fun_prop
  rw [hobs, ← r.map_eq, Measure.map_map hmo r.measurable, hlaw]
  have hprod : (Measure.map h ((Dn n).prod γ)).prod (Un n)
      = Measure.map (Prod.map h id) (((Dn n).prod γ).prod (Un n)) := by
    rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rw [hprod, Measure.map_map hΘm (hm.prodMap measurable_id)]
  refine Measure.map_congr ?_
  have hae' : ∀ᵐ q ∂((Dn n).prod γ).prod (Un n),
      ∀ i, (Ψ (q.1.1, q.2)).1 i * (Ψ (q.1.1, q.2)).2 i = q.1.1 i := by
    have p := (r3.comp (r2.comp r1))
    have h1 : ∀ᵐ s ∂((Dn n).prod (Un n)).prod γ,
        ∀ i, (Ψ s.1).1 i * (Ψ s.1).2 i = s.1.1 i :=
      (measurePreserving_fst (μ := (Dn n).prod (Un n)) (ν := γ)).quasiMeasurePreserving.ae hae
    exact p.quasiMeasurePreserving.ae h1
  filter_upwards [hae'] with q hq
  refine Prod.ext rfl ?_
  show (∑ i, w i * q.1.1 i) + q.1.2
      = (∑ i, ∑ j, Matrix.diagonal w i j
          * ((Ψ (q.1.1, q.2)).1 i * (Ψ (q.1.1, q.2)).2 j)) + q.1.2
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, hq i]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- A matrix test turns into a test for the linear problem with the same acceptance. -/
lemma simulate (test : StatisticalTest (Observation n n) T) :
    ∃ test' : StatisticalTest ((Fin n → ℝ) × ℝ) T,
      ∀ w : Fin n → ℝ, acceptance test' (vectorObservationLaw w)
        = acceptance test (observationLaw γ (Matrix.diagonal w)) := by
  have : IsMarkovKernel test.val := test.property
  obtain ⟨Θ, hΘ, hlaw⟩ := one_sample n
  set ν : Measure (Fin T → Fin n → I) := Measure.pi (fun _ => Un n) with hν
  set Φ : (Fin T → (Fin n → ℝ) × ℝ) × (Fin T → Fin n → I) → (Fin T → Observation n n) :=
    fun q t => Θ (q.1 t, q.2 t) with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_pi_iff.mpr fun t => hΘ.comp ?_
    exact ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  set K : Kernel (Fin T → (Fin n → ℝ) × ℝ) Bool :=
    (test.val.comap Φ hΦm) ∘ₖ (Kernel.id ×ₖ Kernel.const _ ν) with hK
  have hKm : IsMarkovKernel K := by rw [hK]; infer_instance
  refine ⟨⟨K, hKm⟩, fun w => ?_⟩
  have haccm : Measurable test.accept := by
    unfold StatisticalTest.accept
    exact (test.val.measurable_coe (measurableSet_singleton true)).ennreal_toReal
  have hacc0 : ∀ s, 0 ≤ test.accept s := fun _ => ENNReal.toReal_nonneg
  have hacc1 : ∀ s, test.accept s ≤ 1 := by
    intro s
    unfold StatisticalTest.accept
    have h : test.val s {true} ≤ 1 := prob_le_one
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have hacc : ∀ s, StatisticalTest.accept ⟨K, hKm⟩ s = ∫ u, test.accept (Φ (s, u)) ∂ν := by
    intro s
    have hm : Measurable (fun u => test.val (Φ (s, u)) {true}) :=
      (test.val.measurable_coe (measurableSet_singleton true)).comp
        (hΦm.comp measurable_prodMk_left)
    have e : K s {true} = ∫⁻ u, test.val (Φ (s, u)) {true} ∂ν := by
      rw [hK, Kernel.comp_apply' _ _ _ (measurableSet_singleton true), Kernel.prod_apply,
        Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
        lintegral_map (Kernel.measurable_coe _ (measurableSet_singleton true))
          measurable_prodMk_left]
      rfl
    show (K s {true}).toReal = _
    rw [e, ← integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun u => measure_lt_top _ _)]
    rfl
  have hh : Measurable (fun q : (Fin n → ℝ) × ℝ => (q.1, linearLabel w q)) := by
    unfold linearLabel
    fun_prop
  have : IsProbabilityMeasure (vectorObservationLaw w) :=
    Measure.isProbabilityMeasure_map (μ := (Dn n).prod γ) hh.aemeasurable
  have m1 := measurePreserving_arrowProdEquivProdArrow ((Fin n → ℝ) × ℝ) (Fin n → I) (Fin T)
    (fun _ => vectorObservationLaw w) (fun _ => Un n)
  have mΘ : MeasurePreserving Θ ((vectorObservationLaw w).prod (Un n))
      (observationLaw γ (Matrix.diagonal w)) := ⟨hΘ, hlaw w⟩
  have : IsProbabilityMeasure (observationLaw γ (Matrix.diagonal w)) := by
    rw [← hlaw w]
    exact Measure.isProbabilityMeasure_map hΘ.aemeasurable
  have m2 : MeasurePreserving (fun (z : Fin T → ((Fin n → ℝ) × ℝ) × (Fin n → I)) t => Θ (z t))
      (Measure.pi (fun _ => (vectorObservationLaw w).prod (Un n)))
      (Measure.pi (fun _ => observationLaw γ (Matrix.diagonal w))) :=
    measurePreserving_pi _ _ (fun _ => mΘ)
  have m := m2.comp (m1.symm _)
  have hp1 : IsProbabilityMeasure (Measure.pi (fun _ : Fin T => vectorObservationLaw w)) := by
    infer_instance
  have hp2 : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hint : Integrable (fun q => test.accept (Φ q))
      ((Measure.pi (fun _ : Fin T => vectorObservationLaw w)).prod ν) := by
    refine Integrable.of_bound (haccm.comp hΦm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hacc0 _)]
    exact hacc1 _
  have hs0 : SigmaFinite (vectorObservationLaw w) := IsFiniteMeasure.toSigmaFinite _
  have e1 := integral_prod (fun q => test.accept (Φ q)) hint
  have e2 : ∫ s, test.accept s ∂Measure.pi (fun _ : Fin T => observationLaw γ (Matrix.diagonal w))
      = ∫ q, test.accept (Φ q) ∂(Measure.pi (fun _ : Fin T => vectorObservationLaw w)).prod ν := by
    rw [← m.map_eq, integral_map m.measurable.aemeasurable haccm.aestronglyMeasurable]
    rfl
  unfold acceptance
  simp only [hacc]
  exact (e2.trans e1).symm

/-! ### Geometry of diagonal matrices -/

lemma frob_diag (w : Fin n → ℝ) : frobenius (Matrix.diagonal w) = vectorNorm w := by
  unfold frobenius vectorNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma rank_diag (w : Fin n → ℝ) (k : ℕ) (h : IsSparse k w) : (Matrix.diagonal w).rank ≤ k := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  exact h

lemma frob_sq_sub (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobenius (A - B) ^ 2 = ip A A - 2 * ip A B + ip B B := by
  rw [frob_eq, Real.sq_sqrt (ip_self_nonneg _)]
  unfold ip
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply]
  ring

/-- Distance to sparsity is at most the distance of `diag w` to any unit matrix of rank `≤ k`. -/
lemma sparse_le (w : Fin n → ℝ) (hw : vectorNorm w = 1) (k : ℕ) (hk : k < n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.rank ≤ k) (hBf : frobenius B = 1) :
    sparseDistance k w ≤ frobenius (Matrix.diagonal w - B) := by
  set A := Matrix.diagonal w with hA
  have hw2 : ∑ i, w i ^ 2 = 1 := by
    unfold vectorNorm at hw
    exact Real.sqrt_eq_one.mp hw
  have hAA : ip A A = 1 := by
    have : frobenius A = 1 := by rw [hA, frob_diag, hw]
    rw [frob_eq] at this
    exact Real.sqrt_eq_one.mp this
  have hBB : ip B B = 1 := by
    rw [frob_eq] at hBf
    exact Real.sqrt_eq_one.mp hBf
  obtain ⟨d, Q, hd, hQ, hBQ⟩ := exists_rowIsometry B
  obtain ⟨hc1, hcsum⟩ := isometry_weights Q hQ
  set c : Fin n → ℝ := fun i => ∑ r, Q i r ^ 2 with hc
  have hAQ : ip (A * Q) (A * Q) = ∑ i, w i ^ 2 * c i := by
    unfold ip
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hA, Matrix.diagonal_mul]
    ring
  set π0 := Tuple.sort (fun i => -(w i ^ 2)) with hπ0
  have hmono : Antitone (fun i => w (π0 i) ^ 2) := by
    intro a b hab
    have := Tuple.monotone_sort (fun i => -(w i ^ 2)) hab
    simp only [Function.comp, ← hπ0] at this
    exact neg_le_neg_iff.mp this
  have hcπ0 : ∑ i, c (π0 i) ≤ k := by
    rw [Equiv.sum_comp π0 c]
    have e : ∑ i, c i = d := hcsum
    rw [e, hd]
    exact_mod_cast hB
  have htop := top_k k (Or.inl hk) (fun i => w (π0 i) ^ 2) (fun i => c (π0 i)) hmono
    (fun _ => sq_nonneg _) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i => hc1 (π0 i)) hcπ0
  rw [Equiv.sum_comp π0 (fun i => w i ^ 2 * c i)] at htop
  set S : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => i.val < k)).image π0 with hS
  have hSsum : ∑ i ∈ S, w i ^ 2 = ∑ i : Fin n, if i.val < k then w (π0 i) ^ 2 else 0 := by
    rw [hS, Finset.sum_image (fun a _ b _ e => π0.injective e), Finset.sum_filter]
  have hScard : S.card ≤ k := by
    refine Finset.card_image_le.trans ?_
    rw [Fin.card_filter_val_lt]
    exact min_le_right _ _
  set s := ∑ i ∈ S, w i ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hip : ip A B ≤ Real.sqrt s := by
    rw [← ip_orth A B Q hBQ]
    refine (ip_cs _ _).trans ?_
    rw [ip_orth B B Q hBQ, hBB, Real.sqrt_one, mul_one, hAQ]
    exact Real.sqrt_le_sqrt (htop.trans (le_of_eq hSsum.symm))
  set v : Fin n → ℝ := fun i => if i ∈ S then w i else 0 with hv
  have hvs : IsSparse k v := by
    unfold IsSparse
    refine le_trans (Finset.card_le_card fun i hi => ?_) hScard
    have := (Finset.mem_filter.mp hi).2
    by_contra h
    exact this (if_neg h)
  have hdist : vectorNorm (w - v) ^ 2 = 1 - s := by
    unfold vectorNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have e : ∀ i, (w - v) i ^ 2 = w i ^ 2 - if i ∈ S then w i ^ 2 else 0 := by
      intro i
      simp only [Pi.sub_apply, hv]
      split_ifs <;> ring
    simp only [e]
    rw [Finset.sum_sub_distrib, hw2, Finset.sum_ite_mem, Finset.univ_inter]
  have hAB : frobenius (A - B) ^ 2 = 2 - 2 * ip A B := by
    rw [frob_sq_sub, hAA, hBB]
    ring
  have hle : sparseDistance k w ≤ vectorNorm (w - v) := by
    unfold sparseDistance
    refine csInf_le ⟨0, ?_⟩ ⟨v, hvs, by rw [hw, div_one]⟩
    rintro x ⟨a, _, rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine hle.trans ?_
  have hn0 : 0 ≤ frobenius (A - B) := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (show 0 ≤ vectorNorm (w - v) from Real.sqrt_nonneg _) hn0).mp ?_
  rw [hdist, hAB]
  have h1 := Real.sq_sqrt hs0
  nlinarith [sq_nonneg (1 - Real.sqrt s)]

lemma rank_far (w : Fin n → ℝ) (hw : vectorNorm w = 1) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < n)
    (ε : ℝ) (hε : ε < sparseDistance k w) :
    ε ≤ rankDistance k (Matrix.diagonal w) := by
  unfold rankDistance
  refine le_csInf (Set.Nonempty.image _ ?_) ?_
  · have i0 : Fin n := ⟨0, by omega⟩
    set e : Fin n → ℝ := Pi.single i0 1 with he
    have hef : frobenius (Matrix.diagonal e) = 1 := by
      rw [frob_diag]
      unfold vectorNorm
      rw [Real.sqrt_eq_one, Finset.sum_eq_single i0]
      · simp [he]
      · intro j _ hj; simp [he, hj]
      · simp
    have hes : IsSparse k e := by
      unfold IsSparse
      refine le_trans (Finset.card_le_card (t := {i0}) fun i hi => ?_) (by simpa using hk1)
      have := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_singleton]
      by_contra h
      exact this (by simp [he, h])
    exact ⟨Matrix.diagonal e, rank_diag e k hes, hef⟩
  · rintro x ⟨B, ⟨hBr, hBf⟩, rfl⟩
    exact (hε.trans_le (sparse_le w hw k hk B hBr hBf)).le

end MatrixSenseRank.Testing.Supplement.Dev.T4

namespace MatrixSenseRank.Testing.Supplement

theorem chk_theorem_4 :
    ∃ c : ℝ, 0 < c ∧ ∃ (k₀ : ℕ) (N : ℕ → ℕ), 4 ≤ k₀ ∧
      ∀ k n : ℕ, k₀ ≤ k → max (k + 1) (N k) ≤ n →
        ∀ ε : ℝ, 0 < ε → ε ≤ accuracyScale k →
          ∀ (T : ℕ) (test : StatisticalTest (Observation n n) T),
            RankGuarantee test (observationLaw (gaussianReal 0 1)) k ε ((9 : ℝ) / 10) →
              Real.exp (c * k) ≤ T := by
  obtain ⟨c, hc, k0, N, hk0, h⟩ := MatrixSenseRank.Testing.Supplement.theorem_15
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 * c, mul_pos hlog hc, k0, N, hk0, ?_⟩
  intro k n hk hn ε hε0 hε T test hG
  have hk4 : 4 ≤ k := le_trans hk0 hk
  have hkn : k < n := le_trans (le_max_left _ _) hn
  have e : Real.exp (Real.log 2 * c * k) = (2 : ℝ) ^ (c * k) := by
    rw [Real.rpow_def_of_pos two_pos, mul_assoc]
  rw [e]
  obtain ⟨test', hsim⟩ := Dev.T4.simulate test
  refine h k n hk hn ε hε0 hε T test' fun w hw => ?_
  have hf : frobenius (Matrix.diagonal w) = 1 := by rw [Dev.T4.frob_diag, hw]
  have hA := hG (Matrix.diagonal w) hf trivial
  refine ⟨fun hs => ?_, fun hfar => ?_⟩
  · rw [hsim]
    exact hA.1 (Dev.T4.rank_diag w k hs)
  · rw [hsim]
    have := hA.2 (Dev.T4.rank_far w hw k (by omega) hkn ε hfar)
    linarith

end MatrixSenseRank.Testing.Supplement

end

theorem solution : type_of% @MatrixSenseRank.Testing.Supplement.chk_theorem_4 := @MatrixSenseRank.Testing.Supplement.chk_theorem_4
