-- Prove2me | solution 1 for MatrixSenseRank.Testing.Supplement.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:19:26.960945+00:00
-- url     : https://prove2.me/submissions/56c84db1-ce2f-43db-8918-bb14f5dc297e

import Mathlib
import Definitions.hex_97.hex_76.Def_MatrixSenseRank_Testing_Supplement_Priors

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace MatrixSenseRank.Testing.Supplement.Dev.L7

variable {n : ℕ}

def dot (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

lemma vectorNorm_sq (u : Fin n → ℝ) : vectorNorm u ^ 2 = dot u u := by
  unfold vectorNorm dot
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_unitDirection (g : Fin n → ℝ) (hg : g ≠ 0) :
    dot (unitDirection g) (unitDirection g) = 1 := by
  have hpos : 0 < dot g g := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_self_pos.mpr (by simpa using hi)
  have h2 : vectorNorm g ^ 2 = dot g g := vectorNorm_sq g
  have h3 : dot (unitDirection g) (unitDirection g) = dot g g / vectorNorm g ^ 2 := by
    unfold dot unitDirection
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h2, div_self hpos.ne']

/-- The residual of `h` after projecting on the direction of `g`. -/
noncomputable def resid (g h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => h i - (∑ j, unitDirection g j * h j) * unitDirection g i

lemma secondDirection_eq (g h : Fin n → ℝ) : secondDirection g h = unitDirection (resid g h) := rfl

lemma dot_unit_resid (g h : Fin n → ℝ) (hg : g ≠ 0) : dot (unitDirection g) (resid g h) = 0 := by
  have h1 := dot_unitDirection g hg
  unfold dot at h1 ⊢
  unfold resid
  simp only [mul_sub, Finset.sum_sub_distrib]
  have : ∑ i, unitDirection g i * ((∑ j, unitDirection g j * h j) * unitDirection g i)
      = (∑ j, unitDirection g j * h j) * ∑ i, unitDirection g i * unitDirection g i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h1, mul_one, sub_self]

lemma dot_unit_second (g h : Fin n → ℝ) (hg : g ≠ 0) :
    dot (unitDirection g) (secondDirection g h) = 0 := by
  have h0 := dot_unit_resid g h hg
  rw [secondDirection_eq]
  unfold dot at h0 ⊢
  have : ∑ i, unitDirection g i * unitDirection (resid g h) i
      = (∑ i, unitDirection g i * resid g h i) / vectorNorm (resid g h) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      show unitDirection g i * (resid g h i / vectorNorm (resid g h)) = _
      ring
  rw [this, h0, zero_div]

/-- The closed set that carries the no-prior. -/
def K (n : ℕ) : Set (Mat n n) :=
  {A | A.transpose = A ∧ A * A = (Real.sqrt 2)⁻¹ • A ∧ A.trace = Real.sqrt 2}

lemma isClosed_K : IsClosed (K n) := by
  have h1 : IsClosed {A : Mat n n | A.transpose = A} :=
    isClosed_eq (continuous_id.matrix_transpose) continuous_id
  have h2 : IsClosed {A : Mat n n | A * A = (Real.sqrt 2)⁻¹ • A} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id) (continuous_const_smul _)
  have h3 : IsClosed {A : Mat n n | A.trace = Real.sqrt 2} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  exact h1.inter (h2.inter h3)

lemma outer_mul (u v : Fin n → ℝ) : outer u * outer v = dot u v • Matrix.of fun i j => u i * v j := by
  ext i j
  simp only [Matrix.mul_apply, outer, dot, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma noTarget_mem_K (p : (Fin n → ℝ) × (Fin n → ℝ)) (hg : p.1 ≠ 0) (hr : resid p.1 p.2 ≠ 0) :
    noTarget p ∈ K n := by
  have h1 : dot (unitDirection p.1) (unitDirection p.1) = 1 := dot_unitDirection _ hg
  have h2 : dot (secondDirection p.1 p.2) (secondDirection p.1 p.2) = 1 := by
    rw [secondDirection_eq]; exact dot_unitDirection _ hr
  have h12 : dot (unitDirection p.1) (secondDirection p.1 p.2) = 0 := dot_unit_second _ _ hg
  have h21 : dot (secondDirection p.1 p.2) (unitDirection p.1) = 0 := by
    rw [← h12]; unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  set u := unitDirection p.1 with hu
  set v := secondDirection p.1 p.2 with hv
  have hA : noTarget p = (Real.sqrt 2)⁻¹ • (outer u + outer v) := rfl
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : (outer u + outer v) * (outer u + outer v) = outer u + outer v := by
    rw [add_mul, mul_add, mul_add, outer_mul, outer_mul, outer_mul, outer_mul, h1, h2, h12, h21]
    simp only [one_smul, zero_smul, add_zero, zero_add]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, outer]
    ring_nf
  · rw [hA, Matrix.smul_mul, Matrix.mul_smul, hsq]
  · rw [hA, Matrix.trace_smul, Matrix.trace_add]
    have t : ∀ w : Fin n → ℝ, (outer w).trace = dot w w := fun w => rfl
    rw [t, t, h1, h2, smul_eq_mul]
    field_simp
    linarith [hs]

lemma ae_ne_zero (hn : 1 ≤ n) :
    ∀ᵐ g ∂(coordinateLaw (gaussianReal 0 1) n), g ≠ 0 := by
  have i : Fin n := ⟨0, hn⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := Measure.pi_hyperplane (fun _ : Fin n => gaussianReal 0 1) i 0
  rw [ae_iff]
  refine measure_mono_null (fun g hg => ?_) h
  simp only [ne_eq, not_not, Set.mem_setOf_eq] at hg ⊢
  rw [hg]; rfl

lemma gaussianPi_ac (n : ℕ) :
    coordinateLaw (gaussianReal 0 1) n ≪ (volume : Measure (Fin n → ℝ)) := by
  unfold coordinateLaw
  induction n with
  | zero =>
      rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
      have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
      have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
      rw [← h1.map_eq, ← h2.map_eq]
      refine Measure.AbsolutelyContinuous.map ?_ (MeasurableEquiv.measurable _)
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih

lemma ae_resid_ne_zero (hn : 2 ≤ n) (g : Fin n → ℝ) :
    ∀ᵐ h ∂(coordinateLaw (gaussianReal 0 1) n), resid g h ≠ 0 := by
  rw [ae_iff]
  refine gaussianPi_ac n ?_
  have hsub : {a : Fin n → ℝ | ¬resid g a ≠ 0} ⊆ (Submodule.span ℝ {unitDirection g} : Set _) := by
    intro h hh
    simp only [ne_eq, not_not, Set.mem_setOf_eq] at hh
    refine Submodule.mem_span_singleton.mpr ⟨∑ j, unitDirection g j * h j, ?_⟩
    funext i
    have := congrFun hh i
    simp only [resid, Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  refine measure_mono_null hsub (Measure.addHaar_submodule volume _ ?_)
  intro htop
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({unitDirection g} : Set (Fin n → ℝ))) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({unitDirection g} : Set (Fin n → ℝ))
    simpa using this
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  omega

lemma measurable_vectorNorm : Measurable (fun w : Fin n → ℝ => vectorNorm w) := by
  unfold vectorNorm; fun_prop

lemma measurable_noTarget : Measurable (noTarget (n := n)) := by
  have hu : Measurable (unitDirection (n := n)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact (measurable_pi_apply i).div measurable_vectorNorm
  have hv : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => secondDirection p.1 p.2) := by
    refine hu.comp (measurable_pi_iff.mpr fun i => ?_)
    have hu1 : ∀ j, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => unitDirection p.1 j) :=
      fun j => (measurable_pi_apply j).comp (hu.comp measurable_fst)
    have h2 : ∀ j, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 j) :=
      fun j => (measurable_pi_apply j).comp measurable_snd
    exact (h2 i).sub ((Finset.measurable_sum _ fun j _ => (hu1 j).mul (h2 j)).mul (hu1 i))
  have hmeas : ∀ f : (Fin n → ℝ) × (Fin n → ℝ) → Mat n n,
      (∀ i j, Measurable (fun p => f p i j)) → Measurable f := by
    intro f hf
    have hc : Continuous (Matrix.of : (Fin n → Fin n → ℝ) → Mat n n) := continuous_id
    have : Measurable (fun p => Matrix.of (fun i j => f p i j)) :=
      hc.measurable.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hf i j)
    exact this
  refine hmeas _ fun i j => ?_
  have a : ∀ k, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => unitDirection p.1 k) :=
    fun k => (measurable_pi_apply k).comp (hu.comp measurable_fst)
  have b : ∀ k, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => secondDirection p.1 p.2 k) :=
    fun k => (measurable_pi_apply k).comp hv
  show Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (Real.sqrt 2)⁻¹ *
    (unitDirection p.1 i * unitDirection p.1 j +
      secondDirection p.1 p.2 i * secondDirection p.1 p.2 j))
  exact (((a i).mul (a j)).add ((b i).mul (b j))).const_mul _

lemma ae_noPrior_mem (hn : 2 ≤ n) : ∀ᵐ A ∂noPrior n, A ∈ K n := by
  have hm : MeasurableSet (K n) := isClosed_K.measurableSet
  unfold noPrior
  rw [ae_map_iff measurable_noTarget.aemeasurable (by exact hm)]
  have : IsProbabilityMeasure (coordinateLaw (gaussianReal 0 1) n) := by
    unfold coordinateLaw; infer_instance
  refine (Measure.ae_prod_iff_ae_ae (measurable_noTarget hm)).mpr ?_
  filter_upwards [ae_ne_zero (n := n) (by omega)] with g hg
  filter_upwards [ae_resid_ne_zero hn g] with h hh
  exact noTarget_mem_K (g, h) hg hh

lemma support_noPrior_subset (hn : 2 ≤ n) : (noPrior n).support ⊆ K n := by
  intro A hA
  by_contra hK
  have h1 : (K n)ᶜ ∈ nhds A := isClosed_K.isOpen_compl.mem_nhds hK
  have h2 := (Measure.mem_support_iff_forall A).mp hA _ h1
  have h3 : noPrior n (K n)ᶜ = 0 := ae_noPrior_mem hn
  rw [h3] at h2
  exact lt_irrefl _ h2

/-- For `A ∈ K` and a unit-norm matrix `B` of rank one, `⟨A, B⟩ ≤ 1/√2`. -/
lemma inner_le (A B : Mat n n) (hA : A ∈ K n) (hB : B.rank = 1) (hBf : frobenius B = 1) :
    (∑ i, ∑ j, A i j * B i j) ≤ (Real.sqrt 2)⁻¹ := by
  obtain ⟨hsym, hsq, -⟩ := hA
  -- B = x yᵀ
  have : ∃ x y : Fin n → ℝ, ∀ i j, B i j = x i * y j := by
    have h1 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = 1 := hB
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp h1
    have hcol : ∀ j, ∃ c : ℝ, c • (v : Fin n → ℝ) = fun i => B i j := by
      intro j
      have hmem : (fun i => B i j) ∈ LinearMap.range B.mulVecLin := by
        refine ⟨Pi.single j 1, ?_⟩
        funext i; simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col]
      obtain ⟨c, hc⟩ := hv ⟨_, hmem⟩
      exact ⟨c, by simpa using congrArg Subtype.val hc⟩
    choose c hc using hcol
    refine ⟨v, c, fun i j => ?_⟩
    have := congrFun (hc j) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, mul_comm]
  obtain ⟨x, y, hxy⟩ := this
  have hnorm : (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = 1 := by
    have h0 : ∑ i, ∑ j, B i j ^ 2 = 1 := by
      have := Real.sqrt_eq_one.mp hBf
      exact this
    rw [Finset.sum_mul_sum, ← h0]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hxy]; ring
  set z : Fin n → ℝ := fun i => ∑ j, A i j * y j with hz
  have hinner : (∑ i, ∑ j, A i j * B i j) = ∑ i, x i * z i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hxy]; ring
  -- ‖A y‖² = (1/√2) yᵀ A y
  have hzz : ∑ i, z i ^ 2 = (Real.sqrt 2)⁻¹ * ∑ j, y j * z j := by
    have e1 : ∑ i, z i ^ 2 = ∑ j, ∑ k, y j * ((A * A) j k * y k) := by
      have : ∀ i, z i ^ 2 = ∑ j, ∑ k, y j * (A j i * (A i k * y k)) := by
        intro i
        rw [sq, hz]; simp only [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have : A j i = A i j := by
          have := congrFun (congrFun hsym i) j
          simpa [Matrix.transpose_apply] using this
        rw [this]; ring
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz]; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  set s := (Real.sqrt 2)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hY : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs1 : (∑ j, y j * z j) ^ 2 ≤ (∑ j, y j ^ 2) * ∑ j, z j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have cs2 : (∑ j, x j * z j) ^ 2 ≤ (∑ j, x j ^ 2) * ∑ j, z j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hZle : ∑ j, z j ^ 2 ≤ s ^ 2 * ∑ j, y j ^ 2 := by
    rcases hZ.lt_or_eq with hpos | h0
    · have h1 : (∑ j, z j ^ 2) ^ 2 ≤ (s ^ 2 * ∑ j, y j ^ 2) * ∑ j, z j ^ 2 := by
        calc (∑ j, z j ^ 2) ^ 2 = s ^ 2 * (∑ j, y j * z j) ^ 2 := by rw [hzz]; ring
          _ ≤ s ^ 2 * ((∑ j, y j ^ 2) * ∑ j, z j ^ 2) :=
              mul_le_mul_of_nonneg_left cs1 (sq_nonneg _)
          _ = _ := by ring
      rw [sq] at h1
      exact le_of_mul_le_mul_right h1 hpos
    · rw [← h0]; positivity
  have hfinal : (∑ j, x j * z j) ^ 2 ≤ s ^ 2 := by
    calc (∑ j, x j * z j) ^ 2 ≤ (∑ j, x j ^ 2) * ∑ j, z j ^ 2 := cs2
      _ ≤ (∑ j, x j ^ 2) * (s ^ 2 * ∑ j, y j ^ 2) := mul_le_mul_of_nonneg_left hZle hX
      _ = s ^ 2 * ((∑ j, x j ^ 2) * ∑ j, y j ^ 2) := by ring
      _ = s ^ 2 := by rw [hnorm, mul_one]
  rw [hinner]
  exact (abs_le_of_sq_le_sq' hfinal hs0.le).2

lemma main (hn : 2 ≤ n) (A : Mat n n) (hA : A ∈ (noPrior n).support) :
    frobenius A = 1 ∧ A.rank = 2 ∧
      ∀ B : Mat n n, B.rank = 1 → frobenius B = 1 →
        Real.sqrt (2 - Real.sqrt 2) ≤ frobenius (A - B) := by
  have hK := support_noPrior_subset hn hA
  have hK' := hK
  obtain ⟨hsym, hsq, htr⟩ := hK'
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hAA : ∑ i, ∑ j, A i j ^ 2 = 1 := by
    have h1 : ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
      unfold Matrix.trace
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : A j i = A i j := by
        have := congrFun (congrFun hsym i) j
        simpa [Matrix.transpose_apply] using this
      rw [this, sq]
    rw [h1, hsq, Matrix.trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ hs0]
  have hfro : frobenius A = 1 := by
    unfold frobenius; rw [hAA, Real.sqrt_one]
  refine ⟨hfro, ?_, ?_⟩
  · set P : Mat n n := Real.sqrt 2 • A with hP
    have hPP : P * P = P := by
      rw [hP, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
      congr 1
      field_simp
    have htrP : P.trace = 2 := by rw [hP, Matrix.trace_smul, htr, smul_eq_mul, hs]
    have hrankP : P.rank = A.rank := by
      have : A = (Real.sqrt 2)⁻¹ • P := by rw [hP, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      apply le_antisymm
      · have : P = (Real.sqrt 2 • (1 : Mat n n)) * A := by rw [hP, Matrix.smul_mul, one_mul]
        rw [this]; exact Matrix.rank_mul_le_right _ _
      · have : A = ((Real.sqrt 2)⁻¹ • (1 : Mat n n)) * P := by
          rw [Matrix.smul_mul, one_mul]; exact this
        conv_lhs => rw [this]
        exact Matrix.rank_mul_le_right _ _
    have hproj : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
      refine ⟨fun x => LinearMap.mem_range_self _ _, fun x hx => ?_⟩
      obtain ⟨y, rfl⟩ := hx
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP]
    have h2 := hproj.trace
    have h3 : LinearMap.trace ℝ (Fin n → ℝ) P.mulVecLin = P.trace := by
      rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
    rw [h3, htrP] at h2
    have h4 : Module.finrank ℝ (LinearMap.range P.mulVecLin) = 2 := by exact_mod_cast h2.symm
    rw [← hrankP]; exact h4
  · intro B hB hBf
    unfold frobenius
    refine Real.sqrt_le_sqrt ?_
    have hBB : ∑ i, ∑ j, B i j ^ 2 = 1 := Real.sqrt_eq_one.mp hBf
    have hin := inner_le A B hK hB hBf
    have hexp : ∑ i, ∑ j, (A - B) i j ^ 2
        = (∑ i, ∑ j, A i j ^ 2) + (∑ i, ∑ j, B i j ^ 2) - 2 * ∑ i, ∑ j, A i j * B i j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply]; ring
    rw [hexp, hAA, hBB]
    have : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      field_simp
      linarith
    rw [this] at hin
    linarith

end MatrixSenseRank.Testing.Supplement.Dev.L7

namespace MatrixSenseRank.Testing.Supplement

theorem chk_lemma_7 (n : ℕ) (hn : 2 ≤ n) (A : Mat n n)
    (hA : A ∈ (noPrior n).support) :
    frobenius A = 1 ∧ A.rank = 2 ∧
      ∀ B : Mat n n, B.rank = 1 → frobenius B = 1 →
        Real.sqrt (2 - Real.sqrt 2) ≤ frobenius (A - B) :=
  Dev.L7.main hn A hA

end MatrixSenseRank.Testing.Supplement

end

theorem solution : type_of% @MatrixSenseRank.Testing.Supplement.chk_lemma_7 := @MatrixSenseRank.Testing.Supplement.chk_lemma_7
