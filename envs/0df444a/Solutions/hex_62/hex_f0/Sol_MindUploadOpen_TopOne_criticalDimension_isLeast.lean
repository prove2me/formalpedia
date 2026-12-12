-- Prove2me | solution 1 for MindUploadOpen.TopOne.criticalDimension_isLeast
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T15:42:55.612589+00:00
-- url     : https://prove2.me/submissions/38050cf9-80ef-44f4-940e-0c1ec1c8f947

import Definitions.hex_4d.hex_6b.Def_MOP_TopOne
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Matrix

private theorem measurable_cons_pair {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α)) := by
  refine measurable_pi_iff.mpr ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

private theorem ae_fin_succ {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (q : (Fin (n + 1) → α) → Prop)
    (hq : MeasurableSet {x | q x}) :
    (∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => μ), q x) ↔
      ∀ᵐ a ∂μ, ∀ᵐ t ∂Measure.pi (fun _ : Fin n => μ), q (Fin.cons a t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
  have he (p : α × (Fin n → α)) : e.symm p = Fin.cons p.1 p.2 := by
    cases p
    exact Fin.insertNth_zero' _ _
  rw [← hp.map_eq, ae_map_iff hp.aemeasurable hq]
  simpa only [he] using (Measure.ae_prod_iff_ae_ae
    ((measurable_cons_pair n) hq) :
      (∀ᵐ p ∂ μ.prod (Measure.pi (fun _ : Fin n => μ)), q (Fin.cons p.1 p.2)) ↔
        ∀ᵐ a ∂μ, ∀ᵐ t ∂Measure.pi (fun _ : Fin n => μ), q (Fin.cons a t))

private theorem measurePreserving_drop_head {α : Type*} [MeasurableSpace α] (n : ℕ)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (p : Fin (n + 1) → α) j => p j.succ)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) (Measure.pi (fun _ : Fin n => μ)) :=
  (measurePreserving_snd (μ := μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)

private theorem det_head_affine {n : ℕ} (a : ℝ) (t : Fin n → ℝ)
    (R : Fin n → Fin (n + 1) → ℝ) :
    Matrix.det (Fin.cons (Fin.cons a t) R) =
      a * Matrix.det (fun i j : Fin n => R i j.succ) +
      Matrix.det (Fin.cons (Fin.cons 0 t) R) := by
  rw [Matrix.det_succ_row_zero (Fin.cons (Fin.cons a t) R),
    Matrix.det_succ_row_zero (Fin.cons (Fin.cons 0 t) R),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Matrix.submatrix, Matrix.of]
  exact Or.inl rfl

theorem ae_iid_matrix_det_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ (A : Fin n → Fin n → ℝ) ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ)),
      Matrix.det A ≠ 0 := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun A => by
      change (Matrix.of A).det ≠ (0 : ℝ)
      rw [Matrix.det_fin_zero]
      exact one_ne_zero
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin (n + 1) => μ)
    let ν' := Measure.pi (fun _ : Fin n => μ)
    have hmeas (k : ℕ) :
        MeasurableSet {A : Fin k → Fin k → ℝ | Matrix.det A ≠ 0} := by
      have hct : Continuous (fun A : Fin k → Fin k → ℝ => Matrix.det A) :=
        continuous_id.matrix_det
      exact (hct.measurable (measurableSet_singleton 0)).compl
    change ∀ᵐ (A : Fin (n + 1) → Fin (n + 1) → ℝ) ∂Measure.pi (fun _ : Fin (n + 1) => ν), Matrix.det A ≠ 0
    rw [ae_fin_succ ν _ (hmeas (n + 1))]
    have hsplit : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) |
        Matrix.det (Fin.cons p.1 p.2) ≠ 0} := (measurable_cons_pair n) (hmeas (n + 1))
    apply (Measure.ae_ae_comm hsplit).mpr
    have hM : MeasurePreserving (fun (R : Fin n → Fin (n + 1) → ℝ) i j => R i j.succ)
        (Measure.pi (fun _ : Fin n => ν)) (Measure.pi (fun _ : Fin n => ν')) :=
      measurePreserving_pi _ _ fun _ => measurePreserving_drop_head n μ
    have htail : ∀ᵐ R ∂Measure.pi (fun _ : Fin n => ν),
        Matrix.det (fun i j : Fin n => R i j.succ) ≠ 0 :=
      hM.quasiMeasurePreserving.ae ih
    filter_upwards [htail] with R hR
    have hfix : Measurable (fun r : Fin (n + 1) → ℝ =>
        (Fin.cons r R : Fin (n + 1) → Fin (n + 1) → ℝ)) := by
      have hmap : Measurable fun r : Fin (n + 1) → ℝ => (r, R) :=
        measurable_id.prodMk measurable_const
      exact (measurable_cons_pair (α := Fin (n + 1) → ℝ) n).comp hmap
    change ∀ᵐ r ∂ ν, Matrix.det (Fin.cons r R) ≠ 0
    have hr : MeasurableSet {r : Fin (n + 1) → ℝ | Matrix.det (Fin.cons r R) ≠ 0} :=
      hfix (hmeas (n + 1))
    apply (ae_fin_succ μ (fun r => Matrix.det (Fin.cons r R) ≠ 0) hr).mpr
    have hsplit' : MeasurableSet {p : ℝ × (Fin n → ℝ) |
        Matrix.det (Fin.cons (Fin.cons p.1 p.2) R) ≠ 0} :=
      (hfix.comp (measurable_cons_pair n)) (hmeas (n + 1))
    apply (Measure.ae_ae_comm hsplit').mpr
    refine Eventually.of_forall fun t => ?_
    let C := Matrix.det (Fin.cons (Fin.cons 0 t) R)
    let d := Matrix.det (fun i j : Fin n => R i j.succ)
    filter_upwards [μ.ae_ne (-C / d)] with a ha
    rw [det_head_affine]
    intro e
    apply ha
    apply (eq_div_iff hR).mpr
    dsimp only [C, d]
    linarith


private theorem measurePreserving_iid_curry {α ι κ : Type*} [MeasurableSpace α]
    [Fintype ι] [Fintype κ] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : ι × κ → α) (i : ι) (j : κ) => x (i,j))
      (Measure.pi (fun _ : ι × κ => μ))
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => μ))) := by
  let e : (ι × κ → α) ≃ᵐ (ι → κ → α) := {
    toEquiv := Equiv.curry ι κ α
    measurable_toFun := measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
    measurable_invFun := measurable_pi_iff.mpr fun p =>
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  change MeasurePreserving e _ _
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hm : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi countable_univ fun i _ => hs i
  rw [Measure.map_apply e.symm.measurable hm]
  have he : e.symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i : ι => Set.pi Set.univ (fun j : κ => s (i, j))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    change (∀ p : ι × κ, x p.1 p.2 ∈ s p) ↔ ∀ i j, x i j ∈ s (i,j)
    exact Prod.forall
  rw [he]
  simp_rw [Measure.pi_pi]
  exact (Finset.prod_product Finset.univ Finset.univ (fun p => μ (s p))).symm.trans (by simp)

open MindUploadOpen.TopOne
open scoped NNReal BigOperators

private theorem topone_can_retrieve (n : ℕ) (x : Sample n n)
    (hX : Matrix.det (fun j a : Fin n => x (false,j,a)) ≠ 0)
    (hY : Matrix.det (fun j a : Fin n => x (true,j,a)) ≠ 0) :
    ∃ W : Memory n, Retrieves W x := by
  classical
  let X : Matrix (Fin n) (Fin n) ℝ := fun j a => x (false,j,a)
  let Y : Matrix (Fin n) (Fin n) ℝ := fun j a => x (true,j,a)
  let Wm := X⁻¹ * Y.transpose⁻¹
  have hYt : Y.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hY
  have hmat : X * (Wm * Y.transpose) = 1 := by
    dsimp only [Wm]
    rw [Matrix.mul_assoc X⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hYt),
      Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX)]
  have hs (i j : Fin n) : score (fun a b => Wm a b) x j i = (X * (Wm * Y.transpose)) j i := by
    unfold score
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change x (false,j,a) * Wm a b * x (true,i,b) =
      x (false,j,a) * (Wm a b * x (true,i,b))
    ring
  refine ⟨fun a b => Wm a b, ?_⟩
  intro i j hij
  rw [hs, hs, hmat, Matrix.one_apply_ne hij, Matrix.one_apply_eq]
  exact zero_lt_one

private theorem topone_retrieval_same_dimension (n : ℕ) (h : 0 < n) :
    retrievalProbability n n = 1 := by
  classical
  let v : ℝ≥0 := 1 / (n : ℝ≥0)
  have hv : v ≠ 0 := div_ne_zero one_ne_zero (by exact_mod_cast h.ne')
  let μ := gaussianReal 0 v
  let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  let ν := gaussianLaw n n
  have hν : ν = Measure.pi (fun _ : Bool × Fin n × Fin n => μ) := rfl
  let _ : IsProbabilityMeasure ν := hν ▸ (inferInstance : IsProbabilityMeasure (Measure.pi (fun _ : Bool × Fin n × Fin n => μ)))
  have hblock (b : Bool) : MeasurePreserving (fun (x : Sample n n) (i j : Fin n) => x (b,i,j))
      ν (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ))) := by
    let ρ := Measure.pi (fun _ : Fin n × Fin n => μ)
    have he1 := measurePreserving_iid_curry (ι := Bool) (κ := Fin n × Fin n) μ
    have he2 := measurePreserving_eval (fun _ : Bool => ρ) b
    have he3 := measurePreserving_iid_curry (ι := Fin n) (κ := Fin n) μ
    rw [hν]
    exact he3.comp (he2.comp he1)
  have he (b : Bool) : ∀ᵐ (x : Sample n n) ∂ν,
      Matrix.det (fun i j : Fin n => x (b,i,j)) ≠ 0 :=
    (hblock b).quasiMeasurePreserving.ae (ae_iid_matrix_det_ne_zero μ n)
  let Good : Set (Sample n n) := {x |
    Matrix.det (fun i j : Fin n => x (false,i,j)) ≠ 0 ∧
    Matrix.det (fun i j : Fin n => x (true,i,j)) ≠ 0}
  have hGm : MeasurableSet Good := by
    have hd (b : Bool) : Measurable (fun x : Sample n n =>
        Matrix.det (fun i j : Fin n => x (b,i,j))) := by
      have hc : Continuous (fun A : Fin n → Fin n → ℝ => Matrix.det A) := continuous_id.matrix_det
      exact hc.measurable.comp (hblock b).measurable
    exact ((hd false) (measurableSet_singleton 0)).compl.inter
      ((hd true) (measurableSet_singleton 0)).compl
  have hGae : Good ∈ ae ν := (he false).and (he true)
  have hG : ν Good = 1 := (mem_ae_iff_prob_eq_one hGm).mp hGae
  have hsub : Good ⊆ {x | ∃ W : Memory n, Retrieves W x} :=
    fun x hx => topone_can_retrieve n x hx.1 hx.2
  have hfull : ν {x | ∃ W : Memory n, Retrieves W x} = 1 := by
    exact le_antisymm prob_le_one (hG ▸ measure_mono hsub)
  change (ν {x | ∃ W : Memory n, Retrieves W x}).toReal = 1
  rw [hfull, ENNReal.toReal_one]

theorem solution (n : ℕ) :
    IsLeast {d : ℕ | 0 < d ∧ (1 / 2 : ℝ) ≤ retrievalProbability n d}
      (criticalDimension n) := by
  let T := {d : ℕ | 0 < d ∧ (1 / 2 : ℝ) ≤ retrievalProbability n d}
  have hn : T.Nonempty := by
    cases n with
    | zero =>
        refine ⟨1, zero_lt_one, ?_⟩
        have hE : {x : Sample 0 1 | ∃ W : Memory 1, Retrieves W x} = Set.univ := by
          ext x
          exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨fun _ _ => 0, fun i => Fin.elim0 i⟩⟩
        unfold retrievalProbability gaussianLaw
        rw [hE, measure_univ, ENNReal.toReal_one]
        norm_num
    | succ n =>
        refine ⟨n + 1, Nat.succ_pos n, ?_⟩
        rw [topone_retrieval_same_dimension _ (Nat.succ_pos n)]
        norm_num
  exact ⟨Nat.sInf_mem hn, fun _ h => Nat.sInf_le h⟩

