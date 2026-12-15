-- Prove2me | solution 1 for DirectFidelity.RandomState.mean_pauli_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:35:19.521482+00:00
-- url     : https://prove2.me/submissions/93681ad0-04ef-47a5-85ad-be0cef7b3bd5

import Mathlib
import Definitions.hex_27.hex_a4.Def_DirectFidelity_RandomState_Setting

open MeasureTheory DirectFidelity.RandomState Pointwise

namespace M457

variable {n : ℕ}

lemma addHaar_map_iso (f : E n ≃ₗᵢ[ℝ] E n) :
    (Measure.addHaar : Measure (E n)).map f = Measure.addHaar := by
  have h := Measure.isAddLeftInvariant_eq_smul (Measure.addHaar : Measure (E n)) (volume : Measure (E n))
  rw [h, Measure.map_smul, (LinearIsometryEquiv.measurePreserving f).map_eq]

noncomputable def sph (f : E n ≃ₗᵢ[ℝ] E n) : Metric.sphere (0 : E n) 1 → Metric.sphere (0 : E n) 1 :=
  fun x => ⟨f x, by simp⟩

lemma sph_cont (f : E n ≃ₗᵢ[ℝ] E n) : Continuous (sph f) :=
  (f.continuous.comp continuous_subtype_val).subtype_mk _

lemma toSphere_map (f : E n ≃ₗᵢ[ℝ] E n) :
    (Measure.addHaar : Measure (E n)).toSphere.map (sph f) = Measure.addHaar.toSphere := by
  ext s hs
  rw [Measure.map_apply (sph_cont f).measurable hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((sph_cont f).measurable hs)]
  congr 1
  have : Set.Ioo (0:ℝ) 1 • ((↑) '' (sph f ⁻¹' s) : Set (E n)) =
      f ⁻¹' (Set.Ioo (0:ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sph f y, hy, rfl⟩, by simp [sph]⟩
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨sph f.symm z, ?_, rfl⟩, ?_⟩
      · have : sph f (sph f.symm z) = z := by ext; simp [sph]
        rw [this]; exact hz
      · simp only [sph]; apply f.injective; simp [hx]
  rw [this]
  conv_rhs => rw [← addHaar_map_iso f]
  have := (f.toHomeomorph.toMeasurableEquiv).map_apply (μ := (Measure.addHaar : Measure (E n)))
    (Set.Ioo (0:ℝ) 1 • ((↑) '' s))
  exact this.symm

lemma unif_map (f : E n ≃ₗᵢ[ℝ] E n) : (unifSphere n).map (sph f) = unifSphere n := by
  unfold unifSphere; rw [Measure.map_smul, toSphere_map]

instance : IsFiniteMeasure (unifSphere n) := by
  constructor
  unfold unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top

lemma cont_pauliExp (k : DirectFidelity.State.P n) : Continuous (fun ψ : E n => pauliExp k ψ) := by
  unfold pauliExp
  exact continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)

lemma integrable_pauliExp (k : DirectFidelity.State.P n) :
    Integrable (fun ψ : Metric.sphere (0 : E n) 1 => pauliExp k (ψ : E n)) (unifSphere n) := by
  have hc : Continuous (fun ψ : Metric.sphere (0 : E n) 1 => pauliExp k (ψ : E n)) :=
    (cont_pauliExp k).comp continuous_subtype_val
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def toReal (f : E n ≃ₗᵢ[ℂ] E n) : E n ≃ₗᵢ[ℝ] E n :=
  { toLinearEquiv := f.toLinearEquiv.restrictScalars ℝ, norm_map' := f.norm_map }

lemma integral_zero_of (k : DirectFidelity.State.P n) (f : E n ≃ₗᵢ[ℂ] E n)
    (hf : ∀ ψ, pauliExp k (f ψ) = -pauliExp k ψ) :
    ∫ ψ, pauliExp k (ψ : E n) ∂(unifSphere n) = 0 := by
  have h1 : ∫ ψ, pauliExp k (ψ : E n) ∂(unifSphere n) =
      ∫ ψ, pauliExp k ((sph (toReal f) ψ : _) : E n) ∂(unifSphere n) := by
    conv_lhs => rw [← unif_map (toReal f)]
    rw [integral_map (sph_cont _).measurable.aemeasurable]
    exact ((cont_pauliExp k).comp continuous_subtype_val).aestronglyMeasurable
  have h2 : ∀ ψ : Metric.sphere (0 : E n) 1, pauliExp k ((sph (toReal f) ψ : _) : E n) = - pauliExp k ψ :=
    fun ψ => hf ψ
  simp only [h2, integral_neg] at h1
  exact self_eq_neg.mp h1


open DirectFidelity.State

lemma pauliExp_expand (k : P n) (ψ : E n) :
    pauliExp k ψ = ∑ x, ∑ y, (starRingEnd ℂ) (ψ x) * (W k x y * ψ y) := by
  unfold pauliExp
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.piLp_ofLp_toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma W_split (k : P n) (i : Fin n) (x y : Q n) :
    W k x y = pauli1 (k i) (x i) (y i) * ∏ j ∈ Finset.univ.erase i, pauli1 (k j) (x j) (y j) := by
  unfold W
  exact (Finset.mul_prod_erase Finset.univ (fun j => pauli1 (k j) (x j) (y j)) (Finset.mem_univ i)).symm

lemma caseB (k : P n) (i : Fin n) (hi : k i = 3) :
    ∃ f : E n ≃ₗᵢ[ℂ] E n, ∀ ψ, pauliExp k (f ψ) = -pauliExp k ψ := by
  let g : Q n → Q n := fun x => Function.update x i (1 - x i)
  have hg : Function.Involutive g := by
    intro x; funext j; by_cases hj : j = i
    · subst hj; simp [g]
    · simp [g, Function.update_of_ne hj]
  let e : Q n ≃ Q n := hg.toPerm
  have hW : ∀ x y, W k (e x) (e y) = - W k x y := by
    intro x y
    rw [W_split k i, W_split k i]
    have h1 : ∏ j ∈ Finset.univ.erase i, pauli1 (k j) (e x j) (e y j) =
        ∏ j ∈ Finset.univ.erase i, pauli1 (k j) (x j) (y j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      simp [e, g, Function.update_of_ne hj']
    rw [h1, ← neg_mul]
    congr 1
    simp only [e, g, Function.Involutive.coe_toPerm, Function.update_self, hi]
    generalize x i = a; generalize y i = b
    fin_cases a <;> fin_cases b <;> simp [pauli1]
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e, fun ψ => ?_⟩
  rw [pauliExp_expand, pauliExp_expand, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply, hW]
  ring

lemma caseA (k : P n) (i : Fin n) (hi0 : k i ≠ 0) (hi : k i ≠ 3) :
    ∃ f : E n ≃ₗᵢ[ℂ] E n, ∀ ψ, pauliExp k (f ψ) = -pauliExp k ψ := by
  let s : Q n → ℂ := fun x => if x i = 0 then 1 else -1
  have hW : ∀ x y, s x * s y * W k x y = - W k x y := by
    intro x y
    rw [W_split k i]
    simp only [s]
    generalize x i = a; generalize y i = b
    generalize hK : k i = K
    rw [hK] at hi0 hi
    fin_cases K <;> simp at hi0 hi <;> fin_cases a <;> fin_cases b <;> simp [pauli1]
  let F : Q n → (ℂ ≃ₗᵢ[ℂ] ℂ) := fun x => if x i = 0 then LinearIsometryEquiv.refl ℂ ℂ
    else LinearIsometryEquiv.neg ℂ
  refine ⟨LinearIsometryEquiv.piLpCongrRight 2 F, fun ψ => ?_⟩
  have hF : ∀ x, (LinearIsometryEquiv.piLpCongrRight 2 F ψ) x = s x * ψ x := by
    intro x
    simp only [LinearIsometryEquiv.piLpCongrRight_apply, F, s]
    split_ifs <;> simp
  have hs : ∀ x, (starRingEnd ℂ) (s x) = s x := by intro x; simp only [s]; split_ifs <;> simp
  rw [pauliExp_expand, pauliExp_expand, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hF, hF, map_mul, hs]
  linear_combination ((starRingEnd ℂ) (ψ x) * ψ y) * hW x y

end M457

open M457

theorem solution (n : ℕ) (k : DirectFidelity.State.P n) (hk : k ≠ (fun _ => 0)) :
    Integrable (fun ψ : Metric.sphere (0 : E n) 1 => pauliExp k (ψ : E n)) (unifSphere n) ∧
      ∫ ψ, pauliExp k (ψ : E n) ∂(unifSphere n) = 0 := by
  refine ⟨integrable_pauliExp k, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  by_cases h3 : k i = 3
  · obtain ⟨f, hf⟩ := caseB k i h3; exact integral_zero_of k f hf
  · obtain ⟨f, hf⟩ := caseA k i hi h3; exact integral_zero_of k f hf

