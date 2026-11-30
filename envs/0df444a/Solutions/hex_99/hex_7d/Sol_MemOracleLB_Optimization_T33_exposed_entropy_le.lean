-- Prove2me | solution 1 for MemOracleLB.Optimization.T33.exposed_entropy_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:17:23.27141+00:00
-- url     : https://prove2.me/submissions/168d5b7d-f36c-4cef-872b-a0f74c82551b

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33EE
open MemOracleLB.Optimization

lemma norm_unit_of_ne {n : ℕ} {v : E n} (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  simp [unit, norm_smul, hv]

lemma unit_zero' {n : ℕ} : unit (0 : E n) = 0 := by simp [unit]

lemma norm_unit_cases {n : ℕ} (v : E n) : unit v = 0 ∨ ‖unit v‖ = 1 := by
  rcases eq_or_ne v 0 with h | h
  · left; rw [h, unit_zero']
  · right; exact norm_unit_of_ne h

/-- The last basis vector. -/
noncomputable def eL (m : ℕ) : E (m + 1) := WithLp.toLp 2 (Pi.single (Fin.last m) 1)

lemma norm_eL (m : ℕ) : ‖eL m‖ = 1 := by
  simp [eL, EuclideanSpace.norm_eq, Pi.single_apply]

lemma inner_eL {m : ℕ} (y : E (m + 1)) : ⟪eL m, y⟫ = y (Fin.last m) := by
  simp [eL, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]

/-- The reflection vector. -/
noncomputable def wv {m : ℕ} (x : E (m + 1)) : E (m + 1) := unit (eL m - unit x)

/-- Householder reflection as a continuous linear map. -/
noncomputable def Hc {m : ℕ} (x : E (m + 1)) : E (m + 1) →L[ℝ] E (m + 1) :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • (innerSL ℝ (wv x)).smulRight (wv x)

lemma Hc_apply {m : ℕ} (x y : E (m + 1)) : Hc x y = householder x y := by
  simp [Hc, householder, wv, eL, innerSL_apply_apply, smul_smul]

lemma Hc_apply' {m : ℕ} (x y : E (m + 1)) : Hc x y = y - (2 * ⟪wv x, y⟫) • wv x := by
  simp [Hc, innerSL_apply_apply, smul_smul]

lemma norm_Hc {m : ℕ} (x y : E (m + 1)) : ‖Hc x y‖ = ‖y‖ := by
  rw [Hc_apply']
  rcases norm_unit_cases (eL m - unit x) with h | h
  · have : wv x = 0 := h
    simp [this]
  · have hw : ‖wv x‖ = 1 := h
    have h1 : ‖y - (2 * ⟪wv x, y⟫) • wv x‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, inner_smul_right, hw, Real.norm_eq_abs, real_inner_comm]
      have : |2 * ⟪y, wv x⟫| ^ 2 = (2 * ⟪y, wv x⟫) ^ 2 := sq_abs _
      nlinarith [this]
    have := congrArg Real.sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma inner_Hc {m : ℕ} (x y z : E (m + 1)) : ⟪Hc x y, z⟫ = ⟪y, Hc x z⟫ := by
  rw [Hc_apply', Hc_apply', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm (wv x) y]
  rw [real_inner_comm z (wv x)]
  ring

lemma Hc_Hc {m : ℕ} (x y : E (m + 1)) : Hc x (Hc x y) = y := by
  rw [Hc_apply' x (Hc x y), Hc_apply' x y]
  rcases norm_unit_cases (eL m - unit x) with h | h
  · have : wv x = 0 := h
    simp [this]
  · have hw : ⟪wv x, wv x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]; have : ‖wv x‖ = 1 := h; rw [this]; norm_num
    rw [inner_sub_right, inner_smul_right, hw]
    simp only [mul_one]
    rw [sub_sub, ← add_smul]
    ring_nf
    simp

/-- The Householder isometry. -/
noncomputable def Hli {m : ℕ} (x : E (m + 1)) : E (m + 1) →ₗᵢ[ℝ] E (m + 1) :=
  { toLinearMap := (Hc x).toLinearMap, norm_map' := norm_Hc x }

noncomputable def He {m : ℕ} (x : E (m + 1)) : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1) :=
  (Hli x).toLinearIsometryEquiv rfl

lemma He_apply {m : ℕ} (x y : E (m + 1)) : He x y = Hc x y := rfl

/-- The Householder map sends the unit vector of `x ≠ 0` to the last basis vector. -/
lemma Hc_unit {m : ℕ} (x : E (m + 1)) (hx : x ≠ 0) : Hc x (unit x) = eL m := by
  set v := unit x with hv
  have hv1 : ‖v‖ = 1 := norm_unit_of_ne hx
  rw [Hc_apply']
  by_cases hve : eL m - v = 0
  · have : wv x = 0 := by simp [wv, ← hv, hve, unit_zero']
    rw [this]; simp only [inner_zero_left, mul_zero, zero_smul, sub_zero]
    exact (sub_eq_zero.1 hve).symm
  · have hn : ‖eL m - v‖ ≠ 0 := norm_ne_zero_iff.2 hve
    have hsq : ‖eL m - v‖ ^ 2 = 2 - 2 * ⟪eL m, v⟫ := by
      rw [@norm_sub_sq_real, norm_eL, hv1]; ring
    have hw : wv x = ‖eL m - v‖⁻¹ • (eL m - v) := by
      show unit (eL m - unit x) = _
      rw [← hv]; rfl
    rw [hw, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hv1]
    simp only [RCLike.conj_to_real]
    rw [smul_smul]
    have hfac : 2 * (‖eL m - v‖⁻¹ * (⟪eL m, v⟫ - 1 ^ 2)) * ‖eL m - v‖⁻¹ = -1 := by
      have : ‖eL m - v‖⁻¹ * ‖eL m - v‖⁻¹ = (2 - 2 * ⟪eL m, v⟫)⁻¹ := by
        rw [← hsq, ← mul_inv, sq]
      have h2 : (2 - 2 * ⟪eL m, v⟫) ≠ 0 := by rw [← hsq]; positivity
      calc 2 * (‖eL m - v‖⁻¹ * (⟪eL m, v⟫ - 1 ^ 2)) * ‖eL m - v‖⁻¹
          = (‖eL m - v‖⁻¹ * ‖eL m - v‖⁻¹) * (2 * (⟪eL m, v⟫ - 1)) := by ring
        _ = -1 := by
          rw [this]
          have h3 : 1 - ⟪eL m, v⟫ ≠ 0 := by intro h; apply h2; linarith
          field_simp; ring
    rw [hfac]; simp

lemma Hc_eL {m : ℕ} (x : E (m + 1)) (hx : x ≠ 0) : Hc x (eL m) = unit x := by
  rw [← Hc_unit x hx, Hc_Hc]

/-- Drop the last coordinate. -/
noncomputable def piL (m : ℕ) : E (m + 1) →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun j => y j.castSucc)
      map_add' := fun a b => by ext j; simp
      map_smul' := fun c a => by ext j; simp }

lemma piL_apply {m : ℕ} (y : E (m + 1)) (j : Fin m) : piL m y j = y j.castSucc := rfl

lemma norm_sq_split {m : ℕ} (y : E (m + 1)) :
    ‖y‖ ^ 2 = ‖piL m y‖ ^ 2 + (y (Fin.last m)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [piL_apply]

lemma norm_piL_le {m : ℕ} (y : E (m + 1)) : ‖piL m y‖ ≤ ‖y‖ := by
  have := norm_sq_split y
  have h0 : 0 ≤ (y (Fin.last m)) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (piL m y), norm_nonneg y]

/-- Embedding as the first coordinates. -/
noncomputable def iota {m : ℕ} (z : E m) : E (m + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun j => z j) 0)

lemma piL_iota {m : ℕ} (z : E m) : piL m (iota z) = z := by
  ext j; simp [piL_apply, iota]

lemma iota_last {m : ℕ} (z : E m) : iota z (Fin.last m) = 0 := by simp [iota]

lemma norm_iota {m : ℕ} (z : E m) : ‖iota z‖ = ‖z‖ := by
  have := norm_sq_split (iota z)
  rw [piL_iota, iota_last] at this
  have h := congrArg Real.sqrt this
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

lemma norm_comp_piL {m : ℕ} (φ : StrongDual ℝ (E m)) : ‖φ.comp (piL m)‖ = ‖φ‖ := by
  apply le_antisymm
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have : ‖piL m‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun y => by rw [one_mul]; exact norm_piL_le y)
    calc ‖φ‖ * ‖piL m‖ ≤ ‖φ‖ * 1 := by gcongr
      _ = ‖φ‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun z => ?_)
    have h := (φ.comp (piL m)).le_opNorm (iota z)
    rwa [ContinuousLinearMap.comp_apply, piL_iota, norm_iota] at h

lemma stdGaussian_map_of_coisometry {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (L : F →L[ℝ] G) (hL : ∀ φ : StrongDual ℝ G, ‖φ.comp L‖ = ‖φ‖) :
    (stdGaussian F).map L = stdGaussian G := by
  haveI : IsProbabilityMeasure ((stdGaussian F).map L) :=
    Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  funext φ
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hL]

lemma perp_eq_comp {m : ℕ} (x : E (m + 1)) :
    perpendicularCoordinates x = (piL m).comp (Hc x) := by
  funext y
  ext j
  simp [perpendicularCoordinates, piL_apply, Hc_apply]

lemma measurable_perp {m : ℕ} (x : E (m + 1)) : Measurable (perpendicularCoordinates x) := by
  rw [perp_eq_comp]; exact ((piL m).comp (Hc x)).continuous.measurable

lemma stdGaussian_map_perp {m : ℕ} (x : E (m + 1)) :
    (stdGaussian (E (m + 1))).map (perpendicularCoordinates x) = stdGaussian (E m) := by
  rw [perp_eq_comp]
  apply stdGaussian_map_of_coisometry
  intro φ
  rw [← ContinuousLinearMap.comp_assoc]
  have : Hc x = ((He x).toContinuousLinearEquiv : E (m + 1) →L[ℝ] E (m + 1)) := by
    ext y; rfl
  rw [this, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, norm_comp_piL]

end MemOracleLB.Optimization.T33EE

open MemOracleLB.Optimization MemOracleLB.Optimization.T33EE in
theorem solution {m : ℕ} (μ : Measure (E (m + 1))) [IsProbabilityMeasure μ]
    (x : E (m + 1)) :
    Measurable (perpendicularCoordinates x) ∧
      gaussianEntropy (μ.map (perpendicularCoordinates x)) ≤ gaussianEntropy μ := by
  refine ⟨measurable_perp x, ?_⟩
  unfold gaussianEntropy
  rw [← stdGaussian_map_perp x]
  exact klDiv_map_le μ _ (measurable_perp x)
