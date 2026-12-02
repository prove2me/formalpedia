-- Prove2me | solution 1 for UnitaryProducts.Prose.quadrature_local_orders
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:37.677345+00:00
-- url     : https://prove2.me/submissions/071625f4-7d41-4177-bce1-3b357012b32d

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_3e.hex_31.Thm_UnitaryProducts_Prose_left_quadrature_error_le
public import Theorems.hex_10.hex_95.Thm_UnitaryProducts_Prose_trapezoidal_quadrature_error_le
public import Theorems.hex_6f.hex_af.Thm_UnitaryProducts_Paper_UnitStepsProse_local_taylor_bound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H Hd : ℝ → 𝕄} {T j : ℕ} (hT : 0 < T) (hj : j < T)
    {L h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖H t - H s‖ ≤ L * |t - s|)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ h * |t - s|) :
    ‖H (j / T) - ∫ u in (0 : ℝ)..1, H ((j + u) / T)‖ ≤ L / T ∧
    ‖(1 / 2 : ℝ) • (H (j / T) + H ((j + 1 : ℝ) / T)) -
      ∫ u in (0 : ℝ)..1, H ((j + u) / T)‖ ≤ 3 * h / (4 * (T : ℝ) ^ 2) := by
  have htr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hL0 : 0 ≤ L := by
    have hb := hL 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simpa using (norm_nonneg (H 1 - H 0)).trans hb
  have hh0 : 0 ≤ h := by
    have hb := hl 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simpa using (norm_nonneg (Hd 1 - Hd 0)).trans hb
  have hmap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      ((j : ℝ) + u) / T ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hu.1) htr.le, (div_le_one htr).mpr ?_⟩
    have hj' : (j : ℝ) + 1 ≤ T := by exact_mod_cast hj
    linarith [hu.2]
  have hsample : (j : ℝ) / T ∈ Icc (0 : ℝ) 1 := by
    simpa using hmap (u := 0) ⟨le_rfl, zero_le_one⟩
  let f := fun u : ℝ ↦ H ((j + u) / T)
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    hHc.comp
      ((continuous_const.add continuous_id).div_const (T : ℝ)).continuousOn (fun _ hu ↦ hmap hu)
  have hfi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  have hleft : ‖f 0 - ∫ u in (0 : ℝ)..1, f u‖ ≤ L / T := by
    apply left_quadrature_error_le hfi
    intro u hu
    have hb := hL _ hsample _ (hmap hu)
    have harg : ((j : ℝ) + u) / T - j / T = u / T := by ring
    dsimp [f]
    simp only [add_zero]
    calc
      ‖H ((j + u) / T) - H (j / T)‖ ≤ L * |((j : ℝ) + u) / T - j / T| := hb
      _ = L * (u / T) := by rw [harg, abs_of_nonneg (div_nonneg hu.1 htr.le)]
      _ ≤ L / T := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hL0 hu.2) htr.le
  have htrap : ‖(1 / 2 : ℝ) • (f 0 + f 1) - ∫ u in (0 : ℝ)..1, f u‖ ≤
      3 / 2 * (h / (2 * (T : ℝ) ^ 2)) := by
    apply trapezoidal_quadrature_error_le (D := (1 / (T : ℝ)) • Hd (j / T))
      hfi
    intro u hu
    have hb := UnitStepsProse.local_taylor_bound htr.le htr hd hl hsample (hmap hu)
    have hcoef : (T : ℝ) * h / (2 * (T : ℝ) ^ 3) = h / (2 * (T : ℝ) ^ 2) := by
      field_simp
    have hdcoef : (T : ℝ) / (T : ℝ) ^ 2 = 1 / (T : ℝ) := by field_simp
    rw [div_self htr.ne', one_smul, one_smul, hcoef, hdcoef] at hb
    have hsq : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    simpa only [f, add_zero] using hb.trans (mul_le_of_le_one_right (by positivity) hsq)
  refine ⟨by simpa [f] using hleft, ?_⟩
  convert htrap using 1
  · simp [f]
  · ring
end UnitaryProducts.Prose
