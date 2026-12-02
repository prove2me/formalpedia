-- Prove2me | solution 1 for UnitaryProducts.PaperProof.clock_profile_unit_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:45.423319+00:00
-- url     : https://prove2.me/submissions/c212a90f-1bd8-419b-9e90-7c4d220d1b74

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Theorems.hex_15.hex_03.Thm_UnitaryProducts_PaperProof_clock_profile_subcell
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ f (t - clock t)) volume k (k + 1) ∧
    (∫ t in (k : ℝ)..(k + 1), f (t - clock t)) =
      (∫ t in (k : ℝ)..(k + 1 / 2), f (t - k)) +
      (∫ t in ((k : ℝ) + 1 / 2)..(k + 1), f (t - k - 1)) ∧
    (∫ t in (k : ℝ)..(k + 1), f (t - clock t)) =
      ∫ u in (-(1 / 2) : ℝ)..(1 / 2), f u := by
  have hleft := clock_profile_subcell (k : ℤ) hf (a := 0) (b := 1 / 2)
    (by norm_num) (by norm_num) le_rfl
  have hright := clock_profile_subcell ((k : ℤ) + 1) hf (a := -(1 / 2)) (b := 0)
    (by norm_num) le_rfl (by norm_num)
  have he : (k : ℝ) + 1 + -(1 / 2) = k + 1 / 2 := by ring
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, add_zero, he] at hleft hright
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft.1 hright.1
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(1 / 2)) 0) (hf.intervalIntegrable 0 (1 / 2))
  refine ⟨hleft.1.trans hright.1, ?_, ?_⟩
  · rw [← hsplit, hleft.2, hright.2, intervalIntegral.integral_comp_sub_right]
    have htranslate := intervalIntegral.integral_comp_sub_right f ((k : ℝ) + 1)
      (a := (k : ℝ) + 1 / 2) (b := (k : ℝ) + 1)
    simp only [sub_add_eq_sub_sub] at htranslate
    rw [htranslate]
    simp only [sub_self, add_sub_cancel_left]
    norm_num
  · rw [← hsplit, hleft.2, hright.2, add_comm, hsum]
end UnitaryProducts.PaperProof
