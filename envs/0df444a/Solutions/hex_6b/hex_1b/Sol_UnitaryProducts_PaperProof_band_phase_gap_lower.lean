-- Prove2me | solution 1 for UnitaryProducts.PaperProof.band_phase_gap_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:55.770389+00:00
-- url     : https://prove2.me/submissions/79aa0b28-2950-4638-8ca5-c945861e2655

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_1a.hex_fa.Thm_UnitaryProducts_Paper_angularDistance_isLeast
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x y w γ : ℝ}
    (hwidth : |x - y| ≤ w) (hgap : γ ≤ |x - y|) :
    min (2 * π - w) γ ≤ angularDistance x y := by
  obtain ⟨k, hk⟩ := (angularDistance_isLeast x y).1
  rw [← hk]
  by_cases hz : k = 0
  · simpa only [hz, Int.cast_zero, mul_zero, add_zero] using
      (min_le_right (2 * π - w) γ).trans hgap
  · have hb := abs_le.mp hwidth
    rcases lt_or_gt_of_ne hz with hn | hp
    · have hn' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hm := mul_le_mul_of_nonneg_left hn' two_pi_pos.le
      have hroute : 2 * π - w ≤ -(x - y + 2 * π * k) := by linarith [hb.2]
      exact (min_le_left _ _).trans (hroute.trans (neg_le_abs _))
    · have hp' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hm := mul_le_mul_of_nonneg_left hp' two_pi_pos.le
      have hroute : 2 * π - w ≤ x - y + 2 * π * k := by linarith [hb.1]
      exact (min_le_left _ _).trans (hroute.trans (le_abs_self _))
end UnitaryProducts.PaperProof
