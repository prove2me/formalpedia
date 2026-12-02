-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.clock_error_eq_on_closed_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:56.300188+00:00
-- url     : https://prove2.me/submissions/3e1a12ac-943e-468a-98f3-cf4882448d37

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution {x : ℝ} (j : ℤ)
    (hx : |x - j| ≤ 1 / 2) : |(clock x : ℝ) - x| = |x - j| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  by_cases ht : x < (j : ℝ) + 1 / 2
  · have hq : clock x = j := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    rw [hq, abs_sub_comm]
  · have he : x = (j : ℝ) + 1 / 2 := by linarith
    subst x
    have hq : clock ((j : ℝ) + 1 / 2) = j + 1 := by
      unfold clock
      rw [show (j : ℝ) + 1 / 2 + 1 / 2 = (j : ℝ) + 1 by ring]
      simp
    rw [hq]
    push_cast
    ring_nf
end UnitaryProducts.Paper.UnitStepsProse
