-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.min_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:00:59.250006+00:00
-- url     : https://prove2.me/submissions/b2e4f85d-cd5f-45c0-9b35-f5ebb492371a

import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Definitions.hex_5b.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution {h c x : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hx : 0 ≤ x) :
    -(h / 8) * min x (Real.sqrt x / c) ≤ h / (32 * c ^ 2) + -(h / (8 * c)) * Real.sqrt x := by
  have hr : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hq : 0 < 1 / (4 * c ^ 2) := by positivity
  have hm : Real.sqrt x / c - 1 / (4 * c ^ 2) ≤ min x (Real.sqrt x / c) := by
    refine le_min ?_ (by linarith)
    have h0 : 0 ≤ (Real.sqrt x - 1 / (2 * c)) ^ 2 := sq_nonneg _
    have e : (Real.sqrt x - 1 / (2 * c)) ^ 2 = Real.sqrt x ^ 2 - Real.sqrt x / c + 1 / (4 * c ^ 2) := by
      field_simp
      ring
    nlinarith
  have e2 : h / (32 * c ^ 2) + -(h / (8 * c)) * Real.sqrt x =
      -(h / 8) * (Real.sqrt x / c - 1 / (4 * c ^ 2)) := by
    field_simp
    ring
  rw [e2]
  exact mul_le_mul_of_nonpos_left hm (by linarith)
end ReciprocityTheory.ChartRestriction.DS.S7
