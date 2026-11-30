-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_AB_le_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:23:58.647529+00:00
-- url     : https://prove2.me/submissions/51c16711-44cb-4e85-89a8-a09cab31d86f

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (b : ℝ) (hb : AS k r + 1 ≤ b) : AB k r ≤ b := by
  unfold AB
  unfold AS nR at hb
  push_cast at hb
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [sq_nonneg ((k : ℝ) + r), sq_nonneg ((r : ℝ) + 1),
    mul_nonneg (sq_nonneg (2 * (r : ℝ) + k + 1)) (by positivity : (0 : ℝ) ≤ 2 * r + k)]
end ReciprocityTheory.ChartRestriction.DS.Mult1
