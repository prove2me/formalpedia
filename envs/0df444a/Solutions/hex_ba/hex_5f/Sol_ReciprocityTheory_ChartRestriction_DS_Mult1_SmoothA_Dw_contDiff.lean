-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.Dw_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:36.126624+00:00
-- url     : https://prove2.me/submissions/dc004a08-8be5-4daa-ae78-4a8f21cb1d37

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Theorems.hex_c5.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_DX_contDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {Φ : Mat k r → ℂ} (hΦ : ContDiff ℝ ninf Φ) : ∀ l : List (Mat k r), ContDiff ℝ ninf (Dw l Φ)
  | [] => hΦ
  | X :: l => DX_contDiff (solution hΦ l) X
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
