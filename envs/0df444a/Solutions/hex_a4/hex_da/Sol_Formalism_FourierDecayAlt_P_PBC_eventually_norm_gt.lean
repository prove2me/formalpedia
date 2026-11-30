-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.eventually_norm_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:52.699069+00:00
-- url     : https://prove2.me/submissions/082bcfc7-ac50-4705-ad19-702c55c9bb72

import Definitions.hex_42.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCMean
import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (v : Fin f) (a : ℝ) : ∀ᶠ x in crystallineComparison.atInfAll f, a < ‖x v‖ := by
  have h : ∀ᶠ x in Filter.comap (fun x : crystallineComparison.V f => ‖x v‖) atTop, a < ‖x v‖ :=
    (Filter.eventually_gt_atTop a).comap _
  unfold crystallineComparison.atInfAll
  exact Filter.mem_iInf_of_mem v h
end Formalism.FourierDecayAlt.P.PBC
