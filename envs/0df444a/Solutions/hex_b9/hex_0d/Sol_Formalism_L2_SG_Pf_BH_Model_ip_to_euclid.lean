-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Model.ip_to_euclid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:39:50.800134+00:00
-- url     : https://prove2.me/submissions/15cd7d02-791a-43d6-9a9c-5b2e805cbb23

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Model
namespace Formalism.L2.SG.Pf.BH.Model
theorem _root_.solution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (F : ℝ → ℝ≥0∞) :
    ∫⁻ y : E, F (‖y‖ ^ 2) = ∫⁻ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), F (‖x‖ ^ 2) := by
  let φ := (stdOrthonormalBasis ℝ E).repr
  have hφ : MeasurePreserving φ := φ.measurePreserving
  have he : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  rw [← hφ.lintegral_comp_emb he (fun x => F (‖x‖ ^ 2))]
  refine lintegral_congr fun y => ?_
  rw [LinearIsometryEquiv.norm_map]
end Formalism.L2.SG.Pf.BH.Model
