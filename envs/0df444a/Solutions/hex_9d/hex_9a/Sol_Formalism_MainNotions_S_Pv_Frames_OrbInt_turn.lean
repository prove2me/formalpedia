-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.OrbInt_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:56.925322+00:00
-- url     : https://prove2.me/submissions/c8c87d36-bdb8-40c7-ad90-33624f0b0821

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Theorems.hex_f9.hex_12.Thm_Formalism_MainNotions_S_Pv_Frames_besselIntg_turn
import Theorems.hex_80.hex_e1.Thm_Formalism_MainNotions_S_Pv_Frames_thE_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (L : LocBessel k r) (ka : ℝ) (hc : L.c = ((2 * ka : ℝ) : ℂ)) (f : Mx k r → (L.Wq →L[ℂ] L.Wp))
    (g : Mx k r) (ν : Measure (PairSp k r)) :
    OrbInt (turnL L ka) (turnF L ka f) (tTi k r * g * tT k r) (ν.map (thP k r)) = OrbInt L f g ν := by
  unfold OrbInt
  rw [← thE_coe, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show besselIntg (turnL L ka) (turnF L ka f) (tTi k r * g * tT k r) (thE k r p) = besselIntg L f g p
  rw [thE_coe, besselIntg_turn L ka hc f, conj_conjI]
end Formalism.MainNotions.S.Pv.Frames
