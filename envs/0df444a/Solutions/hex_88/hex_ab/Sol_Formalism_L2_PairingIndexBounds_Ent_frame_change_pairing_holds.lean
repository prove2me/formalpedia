-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.frame_change_pairing_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:12.171025+00:00
-- url     : https://prove2.me/submissions/6064dcfe-842b-42b4-a9cb-d3e7d0ac6302

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Theorems.hex_79.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Ent_pairing_series_linear_form_holds
import Theorems.hex_e2.hex_51.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_pairD_linSub
import Theorems.hex_20.hex_5b.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_evD_linT
import Theorems.hex_bc.hex_af.Thm_Formalism_L2_G_Pend_bc_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : XB := by
  intro p _ X Kc _ _ _ _ j La La' φ P f l R h
  rw [PairingSeriesCoefficients.pairD_linSub X Kc j (bc Kc φ) (fun x y hxy => by
    by_contra hne
    exact hxy (bc_ne Kc φ x y fun h' => hne h'.symm)) P f]
  refine pairing_series_linear_form_holds p X Kc j _ f l R fun d0 => ?_
  rw [h d0, PairingSeriesCoefficients.evD_linT]
end Formalism.L2.PairingIndexBounds.Ent
