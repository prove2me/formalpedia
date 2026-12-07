-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBASM.builtBounds2CptOfLeaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:57:23.515069+00:00
-- url     : https://prove2.me/submissions/29c4020a-097a-48c5-afd1-261ed4ce4f6f

import Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_0d.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalPositiveCompactSupport
import Definitions.hex_3e.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalPositiveCompactSupport
import Definitions.hex_8c.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfLeaves
import Theorems.hex_08.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBASM_waveLocB_of_cpt
import Theorems.hex_1f.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBASM_liftLocB_of_cpt
import Theorems.hex_30.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBASM_builtBounds2CptOfParts
import Theorems.hex_e7.hex_f5.Thm_Formalism_FourierDecayAlt_P_PBASM_germLocB_of
import Theorems.hex_ae.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBASM_thrPos
import Theorems.hex_cb.hex_de.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_pStdC_of
import Theorems.hex_ae.hex_df.Thm_Formalism_FourierDecayAlt_P_integral_bound_of_parts
import Theorems.hex_cf.hex_f7.Thm_Formalism_FourierDecayAlt_P_positivity_bound
import Theorems.hex_52.hex_9a.Thm_Formalism_FourierDecayAlt_P_vector_valued_types


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField
namespace Formalism.FourierDecayAlt.P.PBASM
theorem _root_.solution : BuiltBounds2CptOfLeaves := by
  intro hRH hHT hDL hTL hDT hTR hGP hD
  have hPSC : P5.ThmPActualCpt → StandardPairingDecay.PStdC := fun hA => StandardPairingDecay.pStdC_of hA hRH hHT
  have hI : P5.ThmPActualCpt → IntB := fun hA => integral_bound_of_parts (hPSC hA) (hD hA)
  exact builtBounds2CptOfParts (waveLocB_of_cpt hPSC) (liftLocB_of_cpt hDL) hTL (fun _ => hDT)
    (fun _ => vector_valued_types) (fun _ => hTR) (fun hA => germLocB_of (hI hA) hGP) positivity_bound hI hD
    (fun _ => thrPos)
end Formalism.FourierDecayAlt.P.PBASM
