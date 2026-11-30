-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DualKernelLemmas.duality_of_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T14:12:44.38459+00:00
-- url     : https://prove2.me/submissions/336763b5-301a-4e0f-828e-ae52b4db313e

import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_18.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteOfEntries
import Definitions.hex_89.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialFlipCommuteDiagScalarOfFree
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Theorems.hex_5b.hex_74.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_d1a
import Theorems.hex_e3.hex_bc.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_d1b
import Theorems.hex_3d.hex_6f.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_d1c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DualKernelLemmas
open Finset Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.DualKernelLemmas
theorem _root_.solution : LetterDuality := ⟨d1a, d1b, d1c⟩
end Formalism.FourierDecayAlt.P.DualKernelLemmas
