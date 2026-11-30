-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.contravariant_word_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:19.372279+00:00
-- url     : https://prove2.me/submissions/89765d50-ddb1-42fa-bff8-a91b170aa551

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_13.hex_d7.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_contravariant_flip
import Theorems.hex_73.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_list_adjoint
import Theorems.hex_cd.hex_07.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_word_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : ContraWord := by
  intro k V P R _ _ _ _ _ S B h n x y
  refine ⟨fun g => ⟨pairing_word_adjoint S B h g x y, ?_⟩, fun m => ⟨pairing_list_adjoint S B h _ x y, ?_⟩⟩
  · have := pairing_word_adjoint S _ (contravariant_flip S B h) g y x
    rwa [LinearMap.flip_apply, LinearMap.flip_apply] at this
  · have := pairing_list_adjoint S _ (contravariant_flip S B h) m.1.toList y x
    rwa [LinearMap.flip_apply, LinearMap.flip_apply] at this
end Formalism.CohomologicalDescent.BinaryFormsExample
