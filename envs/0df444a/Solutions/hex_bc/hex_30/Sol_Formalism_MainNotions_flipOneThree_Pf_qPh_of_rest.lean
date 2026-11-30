-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qPh_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:15.147072+00:00
-- url     : https://prove2.me/submissions/cdfdba76-c0c5-47da-b424-7fee2ee17231

import Definitions.hex_cb.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TheoremIOfTwoLetterClausesContraction
import Definitions.hex_3c.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TwoLetterLatticeGaussInverse
import Definitions.hex_23.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ContractionOfPairingLemmas
import Definitions.hex_af.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubCoeffP
import Definitions.hex_60.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ImportsAlt
import Definitions.hex_6c.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYDPsiMonomial
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TopLinePOf
import Definitions.hex_ea.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetYNeZero
import Definitions.hex_b5.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsP
import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Theorems.hex_84.hex_bb.Thm_Formalism_MainNotions_flipOneThree_Pf_bilinP
import Theorems.hex_5b.hex_03.Thm_Formalism_MainNotions_flipOneThree_Pf_detDivP
import Theorems.hex_5d.hex_87.Thm_Formalism_MainNotions_flipOneThree_Pf_detFactsP
import Theorems.hex_e5.hex_12.Thm_Formalism_MainNotions_flipOneThree_Pf_numP
import Theorems.hex_52.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_qPh_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hTau : TauP) (hSm : SmithP) : QPh :=
  qPh_of hTau hSm bilinP detFactsP numP detDivP
end Formalism.MainNotions.flipOneThree.Pf
