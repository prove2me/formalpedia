-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.KP.Top.stepPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T04:44:59.566806+00:00
-- url     : https://prove2.me/submissions/487d26fb-aa5d-4e01-84e9-d71817607f83

import Definitions.hex_ab.hex_97.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_PstScalMem
import Definitions.hex_a6.hex_30.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_PlusOp
import Definitions.hex_43.hex_33.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_LatticeLinearHolds
import Definitions.hex_c5.hex_f3.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_StepTie
import Definitions.hex_fc.hex_71.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_StepPlus
import Definitions.hex_70.hex_a1.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_LevelLatticeOf
import Definitions.hex_40.hex_9b.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_FinalLL
import Theorems.hex_40.hex_23.Thm_Formalism_InvariantFactorPaths_KP_Top_pairStep
import Theorems.hex_13.hex_02.Thm_Formalism_InvariantFactorPaths_KP_Top_latPlus
import Theorems.hex_dd.hex_93.Thm_Formalism_InvariantFactorPaths_KP_Top_plLin
import Theorems.hex_6f.hex_69.Thm_Formalism_InvariantFactorPaths_KP_Top_commPL
import Theorems.hex_8e.hex_0e.Thm_Formalism_InvariantFactorPaths_KP_Top_paramPL
import Theorems.hex_72.hex_be.Thm_Formalism_InvariantFactorPaths_KP_LL_StepPlus_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.KP Formalism.InvariantFactorPaths.KP.Top
open Formalism.InvariantFactorPaths.KP.LL
namespace Formalism.InvariantFactorPaths.KP.Top
theorem _root_.solution : PlusCondition := StepPlus_of pairStep latPlus plLin commPL paramPL
end Formalism.InvariantFactorPaths.KP.Top
