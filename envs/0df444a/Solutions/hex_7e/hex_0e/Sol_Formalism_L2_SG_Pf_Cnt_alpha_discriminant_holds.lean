-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.alpha_discriminant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:53:01.860645+00:00
-- url     : https://prove2.me/submissions/b40fe360-4789-4f24-a0f3-56812187950a

import Mathlib
import Definitions.hex_60.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiagonalFormCounting
import Definitions.hex_0c.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscriminantNormShapesTer
import Definitions.hex_83.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingData
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Theorems.hex_3b.hex_f7.Thm_Formalism_L2_SG_Pf_Cnt_unitary_discriminant_model
import Theorems.hex_a3.hex_70.Thm_Formalism_L2_SG_Pf_G5_alphaDisc_of_discOnto
import Theorems.hex_72.hex_05.Thm_Formalism_L2_SG_Pf_discriminantNormShapes_discOnto_of_uDModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : AlphaDisc :=
  Formalism.L2.SG.Pf.G5.alphaDisc_of_discOnto
    (Formalism.L2.SG.Pf.discriminantNormShapes.discOnto_of_uDModel Formalism.L2.SG.Pf.Cnt.unitary_discriminant_model)
end Formalism.L2.SG.Pf.Cnt
