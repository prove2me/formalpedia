-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OneLetterGaussOrth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:29:55.188487+00:00
-- url     : https://prove2.me/submissions/5c470884-a865-456a-bf26-b1ebbcbb0433

import Definitions.hex_e1.hex_4b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementB
import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_05.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussEveryOrthOf
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_71.hex_dd.Thm_Formalism_L2_Th1_CM_cm2
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_Th1_CM_cm3
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_b6.hex_47.Thm_Formalism_L2_Th1_D_FAux_model
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_00.hex_c8.Thm_ReciprocityTheory_ChartRestriction_L1_cm2
import Theorems.hex_5d.hex_b8.Thm_ReciprocityTheory_ChartRestriction_L1_cm3
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (cm2 cm3 cm4)
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.Th1.Top
theorem _root_.solution (h : OneLetterGaussEveryOrth) : OneLetterGaussOrth := by
  intro dK L hsq hd4 hcm l _ h5 hd hin ι
  obtain ⟨g2, g3, ε, hg, hε, hth⟩ := FAux.model l cm2 cm3 dK L hsq hd4 hcm h5 hd hin ι
  obtain ⟨s2, c, hc, hs2, e2, e3, es, tail⟩ := h dK L hsq hd4 hcm l h5 hd hin ι g2 g3 ε hg hε hth
  exact ⟨g2, g3, ε, s2, c, hc, hg, hε, hth, hs2, e2, e3, es, tail⟩
end Formalism.L2.Th1.Top
