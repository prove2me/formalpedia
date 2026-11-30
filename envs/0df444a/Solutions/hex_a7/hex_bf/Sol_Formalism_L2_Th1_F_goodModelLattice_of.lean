-- Prove2me | solution 1 for Formalism.L2.Th1.F.goodModelLattice_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:17:03.548528+00:00
-- url     : https://prove2.me/submissions/996a5b90-9082-42a9-8187-48e858267c0e

import Definitions.hex_e4.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinS2LimitFormula
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_6b.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_TaylorWp
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_TaylorSigma
import Definitions.hex_e5.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SigmaScale
import Definitions.hex_79.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_WeierstrassNumeratorDenominator
import Definitions.hex_77.hex_b7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_GoodModelLatticeGen
import Theorems.hex_cd.hex_bd.Thm_Formalism_L2_Th1_F_USer_goodModelLattice_gen
import Theorems.hex_93.hex_df.Thm_Formalism_L2_Th1_F_uSerLattice_of
import Theorems.hex_9a.hex_fa.Thm_Formalism_L2_Th1_F_homogeneity_thm
import Theorems.hex_45.hex_f7.Thm_Formalism_L2_Th1_F_series_map
import Theorems.hex_4a.hex_d4.Thm_Formalism_L2_Th1_F_sigmaEntire
import Theorems.hex_c2.hex_29.Thm_Formalism_L2_Th1_F_taylorSgStar_of
import Theorems.hex_bb.hex_23.Thm_Formalism_L2_Th1_F_taylorSigma_of
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Th1_F_taylor_deriv
import Theorems.hex_05.hex_2a.Thm_Formalism_L2_Th1_F_taylor_exp
import Theorems.hex_e2.hex_f5.Thm_Formalism_L2_Th1_F_taylor_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism.L2.Th1.CM (wpNum wpDen uSer IsGoodModel)
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open PowerSeries TaylorWp
namespace Formalism.L2.Th1.F
theorem _root_.solution (hp : POfLattice) (hn : WpNumDen) : GoodModelLattice := USer.goodModelLattice_gen homogeneity_thm hp series_map
    (taylorSigma_of taylor_ring taylor_deriv)
    (taylorSgStar_of (taylorSigma_of taylor_ring taylor_deriv) taylor_ring taylor_exp
      sigmaEntire)
    (uSerLattice_of hp hn)
end Formalism.L2.Th1.F
