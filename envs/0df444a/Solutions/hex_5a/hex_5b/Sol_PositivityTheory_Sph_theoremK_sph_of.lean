-- Prove2me | solution 1 for PositivityTheory.Sph.theoremK_sph_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:55:29.325483+00:00
-- url     : https://prove2.me/submissions/8f6a3ed4-714a-4e25-a2ef-e7b4cea7463e

import Definitions.hex_3c.hex_93.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_CloseSph
import Definitions.hex_23.hex_aa.Def_Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_RamifiedMultiplicityOne
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_29.hex_7d.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FinInert
import Definitions.hex_90.hex_90.Def_Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f9.hex_6d.Thm_GlobalTheory_HeisDer_derEx
import Theorems.hex_68.hex_c8.Thm_P2M_PositivityTheory_ThKR_archLie__48bb16043450
import Theorems.hex_88.hex_33.Thm_P2M_PositivityTheory_ThKR_kReal__54d063366b4b
import Theorems.hex_b3.hex_1f.Thm_PositivityTheory_RL_derEx
import Theorems.hex_ea.hex_fa.Thm_PositivityTheory_Sph_Tr_closeSph
import Theorems.hex_8a.hex_9c.Thm_PositivityTheory_Sph_finInert_of
import Theorems.hex_24.hex_4b.Thm_PositivityTheory_Sph_sphTri_of
import Theorems.hex_0c.hex_43.Thm_PositivityTheory_Sph_vacInert
import Theorems.hex_df.hex_3f.Thm_PositivityTheory_ThKF_kCoinv
import Theorems.hex_f7.hex_77.Thm_PositivityTheory_ThKH_Locrep_locRepEx
import Theorems.hex_f6.hex_8b.Thm_PositivityTheory_ThKR_lieSecond2
import Theorems.hex_1c.hex_ee.Thm_PositivityTheory_ThKR_localLift_holds
import Theorems.hex_37.hex_41.Thm_PositivityTheory_ThKR_siegel_of_core
import Theorems.hex_d3.hex_bb.Thm_PositivityTheory_ThKR_splitFacts_of
import Theorems.hex_20.hex_fa.Thm_PositivityTheory_ThKW_S_weilEx
import Theorems.hex_b9.hex_cf.Thm_PositivityTheory_ThKW_weilEx
import Theorems.hex_95.hex_2b.Thm_PositivityTheory_ThK_finInert_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Sph
open PositivityTheory.ThKR GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.Sph
theorem _root_.solution (h1 : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (h9 : SiegelCore) (h11 : GlobalTheory.ThK.Dbl.EisBL)
    (h12 : GlobalTheory.ThK.Dbl.SiegelWeilStd) (hS : SphSplit) (hH : HoweInert) (hF : SphFun) :
    ThetaIntegralsAgree ∧ LocalMatching :=
  Tr.closeSph (splitFacts_of h1).kCoinv (splitFacts_of h1).soCoinv (splitFacts_of h1).ramifiedMultiplicityOne (splitFacts_of h1).finRam
    (splitFacts_of h1).finSplit (sphTri_of hS (vacInert hH)) (finInert_of (vacInert hH) hF PositivityTheory.ThKH.Locrep.locRepEx)
    (lieSecond2 localLift_holds PositivityTheory.RL.derEx) (archLie' localLift_holds) (kReal' localLift_holds) (siegel_of_core h9) h11 h12
    PositivityTheory.ThKW.weilEx
end PositivityTheory.Sph
