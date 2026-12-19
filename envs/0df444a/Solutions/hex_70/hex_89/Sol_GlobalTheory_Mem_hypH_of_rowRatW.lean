-- Prove2me | solution 1 for GlobalTheory.Mem.hypH_of_rowRatW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:44:45.519962+00:00
-- url     : https://prove2.me/submissions/61aa1b54-4e1d-4f16-9c52-f27edd6e3e7b

import Mathlib
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_dd.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesCoverExistsIff_7eb5d24567d9e698
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_ac.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Hypotheses3OfSiegelWeil
import Definitions.hex_8f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AtDatMultEq
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoMemOfMkEq
import Definitions.hex_aa.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DoublingInputsImply
import Theorems.hex_69.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sw
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_55.hex_91.Thm_Formalism_InvariantFactorPaths_PW_GlRel_sw
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_82.Thm_GlobalTheory_Hk3_howeUnram_holds
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Mem_LiteralAutomorphy_hypH_of
import Theorems.hex_b1.hex_54.Thm_GlobalTheory_Mem_R3_Rw_MultAt_atDat_multEq
import Theorems.hex_30.hex_ca.Thm_GlobalTheory_Published_HeckeLPartialContinuation_holds
import Theorems.hex_e6.hex_15.Thm_GlobalTheory_hypotheses3_of_siegelWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution : PrM → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.CasselmanWallach → GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitarySchrodinger → GlobalTheory.Published.SiegelEisensteinContinuation → GlobalTheory.Published.SiegelEisensteinSimplePole → GlobalTheory.Published.UnramifiedDoublingGL → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.SchurOrthogonalitySquareIntegrable → GlobalTheory.Published.RegularisedSiegelWeilFirstTerm → RowRatW → HypH :=
  fun m hm dc cw ws sw e1 e2 ud bz so rs r =>
    hypH_of dc (GlobalTheory.hypotheses3_of_siegelWeil GlobalTheory.Hk3.howeUnram_holds m.m3 m.m4 hm dc cw ws sw e1 e2 ud bz m.m14 so) rs GlobalTheory.Published.HeckeLPartialContinuation_holds
      (GlobalTheory.Mem.R3.Rw.MultAt.atDat_multEq m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14) r
end GlobalTheory.Mem
