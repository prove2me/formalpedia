-- Prove2me | solution 1 for GlobalTheory.NormRatio.ChrFin.adEquiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:27:07.664165+00:00
-- url     : https://prove2.me/submissions/443807ad-c7f5-4dd4-a218-da48428ddb8d

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_bb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelIntG
import Definitions.hex_ac.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOfFinitePartPowerInverse
import Theorems.hex_5a.hex_f4.Thm_GlobalTheory_NormRatio_ChrFin_toFinE_inc
import Theorems.hex_3f.hex_1c.Thm_GlobalTheory_NormRatio_ChrFin_toFinE_int
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fb.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_approx
import Theorems.hex_46.hex_fd.Thm_Formalism_L2_S_Pv_PsiTrCore_exists_approx
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx
import Theorems.hex_02.hex_78.Thm_GlobalTheory_AdelicApprox_exists_approx
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_BaseIdeleTriv_exists_approx
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_HeckeVal_exists_approx
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_HilbertRecip_exists_approx
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_98.hex_bd.Thm_GlobalTheory_LocalGlobalChar_exists_approx
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_d5.hex_d4.Thm_GlobalTheory_PointLattice_exists_approx
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_SuppLocal_adele_ext
import Theorems.hex_e9.hex_6e.Thm_GlobalTheory_TameVal_exists_approx
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_UnRep_SmallMat_exists_approx
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_VacuumCharacter_adele_ext
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_2e.hex_3b.Thm_HeckeCharacterValueBounds_GlobalTheory_CompanionTheory_CharValues_exists_approx
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
noncomputable section
open GlobalTheory GlobalTheory.NormRatio GlobalTheory.NormRatio.ChrFin
open Formalism.L2.JoinChr
namespace GlobalTheory.NormRatio.ChrFin
theorem _root_.solution (D : D7) (z : Formalism.MainNotions.StandardLatticesGL3.AE D) :
    GlobalTheory.Mem.Col2.SplitChar.adEquiv D z = GlobalTheory.BotFormula.toFinE D z := by
  refine GlobalTheory.PlaceIdem.adele_ext fun P => ?_
  let f1 : Formalism.MainNotions.StandardLatticesGL3.AE D →+* P.adicCompletion D.host.E :=
    (RestrictedProduct.evalRingHom _ P).comp (GlobalTheory.Mem.Col2.SplitChar.adEquiv D).toRingHom
  let f2 : Formalism.MainNotions.StandardLatticesGL3.AE D →+* P.adicCompletion D.host.E :=
    (RestrictedProduct.evalRingHom _ P).comp (GlobalTheory.BotFormula.toFinE D).toRingHom
  change f1 z = f2 z
  by_contra hne
  have hd : Valued.v (f1 z - f2 z) ≠ 0 := (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn, hv⟩ := GlobalTheory.Mem.Col2.SplitChar.exists_nat_val_lt P hd
  obtain ⟨a, r, hr, hz⟩ := GlobalTheory.Mem.Col2.SplitChar.exists_approx z hn
  have ha : f1 (Formalism.MainNotions.StandardLatticesGL3.inc D a) = f2 (Formalism.MainNotions.StandardLatticesGL3.inc D a) := by
    change GlobalTheory.Mem.Col2.SplitChar.adEquiv D (Formalism.MainNotions.StandardLatticesGL3.inc D a) P = GlobalTheory.BotFormula.toFinE D (Formalism.MainNotions.StandardLatticesGL3.inc D a) P
    rw [GlobalTheory.Mem.Col2.SplitChar.adEquiv_inc, toFinE_inc]
  have e1 : f1 z - f2 z = (n : P.adicCompletion D.host.E) * (f1 r - f2 r) := by
    rw [hz, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, ha]
    ring
  have h1 : Valued.v (f1 r) ≤ 1 := GlobalTheory.Mem.Col2.SplitChar.vl_le hr P
  have h2 : Valued.v (f2 r) ≤ 1 := toFinE_int D hr P
  have h3 : Valued.v (f1 r - f2 r) ≤ 1 := Valuation.map_sub_le _ h1 h2
  have h4 : Valued.v ((n : P.adicCompletion D.host.E)) = P.valuation D.host.E (n : D.host.E) := by
    rw [← map_natCast (algebraMap D.host.E (P.adicCompletion D.host.E)) n]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' P _
  have h5 : Valued.v (f1 z - f2 z) ≤ P.valuation D.host.E (n : D.host.E) := by
    rw [e1, map_mul, h4]
    exact mul_le_of_le_one_right' h3
  exact absurd (h5.trans_lt hv) (lt_irrefl _)
end GlobalTheory.NormRatio.ChrFin
