-- Prove2me | solution 1 for GlobalTheory.DepthBig.v_le_of_mem_shiftId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:52:58.573775+00:00
-- url     : https://prove2.me/submissions/0e588adc-a06b-4bfa-ad51-6243e66b2110

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsValuationOneElementAtGridPlaces
import Definitions.hex_fc.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualHomLatticeModulusShiftLocalEqLatO
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_40.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiPrimitiveStandardFramesBesselLevel
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSmulMemHatLattice
import Theorems.hex_44.hex_6d.Thm_GlobalTheory_DepthBig_exists_modulBar_notMem
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f0.hex_0b.Thm_GlobalTheory_AscFin_PrimStd_modulBar_ne_bot
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_FunObj_Good_valued_alg
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_FunObj_depthAt_w
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_LFun_valued_alg
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.DepthBig
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.DepthBig
theorem _root_.solution (G : GridData L sc) {v : GlobalTheory.FinPl.Pl D} (hv : v ∈ G.pl.S0) {a : D.host.E}
    (ha : a ∈ shiftId G) :
    Valued.v (algebraMap D.host.E (Kw (G.pl.w v)) a) ≤ WithZero.exp (-(cosExp G (G.pl.w v) : ℤ)) := by
  obtain ⟨c, hc, hcw⟩ := exists_modulBar_notMem G hv
  have h0 : ((G.pl.modulBar sc : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact GlobalTheory.AscFin.PrimStd.modulBar_ne_bot G.pl sc
  have hm : algebraMap (𝓞 D.host.E) D.host.E c * a ∈
      ((G.pl.modul sc : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) := by
    have := FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (𝓞 D.host.E)⁰).2 ⟨c, hc, rfl⟩) ha
    rwa [shiftId, mul_left_comm, mul_inv_cancel₀ h0, mul_one] at this
  obtain ⟨o, ho, hoe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 D.host.E)⁰).1 hm
  have hle : G.pl.modul sc ≤ (G.pl.w v).asIdeal ^ G.pl.depth sc v := by
    unfold Places.modul
    exact Ideal.prod_le_inf.trans (Finset.inf_le hv)
  have h1 : (G.pl.w v).valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E o) ≤
      WithZero.exp (-(G.pl.depth sc v : ℤ)) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ _).2 (hle ho)
  have h2 : (G.pl.w v).valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E c) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm ((G.pl.w v).intValuation_le_one c)
      (not_lt.1 fun h => hcw (((G.pl.w v).intValuation_lt_one_iff_mem c).1 h))
  rw [hoe, map_mul, h2, one_mul] at h1
  rw [(depthAt_w G hv).1, Good.valued_alg]
  exact h1
end GlobalTheory.DepthBig
