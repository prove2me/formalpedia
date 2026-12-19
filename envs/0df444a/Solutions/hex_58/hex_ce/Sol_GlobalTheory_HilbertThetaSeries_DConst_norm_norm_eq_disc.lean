-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.DConst.norm_norm_eq_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T17:33:56.331398+00:00
-- url     : https://prove2.me/submissions/130fce97-fad5-4132-8a6d-e2ad0cbe34a5

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Theorems.hex_e7.hex_86.Thm_GlobalTheory_HilbertThetaSeries_DConst_absNorm_coprime_of_away
import Theorems.hex_3f.hex_d3.Thm_GlobalTheory_HilbertThetaSeries_DConst_diff_cofactor
import Theorems.hex_65.hex_1c.Thm_GlobalTheory_HilbertThetaSeries_DConst_norm_intCast_eq_natAbs
import Theorems.hex_87.hex_43.Thm_GlobalTheory_HilbertThetaSeries_DConst_norm_norm_eq_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f0.hex_5e.Thm_Formalism_L2_G_Triv_exists_place
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_14.hex_ec.Thm_Formalism_LFunctionChainParameters_LChain2_exists_place
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a7.hex_46.Thm_Formalism_MainNotions_G_exists_place
import Theorems.hex_96.hex_34.Thm_Formalism_MainNotions_Gaps_LG_exists_place
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_CMVal_InhabK_exists_place
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_HilbertThetaSeries_DenP_exists_place
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_HilbertThetaSeries_denominators_prime_to
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_Mem_GJModel_exists_place
import Theorems.hex_f3.hex_fb.Thm_GlobalTheory_NormSum_RepAt_exists_place
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_87.hex_92.Thm_GlobalTheory_TransferCompare_exists_place
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DConst
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.DConst
theorem _root_.solution {p : ℕ} [Fact p.Prime] (δ c : F) (hδ : IsDel p δ) (hc : PUnit p (c / δ)) :
    ‖((Algebra.norm ℚ c : ℚ) : ℚ_[p])‖ = ‖(((discr F).natAbs : ℚ) : ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  obtain ⟨hδ0, -, -, d, -, hd, -, -, hdu⟩ := denominators_prime_to F p hp δ hδ
  obtain ⟨J, hJ, hJw⟩ := diff_cofactor δ hδ d hd hdu
  have hd0 : (d : F) ≠ 0 := by
    obtain ⟨w, hw⟩ := DenP.exists_place (F := F) hp
    intro h
    have := hdu w hw
    rw [h, zero_div, map_zero] at this
    exact zero_ne_one this
  have hcd : PUnit p (c / d) := fun w hw => by
    have e : c / (d : F) = (c / δ) / ((d : F) / δ) := by field_simp
    rw [e, map_div₀, hc w hw, hdu w hw, div_one]
  have h1 := norm_norm_eq_one (p := p) _ hcd
  have e2 : c = c / d * d := by field_simp
  have hJc := absNorm_coprime_of_away hp J hJw
  have hnd : (Algebra.norm ℤ d).natAbs = (discr F).natAbs * Ideal.absNorm J := by
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul, NumberField.absNorm_differentIdeal (K := F)]
  have h2 : ‖((Algebra.norm ℚ (d : F) : ℚ) : ℚ_[p])‖ = ‖(((discr F).natAbs : ℚ) : ℚ_[p])‖ := by
    rw [← Algebra.coe_norm_int, norm_intCast_eq_natAbs, hnd, Nat.cast_mul, Rat.cast_mul, norm_mul,
      Rat.cast_natCast (Ideal.absNorm J : ℕ), Padic.norm_natCast_eq_one_iff.2 hJc.symm, mul_one]
  rw [e2, map_mul, Rat.cast_mul, norm_mul, h1, one_mul, h2]
end GlobalTheory.HilbertThetaSeries.DConst
