-- Prove2me | solution 1 for GlobalTheory.OmegaHT.norm_root_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T06:41:05.012523+00:00
-- url     : https://prove2.me/submissions/7b1a7cd8-afbc-4abe-9b37-573b34198b48

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLatLie
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZero
import Definitions.hex_97.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScaling
import Definitions.hex_24.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
import Definitions.hex_04.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamLatticeTangentCombination
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeTangentCombination
import Definitions.hex_95.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulTmul
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatDRSubsetLatHT
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_2a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatementStatement
import Definitions.hex_f7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatementStatement
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRingStatement
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatementStatement
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatementStatement
import Definitions.hex_b8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatementStatement
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGlueStatementStatement
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBundleOfLinkSpanGlueStatement
import Definitions.hex_59.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatementStatement
import Definitions.hex_fc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatementStatement
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentation
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_61.Thm_GlobalTheory_ChainPts_FrameNorm_norm_valF_le_one
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_25.hex_13.Thm_GlobalTheory_FlagChain_Same_le
import Theorems.hex_f3.hex_22.Thm_GlobalTheory_GenBd_norm_valF_le_one
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_HTLine_norm_valF_le_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.OmegaHT
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  {t : SAB H X} {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
namespace GlobalTheory.OmegaHT
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {p : ℕ}
    [Fact p.Prime] (hC : ‖(p : C)‖ = (p : ℝ)⁻¹) {π : Γ(B.X, ⊤)} (hπ : IsRootOfP p π (p - 1)) (w : Sp ↥(intO C) ⟶ B.X) :
    ‖valF (spMap (intO C).subtype ≫ w) ⊤ π‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := hπ
  have hu1 : ‖valF (spMap (intO C).subtype ≫ w) ⊤ (u : Γ(B.X, ⊤))‖ ≤ 1 := GlobalTheory.GenBd.norm_valF_le_one w ⊤ le_top _
  have e : valF (spMap (intO C).subtype ≫ w) ⊤ π ^ (p - 1) =
      valF (spMap (intO C).subtype ≫ w) ⊤ (u : Γ(B.X, ⊤)) * p := by
    have h : ⊤ ≤ (spMap (intO C).subtype ≫ w) ⁻¹ᵁ ⊤ := le_top
    rw [valF, valF, dif_pos h, dif_pos h, ← map_pow, ← map_pow, hu, map_mul, map_mul, map_natCast, map_natCast]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  refine le_of_pow_le_pow_left₀ hn (Real.rpow_nonneg (by linarith) _) ?_
  rw [← norm_pow, e, norm_mul, hC, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_sub hp.one_lt.le,
    Nat.cast_one, neg_mul, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_neg_one]
  exact mul_le_of_le_one_left (by positivity) hu1
end GlobalTheory.OmegaHT
