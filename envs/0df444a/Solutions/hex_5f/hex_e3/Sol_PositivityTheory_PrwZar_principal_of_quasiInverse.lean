-- Prove2me | solution 1 for PositivityTheory.PrwZar.principal_of_quasiInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:27:36.230824+00:00
-- url     : https://prove2.me/submissions/69a128b9-43a6-4c2c-b373-e74dc2e177bf

import Mathlib
import Definitions.hex_9f.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolQuasiInverse
import Definitions.hex_7b.hex_99.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_OneCompPrj
import Definitions.hex_64.hex_f7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_IsLBZb
import Definitions.hex_88.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLam
import Definitions.hex_7c.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KLiftSqToBase
import Definitions.hex_aa.hex_af.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibAmple
import Definitions.hex_47.hex_4e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ExistsQuat
import Definitions.hex_95.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfCls
import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_53.hex_c7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiIsMonHomIdPow
import Definitions.hex_62.hex_cb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ZarhinStatementOfDualCubeQiR
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_a6.hex_1e.Thm_PositivityTheory_PrwZar_exists_quat
import Theorems.hex_ec.hex_f8.Thm_PositivityTheory_PrwZar_isLB_zb
import Theorems.hex_5d.hex_63.Thm_PositivityTheory_PrwZar_kTriv_zb
import Theorems.hex_d0.hex_d9.Thm_PositivityTheory_PrwZar_lam_zb
import Theorems.hex_f0.hex_95.Thm_PositivityTheory_PrwZar_relAmple_zb
import Theorems.hex_9c.hex_79.Thm_PositivityTheory_PrwZar_zc_rigid
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.PrwZar
namespace PositivityTheory.PrwZar
theorem _root_.solution {S : Scheme.{0}} (A B : Over S) [GrpObj A] [GrpObj B] (P : LB (A ⊗ B).left)
    (l : A ⟶ B) (g : ℕ) (hA : IsAbelianScheme A) (hB : IsAbelianScheme B) (hgA : SmoothOfRelativeDimension g A.hom)
    (hgB : SmoothOfRelativeDimension g B.hom) (hD : IsDual A B P) (hD' : IsDual B A (swap P))
    (hpol : GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.IsPolarisation A B P l)
    (hq : ∃ (m : ℕ) (mu : B ⟶ A), 1 ≤ m ∧ IsMonHom mu ∧ l ≫ mu = 𝟙 A ^ m ∧ mu ≫ l = 𝟙 B ^ m) :
    ∃ c : Pic (G4 (A ⊗ B) ⊗ G4 (A ⊗ B)).left, IsPrincipalPol (G4 (A ⊗ B)) c := by
  obtain ⟨m, mu, hm, hmu, h₁, h₂⟩ := hq
  obtain ⟨α, hα, hα'⟩ := exists_quat (4 * m ^ 2 - 1)
  have := hpol.1
  refine ⟨zc hD.isLB l mu α, (zc_rigid hD l mu α).1, (zc_rigid hD l mu α).2, fun Ω _ _ s => ?_⟩
  obtain ⟨L, hL, ha, e⟩ := hpol.2 Ω s
  exact ⟨zb mu α s P L, isLB_zb mu α s hD.isLB hL,
    relAmple_zb hA hB hD hD' l mu α Ω s L hL e ha g hgA hgB m hm h₁ h₂ hα hα',
    kTriv_zb hA hB hD hD' l mu α Ω s L hL e m hm h₁ h₂ hα hα',
    lam_zb hA hB hD hD' l mu α Ω s L hL e⟩
end PositivityTheory.PrwZar
