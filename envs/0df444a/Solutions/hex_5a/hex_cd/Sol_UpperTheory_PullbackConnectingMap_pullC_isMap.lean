-- Prove2me | solution 1 for UpperTheory.PullbackConnectingMap.pullC_isMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:28:56.265217+00:00
-- url     : https://prove2.me/submissions/98947d6e-bcb6-4a27-8ccb-54385866ff26

import Mathlib
import Definitions.hex_05.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermCompatId
import Definitions.hex_cd.hex_df.Def_Development_AutomorphicArithmetic_GenericGermInjectivity_CoverGeneric
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FunctionFieldOfFiniteEtaleCover
import Definitions.hex_e2.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_PullbackRestriction_AppRes
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Definitions.hex_f7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominantStatement
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RiemannFormHermitianLattice
import Definitions.hex_dd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechHomologyEquivFamStatement
import Definitions.hex_4d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormRestrictAffineOpenStatement
import Definitions.hex_7f.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsComparisonFamilyNatural
import Theorems.hex_39.hex_0e.Thm_UpperTheory_PullbackConnectingMap_pullC_inj
import Theorems.hex_75.hex_0d.Thm_UpperTheory_PullbackConnectingMap_pullC_ninj
import Theorems.hex_ef.hex_ed.Thm_UpperTheory_PullbackConnectingMap_pullC_delta
import Theorems.hex_f7.hex_5e.Thm_UpperTheory_PullbackConnectingMap_mem_cechC
import Theorems.hex_84.hex_97.Thm_UpperTheory_PullbackConnectingMap_gm_pull
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_2b.hex_ba.Thm_GlobalTheory_PD_PullMap_pullC_delta
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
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
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1 GlobalTheory.W1.Lef
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.PullbackConnectingMap
open UpperTheory.GenericCoverClass
variable {Z Z' : Scheme.{0}} [IsIntegral Z] [IsIntegral Z'] {p : Z ⟶ Sp ℂ} {p' : Z' ⟶ Sp ℂ}
  [Smooth p] [Smooth p'] [inst : Algebra ℂ Z.functionField] [inst' : Algebra ℂ Z'.functionField]
  {ι κ : Type} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {U : ι → Z.Opens} {U' : κ → Z'.Opens} {B : Finset ι → Subalgebra ℂ Z.functionField}
  {B' : Finset κ → Subalgebra ℂ Z'.functionField}
namespace UpperTheory.PullbackConnectingMap
theorem _root_.solution (hinst : inst = ffAlg p) (hinst' : inst' = ffAlg p') (hU : IsAffCover p U B)
    (hU' : IsAffCover p' U' B') (f : Z' ⟶ Z) (hf : f ≫ p = p')
    (ψ : Z.functionField →ₐ[ℂ] Z'.functionField)
    (φ : DR ℂ Z.functionField →ₗ[ℂ] DR ℂ Z'.functionField) (τ : κ → ι) (hφ : IsDRMap ℂ ψ φ)
    (hψ : GermCompat f ψ) (hτ : ∀ i, U' i ≤ f ⁻¹ᵁ U (τ i)) (a : ℕ) :
    IsMap (omCx B a) (omCx B' a) (pullC τ φ) := by
  intro n x hx
  change x ∈ cechC (fun I => omB ℂ Z.functionField (B I) a) n at hx
  change pullC τ φ x ∈ cechC (fun I => omB ℂ Z'.functionField (B' I) a) n ∧
    pullC τ φ (deltaL ℂ ι _ x) = deltaL ℂ κ _ (pullC τ φ x)
  refine ⟨?_, pullC_delta τ φ x⟩
  rw [mem_cechC] at hx ⊢
  intro s
  by_cases hinj : Set.InjOn τ s
  · have hcard : (s.image τ).card = s.card := Finset.card_image_of_injOn hinj
    have hne : (s.image τ).Nonempty ↔ s.Nonempty := Finset.image_nonempty
    rw [pullC_inj τ φ x hinj]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hmem := (hx (s.image τ)).1 ⟨hne.2 hs.1, by rw [hcard]; exact hs.2⟩
      letI := algΓ p
      letI := algΓ p'
      rw [← gm_range p hinst hU a _ (hne.2 hs.1)] at hmem
      obtain ⟨y, hy⟩ := hmem
      apply Submodule.smul_of_tower_mem
      rw [← hy, ← gm_range p' hinst' hU' a s hs.1,
        ← gm_pull hinst hinst' hU hU' f hf ψ φ τ hφ hψ hτ a hs.1 y]
      exact LinearMap.mem_range_self _ _
    · rw [(hx (s.image τ)).2 (by rw [hne, hcard]; exact hs), map_zero, smul_zero]
  · rw [pullC_ninj τ φ x hinj]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
end UpperTheory.PullbackConnectingMap
