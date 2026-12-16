-- Prove2me | solution 1 for GlobalTheory.ChartPull.exists_secOn_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:28:35.917874+00:00
-- url     : https://prove2.me/submissions/e4475992-bdbd-4e9b-8c1b-ae265c8156ac

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_5a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainNbhdNormalStatement
import Definitions.hex_e9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPullPreserveBasicOpensStatement
import Definitions.hex_22.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpensStatement
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfTwistedMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_f0.hex_3c.Thm_GlobalTheory_T_sections_pull_preserve_basic_opens
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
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
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.ChartPull
namespace GlobalTheory.ChartPull
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
    {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} {σ : 𝓞 E ≃+* 𝓞 E} (mu : TwMap σ t' t f) (U : S.Opens)
    (θ : ∀ i, Γ(t.G.left, t.G.hom ⁻¹ᵁ U ⊓ t.PP.L.U i)) (hθ : θ ∈ secOn t.PP.L (t.G.hom ⁻¹ᵁ U))
    (hne : ∀ y ∈ U, ∃ (g : t.G.left) (i : t.PP.L.ι), t.G.hom g = y ∧ g ∈ t.G.left.basicOpen (θ i))
    (U' : S'.Opens) (hle : U' ≤ f ⁻¹ᵁ U) :
    ∃ θ' : (∀ i, Γ(t'.G.left, t'.G.hom ⁻¹ᵁ U' ⊓ t'.PP.L.U i)), θ' ∈ secOn t'.PP.L (t'.G.hom ⁻¹ᵁ U') ∧
      ∀ y ∈ U', ∃ (g : t'.G.left) (i : t'.PP.L.ι), t'.G.hom g = y ∧ g ∈ t'.G.left.basicOpen (θ' i) := by
  obtain ⟨w, hw, -⟩ := mu.lin
  have sq := mu.cart.1
  have hW : t'.G.hom ⁻¹ᵁ U' ≤ mu.cm.F ⁻¹ᵁ (t.G.hom ⁻¹ᵁ U) := by
    intro g hg
    show t.G.hom (mu.cm.F g) ∈ U
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact hle hg
  obtain ⟨θ', hθ', hval⟩ := GlobalTheory.T.sections_pull_preserve_basic_opens _ _ mu.cm.F t.PP.L t'.PP.L w hw t.PP.isLB t'.PP.isLB _ θ hθ _ hW
  refine ⟨θ', hθ', fun y hy => ?_⟩
  obtain ⟨g, j, hg, hgj⟩ := hne (f y) (hle hy)
  obtain ⟨g', hg', hy'⟩ := Scheme.exists_preimage_of_isPullback sq g y hg
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (t'.PP.isLB.cover.ge (Set.mem_univ g'))
  have hgU : g' ∈ t'.G.hom ⁻¹ᵁ U' := by show t'.G.hom g' ∈ U'; rw [hy']; exact hy
  have hj : mu.cm.F g' ∈ t.PP.L.U j := by rw [hg']; exact (t.G.left.basicOpen_le _ hgj).2
  exact ⟨g', i, hy', (hval g' i j hgU hi hj).2 (by rw [hg']; exact hgj)⟩
end GlobalTheory.ChartPull
