-- Prove2me | solution 1 for GlobalTheory.LocM.StepBasis.exists_dual_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:07:10.51683+00:00
-- url     : https://prove2.me/submissions/d7ee98d4-6c8c-4631-b793-31f205fcc101

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValues
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombination
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Theorems.hex_39.hex_c8.Thm_GlobalTheory_LocM_StepBasis_coeff_eq
import Theorems.hex_8e.hex_76.Thm_GlobalTheory_LocM_StepBasis_isComb_dual
import Theorems.hex_37.hex_27.Thm_GlobalTheory_LocM_StepBasis_exists_corr
import Theorems.hex_a0.hex_da.Thm_GlobalTheory_LocM_StepBasis_isComb_corr
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_48.hex_fc.Thm_GlobalTheory_LieMet_left_pushE
import Theorems.hex_08.hex_c3.Thm_GlobalTheory_LocM_tanEv_baseChange
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_a5.hex_f3.Thm_GlobalTheory_TanFibre_existsUnique_tanEv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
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
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv TanM)
open scoped MonObj
open GlobalTheory.LieMet (tanOf isTan_tv tan_ext pushE left_pushE isTan_map)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepBasis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {X X₁ X₂ : Scheme.{0}} {t : SAB H X} {t₁ : SAB H X₁} {t₂ : SAB H X₂} {f₁ : X₁ ⟶ X} {f₂ : X₂ ⟶ X}
  (m₁ : SABMap t₁ t f₁) (m₂ : SABMap t₂ t f₂) {S : Type} [CommRing S] {x₁ : Sp S ⟶ X₁} {x₂ : Sp S ⟶ X₂}
  (hx : x₁ ≫ f₁ = x₂ ≫ f₂)
include hx
namespace GlobalTheory.LocM.StepBasis
theorem _root_.solution {V : X₁.Opens} (h : ⊤ ≤ x₁ ⁻¹ᵁ V) {n : ℕ} {m : Fin n → Γ(GlobalTheory.LieVB.omega t₁.G, V)}
    (hm : VB.IsFrame m) (a : GL (Fin n) S) :
    ∃ v : Fin n → (Sp (DualNumber S) ⟶ t₂.G.left), (∀ j, IsTanAtG t₂ x₂ (v j)) ∧
      (∀ u, IsTanAtG t₂ x₂ u → ∃! cf, IsCombAtG t₂ x₂ v cf u) ∧
      ∀ (k : Type) [CommRing k] (φ : S →+* k) (y₁ : Sp k ⟶ X₁) (y₂ : Sp k ⟶ X₂), spMap φ ≫ x₁ = y₁ → spMap φ ≫ x₂ = y₂ →
        ∀ u, IsTanAtG t₂ y₂ u → ∃ (w : Sp (DualNumber k) ⟶ t₁.G.left) (hw : IsTanAtG t₁ y₁ w) (h' : ⊤ ≤ y₁ ⁻¹ᵁ V),
          w ≫ m₁.φ = u ≫ m₂.φ ∧ IsCombAtG t₂ y₂ (fun j => spMap (Formalism.L2.Pj.dualMap φ) ≫ v j)
            (fun j => ∑ l, φ (a j l) * tanEv t₁ hw h' (m l)) u := by
  choose b hb hbe using fun j : Fin n =>
    (GlobalTheory.TanFibre.existsUnique_tanEv E H X₁ t₁ S x₁ V h n m hm fun l => (a⁻¹).1 l j).exists
  choose v hv hve using fun j => exists_corr m₂ m₁ hx.symm (hb j)
  refine ⟨v, hv, fun u hu => ?_, ?_⟩
  · obtain ⟨w, hw, e⟩ := exists_corr m₁ m₂ hx hu
    exact ⟨_, isComb_corr m₁ m₂ hx hb hv (fun j => (hve j).symm) hw hu e
      (isComb_dual h hb (A := a.1) (fun l j => hbe j l) hm a.inv_mul hw), fun cf hc =>
      coeff_eq h hb (fun l j => hbe j l) a.mul_inv hw (isComb_corr m₂ m₁ hx.symm hv hb hve hu hw e.symm hc)⟩
  · rintro k _ φ _ _ rfl rfl u hu
    have hx' : (spMap φ ≫ x₁) ≫ f₁ = (spMap φ ≫ x₂) ≫ f₂ := by rw [Category.assoc, Category.assoc, hx]
    have h' : ⊤ ≤ (spMap φ ≫ x₁) ⁻¹ᵁ V := (spMap φ).preimage_mono h
    obtain ⟨w, hw, e⟩ := exists_corr m₁ m₂ hx' hu
    have hb' (j) := isTan_map φ rfl (hb j)
    have hv' (j) := isTan_map φ rfl (hv j)
    have hc := isComb_dual h' hb' (A := a.1.map φ) (B := (a⁻¹).1.map φ) (fun l j => by
      rw [GlobalTheory.LocM.tanEv_baseChange E H X₁ t₁ S x₁ V h (b j) (hb j) k φ, hbe]
      rfl) hm (by rw [← Matrix.map_mul, a.inv_mul, Matrix.map_one _ φ.map_zero φ.map_one]) hw
    exact ⟨w, hw, h', e, isComb_corr m₁ m₂ hx' hb' hv' (fun j => by rw [Category.assoc, Category.assoc, hve]) hw hu e hc⟩
end GlobalTheory.LocM.StepBasis
