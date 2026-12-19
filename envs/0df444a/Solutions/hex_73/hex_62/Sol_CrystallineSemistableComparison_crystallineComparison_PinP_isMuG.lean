-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.PinP.isMuG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:29:37.97624+00:00
-- url     : https://prove2.me/submissions/b23513e3-a8b4-44d7-8e2c-a4250c850314

import Definitions.hex_14.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_MmPull
import Definitions.hex_dd.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_IsMuMmG
import Theorems.hex_e2.hex_8c.Thm_CrystallineSemistableComparison_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_b3.hex_7b.Thm_P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
variable {O : Type} [CommRing O] (F : B.Fn O) {b₀ b₁ : Base} {h₀ : b₀.t = 1} {h₁ : b₁.t = 1} {κ₀ : O →+* b₀.R ⧸ b₀.I}
  {κ₁ κm : O →+* b₁.R ⧸ b₁.I} {Λ₀ Λ₁ : Type} [CommRing Λ₀] [CommRing Λ₁] {c₀ : Λ₀ →+* b₀.R} {c₁ : Λ₁ →+* b₁.R} {w : Λ₀ →+* Λ₁}
namespace CrystallineSemistableComparison.crystallineComparison.PinP
theorem _root_.solution (wn : b₀.R →+* b₁.R) (e : ℕ) (m₁ : Mor (F.cr b₀ h₀ κ₀) (F.cr b₁ h₁ κm) wn)
    (m₂ : Mor (F.cr b₁ h₁ κm) (F.cr b₁ h₁ κ₁) (RingHom.id _)) (k₁ : ∀ a, wn (c₀ a) = c₁ (w a))
    (k₂ : ∀ a, RingHom.id _ (c₁ a) = c₁ (RingHom.id _ a))
    (p₁ : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κm).obj B₀), (show (F.ptK κ₀).obj B₀ from m₁.pt.app B₀ y).1.2 = y.1.2)
    (p₂ : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₁).obj B₀) (φ : B₀ →+* B₀), (∀ x, φ x = x ^ e) →
      (show (F.ptK κm).obj B₀ from m₂.pt.app B₀ y).1.2 = F.Pt.map (CommRingCat.ofHom φ) y.1.2) :
    IsMuG F wn e ((B.omMor m₁ w k₁).comp (σ'' := w) (B.omMor m₂ (RingHom.id _) k₂)) := by
  refine ⟨fun T => RingEquiv.refl T.B, fun _ _ => rfl, fun T => ⟨le_of_eq (Ideal.map_id _), fun _ _ => rfl⟩,
    fun T => Ideal.map_id _, fun _ _ => rfl, fun T h φ hφ => ?_⟩
  have e1 : Ideal.quotientMap T.J (RingEquiv.refl T.B).toRingHom h = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  have e2 := (p₁ _ (m₂.pt.app _ T.y)).trans (p₂ _ T.y φ hφ)
  refine Eq.trans ?_ e2
  refine (congrArg (fun g => F.Pt.map (CommRingCat.ofHom g) _) e1).trans ?_
  exact congrFun (congrArg (fun t => (ConcreteCategory.hom t : _ → _)) (F.Pt.map_id (CommRingCat.of (T.B ⧸ T.J)))) _
end CrystallineSemistableComparison.crystallineComparison.PinP
