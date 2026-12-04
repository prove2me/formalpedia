-- Prove2me | solution 1 for GlobalTheory.SymFrame.isTwistPull_of_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:11.742853+00:00
-- url     : https://prove2.me/submissions/eb0fc79b-5336-4029-9dfe-b2d3bfeaa811

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_66.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamEqOfCoefEq
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalOfIsTwistPull
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Theorems.hex_c1.hex_27.Thm_GlobalTheory_SymFrame_val_symGen
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_GlobalLift_val_symGen
import Theorems.hex_e2.hex_68.Thm_GlobalTheory_ThetaLin_isTwistPull_of_sval
import Theorems.hex_b1.hex_70.Thm_GlobalTheory_ThetaLin_lift_translT
import Theorems.hex_fd.hex_0e.Thm_GlobalTheory_ThetaLin_sval_of_isTwistPull
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_ThetaLin_translT_comp
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_ThetaScalar_translT_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.SymFrame
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {T : Over S} {k : ℤ}
namespace GlobalTheory.SymFrame
theorem _root_.solution [IsCommMonObj A] (hL : L.IsLB) (θ : ThetaGrp A L k T) (α : LB.Gen (negLB A L k T)) (hα : α.IsGen)
    (h : LB.Gen.Corr L _ _ _ _ (symGen A L k θ α) (LB.oneGen L)) {t t₁ t₂ t₃ : LB.Sec (LPow A L k T)}
    (h₁ : IsActOf A L k θ t t₁) (h₂ : IsTwistPull A L (negT A T) (snd T A ≫ ι[A]) (lift_snd _ _) k k α t₁ t₂)
    (h₃ : IsActOf A L k θ t₂ t₃) : IsTwistPull A L (negT A T) (snd T A ≫ ι[A]) (lift_snd _ _) k k α t t₃ := by
  refine ThetaLin.isTwistPull_of_sval A hL hα fun y J hJ => ?_
  have e := (val_symGen A θ α (translT A θ.pt).left hJ).symm.trans ((val_corr hJ h (translT A θ.pt).left).trans (val_one _))
  have t₁ : (translT A θ.pt).left ≫ (translT A θ.pt⁻¹).left = 𝟙 _ := by
    rw [← Over.comp_left, ThetaLin.translT_comp _ _ _ (inv_mul_cancel _), Over.id_left]
  have t₂ : ((translT A θ.pt).left ≫ (negT A T).left) ≫ (translT A θ.pt).left = (negT A T).left := by
    have e : translPt A θ.pt = (fst T A ≫ θ.pt) * snd T A := rfl
    have n : translT A θ.pt ≫ negT A T = lift (fst T A) ((fst T A ≫ θ.pt) * snd T A)⁻¹ := by
      rw [negT, comp_lift, ← Category.assoc, translT, lift_fst, lift_snd, e, Hom.inv_def]
    rw [← Over.comp_left, ← Over.comp_left, n, ThetaLin.lift_translT, mul_inv, mul_inv_cancel_left, Hom.inv_def, negT]
  rw [t₁] at e
  rw [ThetaLin.sval_of_isTwistPull A h₃ _ y hJ, ThetaLin.sval_of_isTwistPull A h₂ _ y hJ,
    ThetaLin.sval_of_isTwistPull A h₁ _ y hJ, Category.id_comp, Category.id_comp, t₂, ← _root_.mul_assoc,
    ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul]
  rw [← _root_.mul_assoc, mul_inv_eq_one] at e
  exact congrArg₂ (· * ·) (congrArg Units.val e) rfl
end GlobalTheory.SymFrame
