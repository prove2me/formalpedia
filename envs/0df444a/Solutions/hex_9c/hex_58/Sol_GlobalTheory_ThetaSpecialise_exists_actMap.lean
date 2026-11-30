-- Prove2me | solution 1 for GlobalTheory.ThetaSpecialise.exists_actMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:59.49612+00:00
-- url     : https://prove2.me/submissions/8bdccc18-7bc3-4067-95e6-dfe2ff30511e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_eb.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFOfIntegral
import Theorems.hex_c5.hex_4a.Thm_GlobalTheory_ThetaSpecialise_lpow_ext
import Theorems.hex_8f.hex_73.Thm_P2M_GlobalTheory_ThetaSpecialise_secVal_add__d550f39d11e6
import Theorems.hex_a3.hex_2d.Thm_P2M_GlobalTheory_ThetaSpecialise_secVal_smul__73f8796224c6
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_ThetaAct_translT_one
import Theorems.hex_1b.hex_71.Thm_GlobalTheory_ThetaBaseChange_actVal_of_isActOf
import Theorems.hex_2e.hex_cc.Thm_GlobalTheory_ThetaScalar_ActVal_isActOf
import Theorems.hex_51.hex_65.Thm_GlobalTheory_ThetaScalar_exists_actVal
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_ThetaScalar_translT_mul
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_ThetaScalar_translT_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpecialise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar
  GlobalTheory.ThetaBaseChange
variable {S₀ : Scheme.{0}} {A : Over S₀} [GrpObj A] {L : LB A.left} {k : ℤ} {T : Over S₀}
  {S : Type} [CommRing S]
namespace GlobalTheory.ThetaSpecialise
theorem _root_.solution (hL : L.IsLB) (θ : ThetaGrp A L k T) (q : T.left ⟶ Spec (CommRingCat.of S))
    (π : (T ⊗ A).left ⟶ Spec (CommRingCat.of S)) (hπ : π = (fst T A).left ≫ q) :
    ∃ a : SecOver π (LPow A L k T) →ₗ[S] SecOver π (LPow A L k T), Function.Injective a ∧
      ∀ s s', IsActOf A L k θ s s' ↔ a s = s' := by
  choose a ha using fun s : SecOver π (LPow A L k T) => exists_actVal hL θ s
  have e : (𝟙 _ ≫ (translT A θ.pt).left) ≫ π = 𝟙 _ ≫ π := by
    rw [hπ, Category.assoc, ← Category.assoc (translT A θ.pt).left, ← Over.comp_left, translT, lift_fst]
  refine ⟨{ toFun := a
            map_add' := fun s t => lpow_ext hL fun y J hJ => ?_
            map_smul' := fun c s => lpow_ext hL fun y J hJ => ?_ }, fun s t h => lpow_ext hL fun y J hJ => ?_,
    fun s s' => ⟨fun H => lpow_ext hL fun y J hJ => (ha s _ _ y J hJ).trans (actVal_of_isActOf H _ _ y J hJ).symm,
      fun H => H ▸ (ha s).isActOf hL⟩⟩
  · refine (ha _ _ _ y J hJ).trans (Eq.trans ?_ (secVal_add' π _ _ _ y hJ).symm)
    rw [secVal_add' π _ _ _ y hJ, mul_add]
    exact (congrArg₂ (· + ·) (ha s _ _ y J hJ) (ha t _ _ y J hJ)).symm
  · refine (ha _ _ _ y J hJ).trans (Eq.trans ?_ (secVal_smul' π _ _ _ y hJ).symm)
    rw [secVal_smul' π _ _ _ y hJ, mul_left_comm, e]
    exact (congrArg _ (ha s _ _ y J hJ)).symm
  · have h : a s = a t := h
    have r : (translT A θ.pt⁻¹).left ≫ (translT A θ.pt).left = 𝟙 _ := by
      rw [← Over.comp_left, translT_mul, mul_inv_cancel, translT_one, Over.id_left]
    have e₁ := ha s _ (translT A θ.pt⁻¹).left y J hJ
    have e₂ := ha t _ (translT A θ.pt⁻¹).left y J hJ
    rw [r] at e₁ e₂
    rw [h] at e₁
    exact (Units.mul_right_inj _).1 (e₁.symm.trans e₂)
end GlobalTheory.ThetaSpecialise
