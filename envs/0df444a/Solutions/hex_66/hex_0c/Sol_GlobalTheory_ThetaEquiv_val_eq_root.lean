-- Prove2me | solution 1 for GlobalTheory.ThetaEquiv.val_eq_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:08.799229+00:00
-- url     : https://prove2.me/submissions/726a0341-63b8-4105-a910-b6402a3f1f36

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_da.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalFormStatement
import Definitions.hex_ca.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBaseStatement
import Definitions.hex_73.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsUnitThetaKeyRuleSmoothBaseStatement
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDomainTensorOfIsAlgClosed
import Theorems.hex_18.hex_d7.Thm_GlobalTheory_ThetaEquiv_exists_isVal
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_07.hex_18.Thm_GlobalTheory_T_thetaFrame_value_eq_unit_smooth_connected_base
import Theorems.hex_44.hex_d0.Thm_GlobalTheory_T_thetaFrame_value_independent_normalForm
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThetaEquiv
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
namespace GlobalTheory.ThetaEquiv
theorem _root_.solution (hL : Out.Laws) (hU : ThetaUnifAV) (hI : Key.Chi.InversionStatement) {S : Type} [CommRing S]
    (y : KeyIn S) {n : ℕ} (hn : 1 ≤ n) (κ : Sˣ)
    (hκ : ∀ (s : S →+* ℂ) (x : KeyIn ℂ) (t : ℂ), KeyPB x y s → IsVal x t → t ^ n = s κ)
    (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (ψ : S →+* B) (r : B)
    (hr : r ^ n = ψ κ) (q₀ q : B →ₐ[ℂ] ℂ)
    (h₀ : ∀ x₀ : KeyIn ℂ, KeyPB x₀ y (q₀.toRingHom.comp ψ) → IsVal x₀ (q₀ r))
    (x : KeyIn ℂ) (t : ℂ) (hx : KeyPB x y (q.toRingHom.comp ψ)) (ht : IsVal x t) : t = q r := by
  obtain ⟨yB, hyB⟩ := GlobalTheory.KeyPow.keyIn_baseChange hL.polBaseChange S B y ψ
  have hex : ∀ p : B →ₐ[ℂ] ℂ, ∃ u : ℂ, (∃ z : KeyIn ℂ, KeyPB z yB p.toRingHom ∧ IsVal z u) ∧ (p = q → u = t) := by
    intro p
    by_cases hp : p = q
    · subst hp
      exact ⟨t, ⟨x, GlobalTheory.KeyCancel.keyPB_cancel _ _ _ y yB x ψ _ hyB hx, ht⟩, fun _ => rfl⟩
    · obtain ⟨z, hz⟩ := GlobalTheory.KeyPow.keyIn_baseChange hL.polBaseChange B ℂ yB p.toRingHom
      obtain ⟨u, hu⟩ := exists_isVal hU z
      exact ⟨u, ⟨z, hz, hu⟩, fun h => (hp h).elim⟩
  choose T hT hTq using hex
  have hru : IsUnit r := by
    rw [← isUnit_pow_iff (Nat.one_le_iff_ne_zero.1 hn), hr]
    exact κ.isUnit.map ψ
  obtain ⟨r, rfl⟩ := hru
  rw [← hTq q rfl]
  refine GlobalTheory.T.thetaFrame_value_eq_unit_smooth_connected_base hL hU hI B yB n r T q₀ hn hT (fun p => ?_) ?_ q
  · obtain ⟨z, hz, hu⟩ := hT p
    rw [hκ _ z _ (GlobalTheory.keyPB_trans _ _ _ y yB z ψ _ hyB hz) hu, ← map_pow, hr]
    rfl
  · obtain ⟨z, hz, hu⟩ := hT q₀
    exact GlobalTheory.T.thetaFrame_value_independent_normalForm hU hI z _ _ hu (h₀ z (GlobalTheory.keyPB_trans _ _ _ y yB z ψ _ hyB hz))
end GlobalTheory.ThetaEquiv
