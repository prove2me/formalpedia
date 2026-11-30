-- Prove2me | solution 1 for GlobalTheory.ThetaEquiv.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:23.341628+00:00
-- url     : https://prove2.me/submissions/1928babe-2db0-4397-b4c6-b60d470bd3a5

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
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ThetaEquiv_exists_root_prime
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open GlobalTheory GlobalTheory.ThetaEquiv
open Polynomial TensorProduct AlgebraicGeometry CategoryTheory Limits
namespace GlobalTheory.ThetaEquiv
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ) : n ≠ 0 →
    ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.Smooth K R] (κ : R) (_ : IsUnit κ)
    (p₀ p : R →ₐ[K] K) (u₀ : K) (_ : u₀ ^ n = p₀ κ),
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra K B) (_ : Algebra.Smooth K B) (φ : R →ₐ[K] B)
      (r : B) (q₀ q : B →ₐ[K] K), r ^ n = φ κ ∧ q₀.comp φ = p₀ ∧ q.comp φ = p ∧ q₀ r = u₀ := by
  induction n using induction_on_primes with
  | zero => exact fun h => (h rfl).elim
  | one =>
    intro _ R _ _ _ _ κ _ p₀ p u₀ hu
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, AlgHom.id K R, κ, p₀, p,
      by simp, rfl, rfl, by simpa using hu.symm⟩
  | prime_mul l a hl ih =>
    intro hn R _ _ _ _ κ hκ p₀ p u₀ hu
    obtain ⟨B, _, _, _, _, φ, r, q₀, q, h₁, h₂, h₃, h₄⟩ :=
      exists_root_prime K hl R κ hκ p₀ p (u₀ ^ a) (by rw [← pow_mul, mul_comm, hu])
    have hr : IsUnit r := by
      rw [← isUnit_pow_iff hl.ne_zero, h₁]
      exact hκ.map _
    obtain ⟨B', _, _, _, _, φ', r', q₀', q', g₁, g₂, g₃, g₄⟩ :=
      ih (right_ne_zero_of_mul hn) B r hr q₀ q u₀ h₄.symm
    refine ⟨B', inferInstance, inferInstance, inferInstance, inferInstance, φ'.comp φ, r', q₀', q', ?_, ?_, ?_, g₄⟩
    · rw [mul_comm, pow_mul, g₁, ← map_pow, h₁, AlgHom.comp_apply]
    · rw [← AlgHom.comp_assoc, g₂, h₂]
    · rw [← AlgHom.comp_assoc, g₃, h₃]
end GlobalTheory.ThetaEquiv
