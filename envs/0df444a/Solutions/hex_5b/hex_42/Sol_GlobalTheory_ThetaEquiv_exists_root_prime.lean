-- Prove2me | solution 1 for GlobalTheory.ThetaEquiv.exists_root_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:23:01.964003+00:00
-- url     : https://prove2.me/submissions/225e35cf-99d2-4508-baab-98f2a6d0a313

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
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_etale_adjoinRoot_of_isUnit_derivative
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_25.hex_3a.Thm_GlobalTheory_isIntegrallyClosed_of_smooth
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : n.Prime)
    (R : Type) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.Smooth K R] (κ : R) (hκ : IsUnit κ)
    (p₀ p : R →ₐ[K] K) (u₀ : K) (hu : u₀ ^ n = p₀ κ) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra K B) (_ : Algebra.Smooth K B) (φ : R →ₐ[K] B)
      (r : B) (q₀ q : B →ₐ[K] K), r ^ n = φ κ ∧ q₀.comp φ = p₀ ∧ q.comp φ = p ∧ q₀ r = u₀ := by
  by_cases h : ∃ ρ : R, ρ ^ n = κ
  · obtain ⟨ρ, hρ⟩ := h
    have h₁ : p₀ κ ≠ 0 := (hκ.map p₀).ne_zero
    have h₂ : p₀ ρ ≠ 0 := by
      intro h0
      apply h₁
      rw [← hρ, map_pow, h0, zero_pow hn.ne_zero]
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, AlgHom.id K R,
      algebraMap K R (u₀ / p₀ ρ) * ρ, p₀, p, ?_, rfl, rfl, ?_⟩
    · rw [mul_pow, ← map_pow, div_pow, hu, ← map_pow, hρ, div_self h₁]
      simp
    · simp [h₂]
  · have hic : IsIntegrallyClosed R := GlobalTheory.isIntegrallyClosed_of_smooth K R
    let L := FractionRing R
    let f : R[X] := X ^ n - C κ
    have hf : f.Monic := monic_X_pow_sub_C κ hn.ne_zero
    have hmap : f.map (algebraMap R L) = X ^ n - C (algebraMap R L κ) := by simp [f]
    have hirr : Irreducible (f.map (algebraMap R L)) := by
      rw [hmap]
      refine X_pow_sub_C_irreducible_of_prime hn fun b hb => h ?_
      have hb' : IsIntegral R b := by
        refine ⟨f, hf, ?_⟩
        simp [f, hb]
      obtain ⟨ρ, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hb'
      exact ⟨ρ, IsFractionRing.injective R L (by rw [map_pow, hb])⟩
    have hpr : Prime f := by
      refine ⟨hf.ne_zero, fun hu => hirr.not_isUnit (hu.map (mapRingHom (algebraMap R L))), fun a b hab => ?_⟩
      rw [← map_dvd_map (algebraMap R L) (IsFractionRing.injective R L) hf, Polynomial.map_mul] at hab
      rw [← map_dvd_map (algebraMap R L) (IsFractionRing.injective R L) hf,
        ← map_dvd_map (algebraMap R L) (IsFractionRing.injective R L) hf]
      exact hirr.prime.dvd_or_dvd hab
    have hdom : IsDomain (AdjoinRoot f) := AdjoinRoot.isDomain_of_prime hpr
    have hroot : AdjoinRoot.root f ^ n = algebraMap R (AdjoinRoot f) κ := by
      have := AdjoinRoot.aeval_eq f (f := f)
      rw [AdjoinRoot.mk_self] at this
      simpa [f, sub_eq_zero] using this
    have hru : IsUnit (AdjoinRoot.root f) := by
      rw [← isUnit_pow_iff hn.ne_zero, hroot]
      exact hκ.map _
    have het : Algebra.Etale R (AdjoinRoot f) := by
      refine GlobalTheory.etale_adjoinRoot_of_isUnit_derivative hf ?_
      have : AdjoinRoot.mk f f.derivative =
          algebraMap K (AdjoinRoot f) (n : K) * AdjoinRoot.root f ^ (n - 1) := by
        simp [f, derivative_X_pow]
      rw [this]
      exact ((Ne.isUnit (Nat.cast_ne_zero.2 hn.ne_zero)).map _).mul (hru.pow _)
    have hsm : Algebra.Smooth K (AdjoinRoot f) := Algebra.Smooth.comp K R (AdjoinRoot f)
    have lift : ∀ (s : R →ₐ[K] K) (u : K), u ^ n = s κ → ∃ q : AdjoinRoot f →ₐ[K] K,
        q.comp (IsScalarTower.toAlgHom K R (AdjoinRoot f)) = s ∧ q (AdjoinRoot.root f) = u := by
      intro s u hs
      refine ⟨AdjoinRoot.liftAlgHom f s u (by simp [f, hs]), ?_, ?_⟩
      · ext a
        simp
      · simp
    obtain ⟨u, hu'⟩ := IsAlgClosed.exists_pow_nat_eq (p κ) hn.pos
    obtain ⟨q₀, h₀, h₀'⟩ := lift p₀ u₀ hu
    obtain ⟨q, h₁, -⟩ := lift p u hu'
    exact ⟨AdjoinRoot f, inferInstance, hdom, inferInstance, hsm, IsScalarTower.toAlgHom K R _,
      AdjoinRoot.root f, q₀, q, hroot, h₀, h₁, h₀'⟩
end GlobalTheory.ThetaEquiv
