-- Prove2me | solution 1 for GlobalTheory.VacuumScalar.scalar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:14.849464+00:00
-- url     : https://prove2.me/submissions/dfb60796-3785-41dd-8aeb-acd2f62c339d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlacesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLatticeStatement
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeAgreeOfTrivialAtPrimeStatement
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.VacuumScalar
namespace GlobalTheory.VacuumScalar
theorem _root_.solution {X : Type} [AddCommGroup X] [Module ℂ X] (S S₁ S₂ : Module.End ℂ X) (e G : X) (n n₁ n₂ : ℕ) (c a : ℂ)
    (hn : n = n₁ * n₂) (hn0 : n ≠ 0) (hG0 : G ≠ 0) (hG : G = ((Real.sqrt n : ℝ) : ℂ)⁻¹ • S e)
    (hS : S G = (n : ℂ) • G) (hS₁ : S₁ G = (n₁ : ℂ) • G) (hS₂ : S₂ G = (n₂ : ℂ) • G)
    (h₁ : Commute S S₁) (h₂ : Commute S S₂)
    (h : c • G = (a * ((Real.sqrt n₁ : ℝ) : ℂ)⁻¹ * ((Real.sqrt n₂ : ℝ) : ℂ)⁻¹) • S₁ (S₂ e)) : c = a := by
  have hr : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (Nat.cast_nonneg n)]; exact_mod_cast hn0
  have hSe : S e = ((Real.sqrt n : ℝ) : ℂ) • G := by rw [hG, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hm : ((Real.sqrt n : ℝ) : ℂ) = ((Real.sqrt n₁ : ℝ) : ℂ) * ((Real.sqrt n₂ : ℝ) : ℂ) := by
    rw [hn, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have h3 := congrArg S h
  rw [map_smul, map_smul, hS, ← Module.End.mul_apply S S₁, h₁.eq, Module.End.mul_apply,
    ← Module.End.mul_apply S S₂, h₂.eq, Module.End.mul_apply, hSe, map_smul, hS₂, map_smul, map_smul, hS₁,
    smul_smul, smul_smul, smul_smul, smul_smul] at h3
  have h4 := smul_left_injective ℂ hG0 h3
  have hr' := hr
  rw [hm] at hr' h4
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hn' : (n : ℂ) = n₁ * n₂ := by exact_mod_cast hn
  apply mul_right_cancel₀ hnc
  rw [h4, hn']
  have a1 := left_ne_zero_of_mul hr'
  have a2 := right_ne_zero_of_mul hr'
  field_simp
end GlobalTheory.VacuumScalar
