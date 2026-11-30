-- Prove2me | solution 1 for GlobalTheory.OrderNorm.sum_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:13:49.743446+00:00
-- url     : https://prove2.me/submissions/8f38eb03-40c7-4f0d-b997-668b68d74356

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Theorems.hex_25.hex_4f.Thm_GlobalTheory_NormVal_finite_residueField
import Theorems.hex_d5.hex_0c.Thm_GlobalTheory_NormVal_inertiaDeg_eq_finrank_residueField
import Theorems.hex_7a.hex_54.Thm_GlobalTheory_NormVal_isLocalHom_algebraMap
import Theorems.hex_5a.hex_84.Thm_GlobalTheory_addVal_norm_eq_sum_length
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_addVal_norm_ne_top_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm
namespace GlobalTheory.OrderNorm
theorem _root_.solution (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    [Fintype (MaximalSpectrum B)] {x : B} (hx : x ∈ nonZeroDivisors B) :
    ∑ n : MaximalSpectrum B, ((Module.length (Localization.AtPrime n.asIdeal)
        (Localization.AtPrime n.asIdeal ⧸
          Ideal.span {algebraMap B (Localization.AtPrime n.asIdeal) x})).toNat : ℝ) *
        Real.log (Nat.card (ResidueField (Localization.AtPrime n.asIdeal))) =
      ((addVal A (Algebra.norm A x)).toNat : ℝ) * Real.log (Nat.card (ResidueField A)) := by
  classical
  have hfin := (GlobalTheory.addVal_norm_ne_top_iff A x).mpr hx
  have hsum := GlobalTheory.addVal_norm_eq_sum_length A (fun n : MaximalSpectrum B => Localization.AtPrime n.asIdeal) hx
  have hloc : ∀ n : MaximalSpectrum B, IsLocalHom (algebraMap A (Localization.AtPrime n.asIdeal)) :=
    fun n => GlobalTheory.NormVal.isLocalHom_algebraMap A n.asIdeal _
  have hdeg : ∀ n : MaximalSpectrum B, n.asIdeal.inertiaDeg A =
      Module.finrank (ResidueField A) (ResidueField (Localization.AtPrime n.asIdeal)) :=
    fun n => GlobalTheory.NormVal.inertiaDeg_eq_finrank_residueField A n.asIdeal _
  have hcard : ∀ n : MaximalSpectrum B,
      Real.log (Nat.card (ResidueField (Localization.AtPrime n.asIdeal))) =
        (n.asIdeal.inertiaDeg A : ℝ) * Real.log (Nat.card (ResidueField A)) := by
    intro n
    have := GlobalTheory.NormVal.finite_residueField A n.asIdeal (Localization.AtPrime n.asIdeal)
    rw [hdeg n]
    rcases finite_or_infinite (ResidueField A) with hA | hA
    · rw [Module.natCard_eq_pow_finrank (K := ResidueField A), Nat.cast_pow, Real.log_pow]
    · have : Infinite (ResidueField (Localization.AtPrime n.asIdeal)) :=
        Infinite.of_injective _ (algebraMap (ResidueField A) _).injective
      simp [Nat.card_eq_zero_of_infinite]
  rw [hsum] at hfin ⊢
  rw [ENat.toNat_sum (ENat.sum_ne_top.mp hfin)]
  simp only [ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, hcard]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring
end GlobalTheory.OrderNorm
