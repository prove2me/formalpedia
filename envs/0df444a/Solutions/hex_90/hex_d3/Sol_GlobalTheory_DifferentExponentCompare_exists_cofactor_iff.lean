-- Prove2me | solution 1 for GlobalTheory.DifferentExponentCompare.exists_cofactor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:05:51.608106+00:00
-- url     : https://prove2.me/submissions/db8b375a-4785-47e5-9cd7-3a4ea0a3fddd

import Mathlib
import Definitions.hex_e8.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_DiffAtOddSt
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid IntermediateField
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
open GlobalTheory GlobalTheory.DifferentExponentCompare
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.DifferentExponentCompare
theorem _root_.solution {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) :
    (∃ m : ℕ, ¬ ℓ ∣ m ∧ (discr E).natAbs = ℓ ^ a * m) ↔ padicValInt ℓ (discr E) = a := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have h0 : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero E)
  unfold padicValInt
  constructor
  · rintro ⟨m, hm, h⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
    rw [h, padicValNat.mul (pow_ne_zero _ hℓ.ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  · rintro rfl
    obtain ⟨m, hm⟩ : ℓ ^ padicValNat ℓ (discr E).natAbs ∣ (discr E).natAbs := pow_padicValNat_dvd
    refine ⟨m, fun ⟨k, hk⟩ => ?_, hm⟩
    refine pow_succ_padicValNat_not_dvd (p := ℓ) h0 ⟨k, ?_⟩
    rw [pow_succ, mul_assoc, ← hk, ← hm]
end GlobalTheory.DifferentExponentCompare
