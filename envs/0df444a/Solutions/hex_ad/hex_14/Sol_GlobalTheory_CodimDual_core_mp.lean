-- Prove2me | solution 1 for GlobalTheory.CodimDual.core_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:10:05.795259+00:00
-- url     : https://prove2.me/submissions/35cd64e7-df9c-468c-bbe6-d768a1314fa8

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
import Theorems.hex_6d.hex_6a.Thm_GlobalTheory_CodimDual_different_exponent
import Theorems.hex_a7.hex_c2.Thm_GlobalTheory_CodimDual_trace_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [CharZero (IsLocalRing.ResidueField A)]
variable (F K : Type) [Field F] [Field K] [Algebra A F] [IsFractionRing A F] [Algebra B K] [IsFractionRing B K]
  [Algebra F K] [Algebra A K] [IsScalarTower A F K] [IsScalarTower A B K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K]
namespace GlobalTheory.CodimDual
theorem _root_.solution (π : A) (hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (z : K)
    (hz : ∀ b : B, Algebra.trace F K (z * algebraMap B K b) ∈ (algebraMap A F).range) (Q : Ideal B) [hQ : Q.IsPrime]
    (s : B) (e : ℕ) (he : 1 ≤ e) (hsQ : s ∈ Q) (hs : ∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) (a r : B)
    (ha : a ∉ Q) (hr : r ∉ Q) (h : r * algebraMap A B π = a * s ^ e) :
    ∃ c r : B, r ∉ Q ∧ algebraMap B K r * (algebraMap B K s ^ (e - 1) * z) = algebraMap B K c := by
  obtain ⟨⟨J, hJ⟩, h2⟩ := different_exponent π hπ Q s e he hsQ hs a r ha hr h
  have hJQ : ¬ J ≤ Q := fun hle => h2 (by
    rw [hJ]
    nth_rewrite 1 [← Nat.sub_add_cancel he]
    rw [pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle))
  obtain ⟨j, hj, hjQ⟩ := SetLike.not_le_iff_exists.1 hJQ
  obtain ⟨c, hc⟩ := (trace_mem_iff F K z).1 hz (s ^ (e - 1) * j)
    (hJ ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hsQ _) hj)
  refine ⟨c, j, hjQ, ?_⟩
  rw [hc, map_mul, map_pow]; ring
end GlobalTheory.CodimDual
