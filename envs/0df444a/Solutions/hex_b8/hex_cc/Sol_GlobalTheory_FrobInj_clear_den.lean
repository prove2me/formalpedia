-- Prove2me | solution 1 for GlobalTheory.FrobInj.clear_den
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T08:38:01.127167+00:00
-- url     : https://prove2.me/submissions/54cf19af-4d0f-4671-ae81-cae073d1aa57

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjective
import Definitions.hex_c2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineXiPowSaturatedQuotientCompleteStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_04.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlusStatement
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_62.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveBcrisToBdRStatement
import Definitions.hex_59.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIffStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanPairPowSucc
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.FrobInj
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {p w : R} {q : K}
  (hq : algebraMap R K p * q = 1)
include hq
theorem solution (v : K) (hv : v ∈ Algebra.adjoin R {algebraMap R K w * q}) :
    ∃ N : ℕ, ∃ c ∈ Ideal.span {p, w} ^ N, algebraMap R K p ^ N * v = algebraMap R K c := by
  set I := Ideal.span ({p, w} : Set R)
  have hpI : p ∈ I := Ideal.subset_span (by simp)
  have hwI : w ∈ I := Ideal.subset_span (by simp)
  have hpow : ∀ M : ℕ, p ^ M ∈ I ^ M := fun M => Ideal.pow_mem_pow hpI M
  suffices H : ∃ N, ∀ M, N ≤ M → ∃ c ∈ I ^ M, algebraMap R K p ^ M * v = algebraMap R K c by
    obtain ⟨N, hN⟩ := H
    exact ⟨N, hN N le_rfl⟩
  induction hv using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun M hM => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    refine ⟨p ^ k * w, ?_, ?_⟩
    · rw [pow_succ]
      exact Ideal.mul_mem_mul (hpow _) hwI
    · rw [map_mul, map_pow]
      calc algebraMap R K p ^ (k + 1) * (algebraMap R K w * q)
          = algebraMap R K p ^ k * algebraMap R K w * (algebraMap R K p * q) := by ring
        _ = _ := by rw [hq, mul_one]
  | algebraMap r =>
    exact ⟨0, fun M _ => ⟨p ^ M * r, Ideal.mul_mem_right _ _ (hpow M), by simp [map_mul, map_pow]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨max N1 N2, fun M hM => ?_⟩
    obtain ⟨c1, hc1, e1⟩ := h1 M (le_of_max_le_left hM)
    obtain ⟨c2, hc2, e2⟩ := h2 M (le_of_max_le_right hM)
    exact ⟨c1 + c2, Ideal.add_mem _ hc1 hc2, by rw [mul_add, e1, e2, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨N1 + N2, fun M hM => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = N1 + k := ⟨M - N1, by omega⟩
    obtain ⟨c1, hc1, e1⟩ := h1 N1 le_rfl
    obtain ⟨c2, hc2, e2⟩ := h2 k (by omega)
    refine ⟨c1 * c2, ?_, ?_⟩
    · rw [pow_add]; exact Ideal.mul_mem_mul hc1 hc2
    · rw [map_mul, ← e1, ← e2, pow_add]; ring
