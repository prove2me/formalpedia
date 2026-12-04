-- Prove2me | solution 1 for GlobalTheory.Mem.exists_modulus_bb_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:30:03.693105+00:00
-- url     : https://prove2.me/submissions/3f7432c1-60a3-4fc9-b268-66c3740cb758

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_Mem_exc_dvd_prod_range
import Theorems.hex_b8.hex_cf.Thm_GlobalTheory_Mem_not_exc_of_cong_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution : ∀ (r g0 m : ℕ), g0.Prime → m ≠ 0 → ∃ M N : ℕ, M ≠ 0 ∧ m ∣ M ∧
    ∀ g1 : ℕ, g1.Prime → N < g1 → g1 ≡ (1 + M) ^ 2 [MOD M ^ 2] →
      Disjoint (Formalism.CyclotomicNorms.BB r g0) (Formalism.CyclotomicNorms.BB r g1) := by
  intro r g0 m hg0 hm
  set P : ℕ := g0 * ∏ i ∈ Finset.range r, (g0 ^ (i + 1) - 1) with hP
  have hP0 : 0 < P := by
    refine Nat.mul_pos hg0.pos (Finset.prod_pos fun i _ => ?_)
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) hg0.one_lt)
  set M : ℕ := (m * P) ^ (2 * r + 1) with hM
  have hmP : 0 < m * P := Nat.mul_pos (Nat.pos_of_ne_zero hm) hP0
  have hM0 : 0 < M := pow_pos hmP _
  have hmM : m ∣ M := (Dvd.intro P rfl).trans (dvd_pow_self _ (by omega))
  refine ⟨M, M ^ 8 + 1 + 2 * M + P, hM0.ne', hmM, fun g1 _ hgt hmod => ?_⟩
  have hmod' : 1 + 2 * M ≡ g1 [MOD M ^ 2] := by
    refine Nat.ModEq.trans ?_ hmod.symm
    have : (1 + M) ^ 2 = 1 + 2 * M + M ^ 2 := by ring
    rw [this]
    exact (Nat.add_modEq_right).symm
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (show 1 + 2 * M ≤ g1 by omega)).1 hmod'
  have hg1 : g1 = 1 + 2 * M + M ^ 2 * c := by omega
  have hbig : M ^ 8 ≤ g1 := by omega
  rw [Set.disjoint_left]
  intro l hl0 hl1
  have hlP : l.Prime ∧ l ∣ P := by
    rcases hl0 with h | ⟨e, h1, h9, h⟩
    · rw [Set.mem_singleton_iff.1 h]; exact ⟨hg0, Dvd.intro _ rfl⟩
    · exact ⟨h.1, (exc_dvd_prod_range hg0.pos h1 h9 h).trans (Dvd.intro_left _ rfl)⟩
  rcases hl1 with h | ⟨e, h1, h9, h⟩
  · have := Nat.le_of_dvd hP0 hlP.2
    rw [Set.mem_singleton_iff.1 h] at this
    omega
  · have hk : 2 * r + 1 < l ^ (2 * r + 1) := Nat.lt_pow_self hlP.1.one_lt
    exact not_exc_of_cong_sq hlP.1 (pow_dvd_pow_of_dvd (hlP.2.trans (Dvd.intro_left _ rfl)) (2 * r + 1)) hM0 hg1
      hbig h1 (by omega) h
end GlobalTheory.Mem
