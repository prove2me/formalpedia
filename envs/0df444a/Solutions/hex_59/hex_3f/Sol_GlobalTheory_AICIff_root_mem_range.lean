-- Prove2me | solution 1 for GlobalTheory.AICIff.root_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:20.769914+00:00
-- url     : https://prove2.me/submissions/d4ef00e8-ea99-4770-8ac7-10bcd6726b63

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.AICIff
open Polynomial
namespace GlobalTheory.AICIff
theorem _root_.solution {D K : Type} [CommRing D] [Nontrivial D] [CommRing K] [IsDomain K] [Algebra D K]
    (h : AIC D) : ∀ (n : ℕ) (p : D[X]), p.Monic → p.natDegree = n →
      ∀ x : K, aeval x p = 0 → ∃ y : D, algebraMap D K y = x := by
  intro n
  induction n with
  | zero =>
    intro p hp hn x hx
    rw [eq_one_of_monic_natDegree_zero hp hn] at hx
    simp at hx
  | succ n ih =>
    intro p hp hn x hx
    obtain ⟨a, ha⟩ := h p hp (by omega)
    have hfac : (X - C a) * (p /ₘ (X - C a)) = p := (mul_divByMonic_eq_iff_isRoot).2 ha
    have hq : (p /ₘ (X - C a)).Monic := (monic_X_sub_C a).of_mul_monic_left (hfac.symm ▸ hp)
    have hqn : (p /ₘ (X - C a)).natDegree = n := by
      have := (monic_X_sub_C a).natDegree_mul hq
      rw [hfac, natDegree_X_sub_C] at this
      omega
    rw [← hfac, map_mul] at hx
    rcases mul_eq_zero.1 hx with h0 | h0
    · refine ⟨a, ?_⟩
      simp only [map_sub, aeval_X, aeval_C] at h0
      exact (sub_eq_zero.1 h0).symm
    · exact ih _ hq hqn x h0
end GlobalTheory.AICIff
