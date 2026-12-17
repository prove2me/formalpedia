-- Prove2me | solution 1 for MounirSy.MainTelescopingCriterion
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:37.290146+00:00
-- url     : https://prove2.me/submissions/369e210e-cf55-402c-8cf8-8051c1e40b2b

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/009-sum-certificates/SumCertificates.lean
import Definitions.hex_1e.hex_d1.Def_MounirSy_TelescopingCriterion

/-!
# Finite telescoping with checked endpoints
Mounir Sy. The checker operates on exact rational values at any finite size.
The recurrence proofs establish acceptance symbolically at every allowed size.
-/

namespace SumCertificates
open Finset



theorem accept_iff (N : ℕ) (F G : ℕ → ℚ) :
    accept N F G = true ↔ G N = G 0 ∧ ∀ k < N, F k = G (k+1) - G k := by
  simp [accept, List.all_eq_true]

theorem sound (N : ℕ) (F G : ℕ → ℚ) (h : accept N F G = true) :
    (∑ k ∈ range N, F k) = 0 := by
  obtain ⟨he,hk⟩ := (accept_iff N F G).mp h
  rw [sum_congr (s₂ := range N) (g := fun k => G (k+1) - G k) rfl
        (fun k h => hk k (mem_range.mp h)), sum_range_sub, he, sub_self]

theorem complete (N : ℕ) (F : ℕ → ℚ) :
    (∃ G, accept N F G = true) ↔ (∑ k ∈ range N, F k) = 0 := by
  constructor
  · rintro ⟨G,h⟩
    exact sound N F G h
  · intro h
    refine ⟨fun j => ∑ k ∈ range j, F k, (accept_iff _ _ _).mpr ⟨by simp [h], ?_⟩⟩
    intro k _
    simp [sum_range_succ]

theorem close (N : ℕ) (F G : ℕ → ℚ) (s : ℚ)
    (hs : s = ∑ k ∈ range N, F k) (he : G N = G 0)
    (hd : ∀ k < N, F k = G (k+1) - G k) : s = 0 :=
  hs.trans (sound N F G ((accept_iff N F G).mpr ⟨he,hd⟩))

/-- Factor the normalized row combination and verify a polynomial identity.
Only the overall scale must be nonzero. Neither local factor is divided out. -/
theorem factored (N : ℕ) (F T L R Q : ℕ → ℚ) (s c : ℚ) (hc : c ≠ 0)
    (hs : c * s = ∑ k ∈ range N, F k)
    (he : T N * L N * Q N = T 0 * L 0 * Q 0)
    (step : ∀ k < N, T (k+1) * L (k+1) = T k * R k)
    (cert : ∀ k < N, F k = T k * (R k * Q (k+1) - L k * Q k)) : s = 0 := by
  apply (mul_eq_zero.mp (show c * s = 0 from ?_)).resolve_left hc
  apply close N F (fun k => T k * L k * Q k) _ hs he
  intro k hk
  rw [step k hk, cert k hk]
  ring

end SumCertificates

open Finset SumCertificates

theorem solution (N : ℕ) (F : ℕ → ℚ) :
    (∃ G, accept N F G = true) ↔ (∑ k ∈ range N, F k) = 0 := SumCertificates.complete N F
