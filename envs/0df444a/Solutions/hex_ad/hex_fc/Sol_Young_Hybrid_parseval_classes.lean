-- Prove2me | solution 1 for Young.Hybrid.parseval_classes
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:08.657675+00:00
-- url     : https://prove2.me/submissions/e9afc597-5d48-4715-a14f-6900fcda096b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Theorems.hex_5f.hex_d1.Thm_ElliottHalberstam_parseval_zmod
import Theorems.hex_55.hex_36.Thm_ElliottHalberstam_stdAddChar_eq_eC
import Mathlib

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/











/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]

theorem sum_zmod_eq_sum_range {β : Type*} [AddCommMonoid β] (g : ZMod k → β) :
    ∑ j : ZMod k, g j = ∑ s ∈ range k, g (s : ZMod k) := by
  symm
  refine sum_bij (fun s _ ↦ (s : ZMod k)) (fun _ _ ↦ mem_univ _) (fun s hs s' hs' h ↦ ?_)
    (fun j _ ↦ ⟨j.val, mem_range.2 (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩) (fun _ _ ↦ rfl)
  rw [mem_range] at hs hs'
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt hs'] at this





end zmod

/-! ### One modulus `q` -/









end Young.Hybrid



open Finset ElliottHalberstam
open Young
open Young.Hybrid
variable {k : ℕ} [NeZero k]

/-- Parseval on `ZMod k`, in the form used below:
`k ∑_{j mod k} |∑_{c_n ≡ j} x_n|² = ∑_{s < k} |∑_n x_n e(−c_n s / k)|²`. -/
theorem solution (t : Finset ℕ) (x : ℕ → ℂ) (c : ℕ → ℤ) :
    (k : ℝ) * ∑ j : ZMod k, ‖∑ n ∈ t with ((c n : ℤ) : ZMod k) = j, x n‖ ^ 2 =
      ∑ s ∈ range k, ‖∑ n ∈ t, x n * eC ((c n : ℝ) * (-(s : ℝ) / k))‖ ^ 2 := by
  set Φ : ZMod k → ℂ := fun j ↦ ∑ n ∈ t with ((c n : ℤ) : ZMod k) = j, x n with hΦ
  have h := parseval_zmod Φ
  rw [← h, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun s _ ↦ ?_
  congr 2
  have h2 : ∀ j : ZMod k, ZMod.stdAddChar (-(j * (s : ZMod k))) * Φ j =
      ∑ n ∈ t with ((c n : ℤ) : ZMod k) = j,
        x n * ZMod.stdAddChar (-((s : ZMod k) * ((c n : ℤ) : ZMod k))) := by
    intro j
    rw [hΦ, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [(mem_filter.1 hn).2]; ring_nf
  simp_rw [h2]
  rw [sum_fiberwise t (fun n ↦ ((c n : ℤ) : ZMod k))
    (fun n ↦ x n * ZMod.stdAddChar (-((s : ZMod k) * ((c n : ℤ) : ZMod k))))]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [stdAddChar_eq_eC]
