-- Prove2me | solution 1 for MixedPB.seq_phragmen_selection_times_nondecreasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:54:22.443839+00:00
-- url     : https://prove2.me/submissions/fcd489f5-421b-44b1-b0f7-3289d886395c

import Theorems.hex_5f.hex_03.Thm_MixedPB_seq_phragmen_load_update_adds_cost
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ)
    (ht : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p)
    (U : Finset P)
    (hmin : ∀ q ∈ U, ∀ s < t, ∑ i ∈ supporters I q, max 0 (s - ℓ i) < I.cost q)
    (q : P) (hq : q ∈ U) (t' : ℝ)
    (ht' : ∑ i ∈ supporters I q,
        max 0 (t' - (if i ∈ supporters I p then max (ℓ i) t else ℓ i)) = I.cost q) :
    t ≤ t' := by
  have hmono := (seq_phragmen_load_update_adds_cost I ℓ p t ht).2.1
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hmin q hq t' hlt
  have h2 : ∑ i ∈ supporters I q,
        max 0 (t' - (if i ∈ supporters I p then max (ℓ i) t else ℓ i))
      ≤ ∑ i ∈ supporters I q, max 0 (t' - ℓ i) :=
    Finset.sum_le_sum fun i _ => max_le_max le_rfl (by linarith [hmono i])
  linarith
