-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.loads_sum_residues
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:59:41.637417+00:00
-- url     : https://prove2.me/submissions/ba7e1621-66ea-4d32-8edc-a8f19f21e56f

import Mathlib
set_option autoImplicit false
theorem solution (Ai B Cs : Finset ℤ) (p : ℤ) (hp : 0 < p) :
    ∑ r ∈ Finset.Ico 0 p, ((Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ (x.1 + x.2) % p = r)).card =
      ((Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs)).card ∧
    ((Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs)).card ≤ Ai.card * B.card := by
  constructor
  · have hmaps : ∀ x ∈ (Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs),
        (x.1 + x.2) % p ∈ Finset.Ico 0 p := fun x _ =>
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.filter_filter]
  · calc _ ≤ (Ai ×ˢ B).card := Finset.card_filter_le _ _
      _ = Ai.card * B.card := Finset.card_product _ _
