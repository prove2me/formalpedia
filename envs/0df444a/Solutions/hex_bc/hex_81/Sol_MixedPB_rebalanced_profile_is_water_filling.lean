-- Prove2me | solution 1 for MixedPB.rebalanced_profile_is_water_filling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:51:26.501915+00:00
-- url     : https://prove2.me/submissions/5b76e82d-0d0f-4d90-9792-baf29c34be68

import Theorems.hex_f3.hex_da.Thm_MixedPB_rebalanced_profile_exists_water_filling

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π b : Fin n → ℝ)
    (hb : IsRebalanced I α π b) :
    ∃ L : ℝ, (∀ i, b i = max 0 (L - π i)) ∧ IsMinimumEndowment π b L := by
  obtain ⟨L, w, hw, ⟨⟨hw0, hwsum⟩, Lw, hLw, hwmax⟩, hwmin⟩ :=
    rebalanced_profile_exists_water_filling I α hα π
  obtain ⟨⟨hb0, hbsum⟩, L', hL', hbmax⟩ := hb
  -- uniqueness of the minimum endowment value
  have hLw_eq : Lw = L := by
    obtain ⟨h1, k, hk⟩ := hLw; obtain ⟨h2, k', hk'⟩ := hwmin
    have := h1 k'; have := h2 k; linarith
  subst hLw_eq
  have hle1 : L' ≤ Lw := hwmax b L' ⟨hb0, hbsum⟩ hL'
  have hle2 : Lw ≤ L' := hbmax w Lw ⟨hw0, hwsum⟩ hwmin
  have hEq : L' = Lw := le_antisymm hle1 hle2
  subst hEq
  have hge : ∀ i, w i ≤ b i := fun i => by
    rw [hw i]; exact max_le (hb0 i) (by have := hL'.1 i; linarith)
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i = b i := by
    have := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hge i)).1
      (by rw [hwsum, hbsum])
    exact this
  refine ⟨L', fun i => ?_, hL'⟩
  rw [← hall i (Finset.mem_univ i), hw i]
