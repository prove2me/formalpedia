-- Prove2me | solution 1 for AugmentedRank.rounding
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:25:40.22345+00:00
-- url     : https://prove2.me/submissions/a53b7b2b-344c-4a2b-841d-5d5485672871

import Mathlib
import Definitions.hex_91.hex_25.Def_AR_Rounding
import Theorems.hex_3d.hex_6b.Thm_AugmentedRank_exists_even_subfamily

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

lemma half_mono {v w : Fin n → ℕ} (h : v ≤ w) : half v ≤ half w := fun i => by
  have : v i ≤ w i := h i; show (v i + 1) / 2 ≤ (w i + 1) / 2; omega

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma PowMem.mono {t : ℕ} {a b : Fin n → ℕ} (h : PowMem E t a) (hab : a ≤ b) : PowMem E t b := by
  obtain ⟨P, hP, hc, hs⟩ := h
  exact ⟨P, hP, hc, hs.trans hab⟩

end AugmentedRank
end

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma one_le_sum_ind {C e : Finset (Fin n)} (hC : IsCover E C) (he : e ∈ E) :
    1 ≤ ∑ i ∈ C, ind e i := by
  obtain ⟨i, hie, hiC⟩ := hC e he
  exact (show 1 ≤ ind e i by simp [ind, hie]).trans
    (single_le_sum (f := fun i => ind e i) (fun _ _ => Nat.zero_le _) hiC)

end AugmentedRank
end

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}
theorem solution (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a)
    {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E) (T : Finset ι) :
    PowMem E ((T.card + 1) / 2) (half (∑ j ∈ T, ind (f j))) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  set q := T.card with hq
  set v := ∑ j ∈ T, ind (f j) with hv
  by_cases hs0 : (q + 1) / 2 = 0
  · rw [hs0]; exact powMem_zero _
  by_cases hsN : (q + 1) / 2 ≤ bound E
  · -- every minimal prime contains each generator, so `x^{H(v)} ∈ I^(s) = I^s`
    refine hyp _ (by omega) hsN _ fun C hC => ?_
    have hq' : q ≤ ∑ i ∈ C, v i := by
      have : ∑ i ∈ C, v i = ∑ j ∈ T, ∑ i ∈ C, ind (f j) i := by
        rw [hv]; simp only [Finset.sum_apply]; exact sum_comm
      rw [this, hq, card_eq_sum_ones]
      exact sum_le_sum fun j _ => one_le_sum_ind hC (hf j)
    have h2 : ∑ i ∈ C, v i ≤ 2 * ∑ i ∈ C, half v i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by unfold half; omega
    omega
  push Not at hsN
  have hTne : T.Nonempty := by
    rw [← card_pos]; omega
  rcases Nat.even_or_odd q with hev | hodd
  · -- `q` even: drop one generator
    obtain ⟨j₀, hj₀⟩ := hTne
    have hlt : T.erase j₀ ⊂ T := erase_ssubset hj₀
    have := ih _ hlt
    rw [card_erase_of_mem hj₀] at this
    have hq2 : (q - 1 + 1) / 2 = (q + 1) / 2 := by obtain ⟨k, hk⟩ := hev; omega
    rw [← hq, hq2] at this
    refine this.mono (half_mono ?_)
    rw [hv, ← sum_erase_add _ _ hj₀]
    exact le_add_of_nonneg_right (fun _ => Nat.zero_le _)
  · -- `q` odd and `q > r(I)`: split off an even subfamily
    have hr : augRank E < T.card := by
      unfold bound at hsN; obtain ⟨k, hk⟩ := hodd; omega
    obtain ⟨S, hST, hSne, hSev, hu⟩ := exists_even_subfamily f hf T hr
    have hSssub : S ⊂ T := by
      refine ssubset_of_subset_of_ne hST fun h => ?_
      rw [h] at hSev
      exact (Nat.not_even_iff_odd.2 hodd) hSev
    have hcomp : T \ S ⊂ T := sdiff_ssubset hST hSne
    have h₁ := ih S hSssub
    have h₂ := ih (T \ S) hcomp
    rw [card_sdiff_of_subset hST] at h₂
    have hsplit : v = ∑ j ∈ S, ind (f j) + ∑ j ∈ T \ S, ind (f j) := by
      rw [hv, add_comm, sum_sdiff hST]
    have hcard : (S.card + 1) / 2 + (T.card - S.card + 1) / 2 = (q + 1) / 2 := by
      obtain ⟨k, hk⟩ := hSev; obtain ⟨m, hm⟩ := hodd
      have := card_le_card hST; omega
    have hvec : half (∑ j ∈ S, ind (f j)) + half (∑ j ∈ T \ S, ind (f j)) = half v := by
      funext i
      have := hu i
      rw [hsplit]
      simp only [half, Pi.add_apply, Finset.sum_apply]
      obtain ⟨k, hk⟩ := this
      rw [hk]; omega
    rw [← hcard, ← hvec]
    exact h₁.add h₂
