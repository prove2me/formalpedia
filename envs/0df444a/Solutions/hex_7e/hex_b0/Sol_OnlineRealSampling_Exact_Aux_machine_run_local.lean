-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.machine_run_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:08.577914+00:00
-- url     : https://prove2.me/submissions/5957e0ae-ecc6-466f-8c1c-0eda6c111138

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F1Local

variable {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ)

lemma pos_le_advance (ω : ℕ → Bool) (c : Config σ) : c.pos ≤ (A.advance O w ω c).pos := by
  rcases hs : A.step c.st with _ | nx | nx | ⟨m, nx⟩ | ⟨x, k, nx⟩ <;>
    simp [Machine.advance, hs, Config.apply]

lemma bitsValue_congr (ω ω' : ℕ → Bool) (p m : ℕ) (h : ∀ j, j < m → ω' (p + j) = ω (p + j)) :
    bitsValue ω' p m = bitsValue ω p m := by
  unfold bitsValue
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_range.1 hj)]

lemma advance_congr (ω ω' : ℕ → Bool) (c : Config σ)
    (h : ∀ j, c.pos ≤ j → j < (A.advance O w ω c).pos → ω' j = ω j) :
    A.advance O w ω' c = A.advance O w ω c := by
  rcases hs : A.step c.st with _ | nx | nx | ⟨m, nx⟩ | ⟨x, k, nx⟩ <;>
    simp only [Machine.advance, hs, Config.apply] at h ⊢
  · rw [h c.pos le_rfl (by omega)]
  · rw [bitsValue_congr ω ω' c.pos m (fun j hj => h (c.pos + j) (by omega) (by omega))]

lemma iter_succ (ω : ℕ → Bool) (s : σ) (n : ℕ) :
    A.iter O w ω s (n + 1) = A.advance O w ω (A.iter O w ω s n) := by
  unfold Machine.iter; rw [Function.iterate_succ_apply']

lemma iter_pos_mono (ω : ℕ → Bool) (s : σ) {k k' : ℕ} (hk : k ≤ k') :
    (A.iter O w ω s k).pos ≤ (A.iter O w ω s k').pos := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => rw [iter_succ]; exact ih.trans (pos_le_advance ..)

lemma iter_congr (ω ω' : ℕ → Bool) (s : σ) (N : ℕ)
    (h : ∀ j, j < (A.iter O w ω s N).pos → ω' j = ω j) :
    ∀ k ≤ N, A.iter O w ω' s k = A.iter O w ω s k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, iter_succ, ih (by omega)]
    apply advance_congr
    intro j _ hj
    apply h
    have := iter_pos_mono A O w ω s hk
    rw [iter_succ] at this
    omega

end F1Local

open F1Local in
theorem solution {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ)
    (ω ω' : ℕ → Bool) (s : σ) (c : Config σ) (h : A.run O w ω s = some c)
    (hω : ∀ j, j < c.pos → ω' j = ω j) :
    A.run O w ω' s = some c := by
  classical
  unfold Machine.run at h ⊢
  by_cases hH : A.Halts O w ω s
  · rw [dif_pos hH] at h
    have hc := Option.some.inj h
    set N := Nat.find hH with hN
    have heq := iter_congr A O w ω ω' s N (by rw [hc]; exact hω)
    have hH' : A.Halts O w ω' s :=
      ⟨N, by unfold Machine.HaltsBy; rw [heq N le_rfl]; exact Nat.find_spec hH⟩
    rw [dif_pos hH']
    have hfind : Nat.find hH' = N := by
      apply le_antisymm
      · exact Nat.find_min' hH' (by unfold Machine.HaltsBy; rw [heq N le_rfl]; exact Nat.find_spec hH)
      · by_contra hlt
        rw [not_le] at hlt
        apply Nat.find_min hH hlt
        have h1 : A.HaltsBy O w ω' s (Nat.find hH') := Nat.find_spec hH'
        generalize Nat.find hH' = m at hlt h1 ⊢
        unfold Machine.HaltsBy at h1 ⊢
        rwa [heq _ hlt.le] at h1
    rw [hfind, heq N le_rfl, hc]
  · rw [dif_neg hH] at h
    exact absurd h (by simp)
