-- Prove2me | solution 1 for CentralStrQ.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T16:27:24.505315+00:00
-- url     : https://prove2.me/submissions/2dcb5562-b380-4392-a5dc-45a005b798c5

import Mathlib
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile

set_option autoImplicit false

open CentralStrQ

/-- The `i - 1` bound: the prefix-special predecessor of `(i, p)` is at most `i - 1`
(the candidates lie in `1..i-1`), or `−∞`. -/
lemma ppr_bound {α : Type} [DecidableEq α] (W : List (List α)) (i p : ℕ) :
    prefixSpecialPred W i p ≤ (↑(i - 1) : WithBot ℕ) := by
  unfold prefixSpecialPred prefixPred
  exact Finset.max_le (fun j hj => WithBot.coe_le_coe.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2)

/-- A `−∞` predecessor makes the profile value `0`. -/
lemma profile_bot_eq0 {α : Type} [DecidableEq α] (A : List ℕ) (W : List (List α)) (i p : ℕ)
    (hbot : prefixSpecialPred W i (p + 1) = ⊥) : profile A W i (p + 1) = 0 := by
  simpa [profile, hbot]

namespace P2MHole01_6514d149
theorem solution {α : Type} [inst : DecidableEq α] (W : List (List α)) (i p : ℕ) :
  prefixSpecialPred W i (p + (1 : ℕ)) ≤ prefixSpecialPred W i p := by
  unfold prefixSpecialPred prefixPred
  have hsub : (Finset.Icc 1 (i - 1)).filter (fun k => ((strAt W i).take (p + 1)) <+: strAt W k) ⊆
      (Finset.Icc 1 (i - 1)).filter (fun k => ((strAt W i).take p) <+: strAt W k) := by
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, List.IsPrefix.trans (List.take_prefix_take_left (show p ≤ p + 1 from by omega)) hk.2⟩
  exact Finset.max_le (fun k hk => Finset.le_max (hsub hk))
end P2MHole01_6514d149

-- riskiest
/-- Requiring the longer prefix `W[i][1..p+1]` can only move the prefix-special
predecessor further back: `prefixSpecialPred W i (p + 1) ≤ prefixSpecialPred W i p`. -/
lemma ppr_mono {α : Type} [DecidableEq α] (W : List (List α)) (i p : ℕ) :
    prefixSpecialPred W i (p + 1) ≤ prefixSpecialPred W i p := by
  (first | exact P2MHole01_6514d149.solution W i p | (apply P2MHole01_6514d149.solution <;> assumption))

namespace P2MHole02_ad8b13bf
theorem solution (A : List ℕ) (h1 h2 i : ℕ) (h12 : h1 ≤ h2) (h2i : h2 < i) :
  rangeMin A h1 i ≤ rangeMin A h2 i := by
  have hn1 : (Finset.Ico h1 i).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hn2 : (Finset.Ico h2 i).Nonempty := Finset.nonempty_Ico.mpr h2i
  unfold rangeMin
  simp [hn1, hn2]
  intro b hbx hibx
  exact ⟨b, ⟨Nat.le_trans h12 hbx, hibx⟩, le_rfl⟩
end P2MHole02_ad8b13bf

/-- `rangeMin` is monotone decreasing in its left endpoint: if `h1 ≤ h2 < i` then
`min A[h1..i) ≤ min A[h2..i)` (the minimum is over the longer range). -/
lemma rm_le (A : List ℕ) (h1 h2 i : ℕ) (h12 : h1 ≤ h2) (h2i : h2 < i) :
    rangeMin A h1 i ≤ rangeMin A h2 i := by
  (first | exact P2MHole02_ad8b13bf.solution A h1 h2 i h12 h2i | (apply P2MHole02_ad8b13bf.solution <;> assumption))

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 8.3, p.145 (PDF p.146): "Let W[1..m] be a sequence of strings, and let A[1..m) be a
sequence of nonnegative integers. For every i ∈ [1..m] and p ∈ [0..|W[i]|), it holds
profile_{A,W}(i)[p + 1] ≤ profile_{A,W}(i)[p]."

**Formalization Note.** `W` is a list of `m` strings over any alphabet with decidable equality,
`A` a list of `m − 1` natural numbers; indices are 1-based (`strAt`, `seqAt`). -/
theorem solution {α : Type} [DecidableEq α] (W : List (List α)) (A : List ℕ)
    (hA : A.length = W.length - 1) (i p : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ W.length)
    (hp : p < (strAt W i).length) : profile A W i (p + 1) ≤ profile A W i p := by
  have hmono : prefixSpecialPred W i (p + 1) ≤ prefixSpecialPred W i p := ppr_mono W i p
  cases hpp1 : (prefixSpecialPred W i (p + 1) : WithBot ℕ) with
  | bot =>
    have h0 : profile A W i (p + 1) = 0 := profile_bot_eq0 A W i p hpp1
    simpa [h0] using Nat.zero_le (profile A W i p)
  | coe h1 =>
    cases hpp : (prefixSpecialPred W i p : WithBot ℕ) with
    | bot =>
      have hm : (h1 : WithBot ℕ) ≤ ⊥ := by simpa [hpp1, hpp] using hmono
      have heq : (h1 : WithBot ℕ) = ⊥ := by simpa using le_antisymm hm (OrderBot.bot_le (h1 : WithBot ℕ))
      exact False.elim ((WithBot.bot_ne_coe (a := h1)) heq.symm)
    | coe h2 =>
      have htmp : (prefixSpecialPred W i p : WithBot ℕ) ≤ (↑(i - 1) : WithBot ℕ) := ppr_bound W i p
      rw [hpp] at htmp
      have h2n : h2 ≤ i - 1 := (WithBot.coe_le_coe (α := ℕ) (a := h2) (b := i - 1)).mp htmp
      have h2i : h2 < i := by omega
      have h12 : h1 ≤ h2 := by simpa [hpp1, hpp, WithBot.coe_le_coe] using hmono
      simpa [profile, hpp1, hpp] using rm_le A h1 h2 i h12 h2i
