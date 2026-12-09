-- Prove2me | solution 1 for MindUpload.RecallRebound.exactReboundCountV2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T21:25:49.286902+00:00
-- url     : https://prove2.me/submissions/8eed67cf-8777-4498-8157-32812da242ed

import Definitions.hex_58.hex_78.Def_MindUpload_RecallRebound_History
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Set

open MindUpload.RecallRebound

theorem solution (n A B C D k : ℤ)
    (hn : 0 ≤ n) (ha : 0 ≤ A ∧ A ≤ n) (hb : 0 ≤ B ∧ B ≤ n)
    (hc : 0 ≤ C ∧ C ≤ n) :
    (∃ h : History, Valid h ∧ population h = n ∧ first h = A ∧ middle h = B ∧
      last h = C ∧ switches h = D ∧ h.n101 = k) ↔
    let K := (D + A + C - 2 * B) / 2
    2 * K = D + A + C - 2 * B ∧
    max 0 (K - (n - B)) ≤ k ∧
    max k (Lo B A) ≤ Hi n B A ∧ max k (Lo B C) ≤ Hi n B C ∧
    max k (Lo B A) + max k (Lo B C) ≤ K ∧ K ≤ Hi n B A + Hi n B C := by
  constructor
  · rintro ⟨h, hValid, hpop, hfirst, hmiddle, hlast, hsw, hk⟩
    obtain ⟨v000, v001, v010, v011, v100, v101, v110, v111⟩ := hValid
    have hpop' : h.n000 + h.n001 + h.n010 + h.n011 + h.n100 + h.n101 + h.n110 + h.n111 = n := hpop
    have hfirst' : h.n100 + h.n101 + h.n110 + h.n111 = A := hfirst
    have hmiddle' : h.n010 + h.n011 + h.n110 + h.n111 = B := hmiddle
    have hlast' : h.n001 + h.n011 + h.n101 + h.n111 = C := hlast
    have hsw' : h.n001 + 2 * h.n010 + h.n011 + h.n100 + 2 * h.n101 + h.n110 = D := hsw
    refine ⟨by omega, by omega,
      by show max k (max 0 (A - B)) ≤ min A (n - B); omega,
      by show max k (max 0 (C - B)) ≤ min C (n - B); omega,
      by show max k (max 0 (A - B)) + max k (max 0 (C - B)) ≤ (D + A + C - 2 * B) / 2; omega,
      by show (D + A + C - 2 * B) / 2 ≤ min A (n - B) + min C (n - B); omega⟩
  · intro hR
    obtain ⟨hpar, h2, h3, h4, h5, h6⟩ := hR
    have h3' : max k (max 0 (A - B)) ≤ min A (n - B) := h3
    have h4' : max k (max 0 (C - B)) ≤ min C (n - B) := h4
    have h5' : max k (max 0 (A - B)) + max k (max 0 (C - B)) ≤ (D + A + C - 2 * B) / 2 := h5
    have h6' : (D + A + C - 2 * B) / 2 ≤ min A (n - B) + min C (n - B) := h6
    set K : ℤ := (D + A + C - 2 * B) / 2 with hK
    set X : ℤ := max k (max 0 (A - B)) with hX
    set Y : ℤ := max k (max 0 (C - B)) with hY
    set HiA : ℤ := min A (n - B) with hHiA
    set HiC : ℤ := min C (n - B) with hHiC
    set s : ℤ := X + min (HiA - X) (K - X - Y) with hs
    set t : ℤ := K - s with ht
    refine ⟨{ n000 := n - B - (K - k)
              n001 := t - k
              n010 := (B - (A - s)) - ((C - t) - max 0 ((C - t) - (B - (A - s))))
              n011 := (C - t) - max 0 ((C - t) - (B - (A - s)))
              n100 := s - k
              n101 := k
              n110 := (A - s) - max 0 ((C - t) - (B - (A - s)))
              n111 := max 0 ((C - t) - (B - (A - s))) }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 0 ≤ n - B - (K - k); omega
      · show 0 ≤ t - k; omega
      · show 0 ≤ (B - (A - s)) - ((C - t) - max 0 ((C - t) - (B - (A - s)))); omega
      · show 0 ≤ (C - t) - max 0 ((C - t) - (B - (A - s))); omega
      · show 0 ≤ s - k; omega
      · show 0 ≤ k; omega
      · show 0 ≤ (A - s) - max 0 ((C - t) - (B - (A - s))); omega
      · show 0 ≤ max 0 ((C - t) - (B - (A - s))); omega
    · show (n - B - (K - k)) + (t - k) + ((B - (A - s)) - ((C - t) - max 0 ((C - t) - (B - (A - s))))) +
        ((C - t) - max 0 ((C - t) - (B - (A - s)))) + (s - k) + k +
        ((A - s) - max 0 ((C - t) - (B - (A - s)))) + max 0 ((C - t) - (B - (A - s))) = n
      omega
    · show (s - k) + k + ((A - s) - max 0 ((C - t) - (B - (A - s)))) +
        max 0 ((C - t) - (B - (A - s))) = A
      omega
    · show ((B - (A - s)) - ((C - t) - max 0 ((C - t) - (B - (A - s))))) +
        ((C - t) - max 0 ((C - t) - (B - (A - s)))) +
        ((A - s) - max 0 ((C - t) - (B - (A - s)))) + max 0 ((C - t) - (B - (A - s))) = B
      omega
    · show (t - k) + ((C - t) - max 0 ((C - t) - (B - (A - s)))) + k +
        max 0 ((C - t) - (B - (A - s))) = C
      omega
    · show (t - k) + 2 * ((B - (A - s)) - ((C - t) - max 0 ((C - t) - (B - (A - s))))) +
        ((C - t) - max 0 ((C - t) - (B - (A - s)))) + (s - k) + 2 * k +
        ((A - s) - max 0 ((C - t) - (B - (A - s)))) = D
      omega
    · rfl
