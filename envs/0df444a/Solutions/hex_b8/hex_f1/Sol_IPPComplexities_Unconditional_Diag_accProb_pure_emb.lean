-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.accProb_pure_emb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:54:22.887779+00:00
-- url     : https://prove2.me/submissions/ee0c6c64-7d1a-49e0-a719-066d036d955f

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw
namespace IPPComplexities.Unconditional.Diag
namespace Embed
def posOf (pos : ℕ) : List Bool → ℕ
  | [] => pos
  | b :: p => posOf (2 * pos + if b then 1 else 0) p
lemma heapIdx_append (t : List Bool) (b : Bool) :
    heapIdx (t ++ [b]) = 2 * heapIdx t + if b then 1 else 0 := by
  simp [heapIdx, List.foldl_append]
lemma map_verdict_addQuery (o : PMF Outcome) :
    (o.map addQuery).map Outcome.verdict = o.map Outcome.verdict := by
  rw [PMF.map_comp]; rfl
lemma map_verdict_addBit (o : PMF Outcome) :
    (o.map addBit).map Outcome.verdict = o.map Outcome.verdict := by
  rw [PMF.map_comp]; rfl
lemma bit_idx_ofFn : ∀ {n : ℕ} (y : Fin n → Bool) (i : Fin n),
    bit (idx (List.ofFn y)) i = if y i then 1 else 0
  | 0, _, i => i.elim0
  | n + 1, y, i => by
    rw [List.ofFn_succ, idx]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [bit, Fin.val_zero, pow_zero, Nat.div_one]
      cases y 0 <;> simp
    · have ih := bit_idx_ofFn (fun j : Fin n => y j.succ) j
      simp only [bit, Fin.val_succ] at ih ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : ((if y 0 then 1 else 0) + 2 * idx (List.ofFn fun j : Fin n => y j.succ)) / 2 =
          idx (List.ofFn fun j : Fin n => y j.succ) := by
        split_ifs <;> omega
      rw [this, ih]
lemma bit01 (a i : ℕ) : bit a i = 0 ∨ bit a i = 1 := by unfold bit; omega
theorem general {n : ℕ} (y : Input n) (P : ℕ) (lab : ℕ → ℕ) :
    ∀ (s : Plan n) (t : List Bool) (pos f : ℕ), pdepth s < f →
      (∀ p : List Bool, p.length ≤ pdepth s → lab (posOf pos p) = plabelAt s p) →
      (play y (pureProver P) s t).map Outcome.verdict =
        PMF.pure (runWith lab (idx (inputList y)) P f pos (heapIdx t)) := by
  intro s
  induction s with
  | halt b =>
    intro t pos f hf hl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hl [] (by simp)
    simp only [posOf, plabelAt, prootLabel] at h0
    simp only [play, PMF.pure_map]
    rw [runWith]
    cases b <;> simp [h0]
  | query i l r ihl ihr =>
    intro t pos f hf hl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hl [] (by simp)
    simp only [posOf, plabelAt, prootLabel] at h0
    simp only [pdepth] at hf hl
    have m8 : (2 + 8 * (i : ℕ)) % 8 = 2 := by omega
    have d8 : (2 + 8 * (i : ℕ)) / 8 = i := by omega
    have hbit : bit (idx (inputList y)) i = if y i then 1 else 0 := bit_idx_ofFn y i
    rw [runWith]
    simp only [h0, m8, d8, hbit]
    simp only [play]
    cases hyi : y i
    · simp only [Bool.false_eq_true, if_false, map_verdict_addQuery]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_false, if_true, add_zero]
      refine ihl t (2 * pos) f (by omega) (fun p hp => ?_)
      have := hl (false :: p) (by simp; omega)
      simpa [posOf, plabelAt] using this
    · simp only [if_true, map_verdict_addQuery]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_false, if_true]
      refine ihr t (2 * pos + 1) f (by omega) (fun p hp => ?_)
      have := hl (true :: p) (by simp; omega)
      simpa [posOf, plabelAt] using this
  | send b s ih =>
    intro t pos f hf hl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hl [] (by simp)
    simp only [posOf, plabelAt, prootLabel] at h0
    simp only [pdepth] at hf hl
    rw [runWith]
    simp only [play, map_verdict_addBit]
    cases b
    · simp only [h0, Bool.false_eq_true, if_false]
      simp only [show (3 : ℕ) % 8 = 3 by rfl, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, if_false, if_true]
      rw [ih (t ++ [false]) (2 * pos) f (by omega) (fun p hp => ?_), heapIdx_append]
      · simp
      · have := hl (false :: p) (by simp; omega)
        simpa [posOf, plabelAt] using this
    · simp only [h0, if_true]
      simp only [show (4 : ℕ) % 8 = 4 by rfl, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, if_false, if_true]
      rw [ih (t ++ [true]) (2 * pos + 1) f (by omega) (fun p hp => ?_), heapIdx_append]
      · simp
      · have := hl (true :: p) (by simp; omega)
        simpa [posOf, plabelAt] using this
  | receive l r ihl ihr =>
    intro t pos f hf hl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hl [] (by simp)
    simp only [posOf, plabelAt, prootLabel] at h0
    simp only [pdepth] at hf hl
    rw [runWith]
    simp only [h0, show (5 : ℕ) % 8 = 5 by rfl, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
      show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega,
      if_false, if_true]
    simp only [play, pureProver, PMF.pure_bind]
    rcases bit01 P (heapIdx t) with hb | hb
    · simp only [hb, show ¬ ((0 : ℕ) = 1) by omega, decide_false, Bool.false_eq_true, if_false,
        map_verdict_addBit, add_zero]
      rw [ihl (t ++ [false]) (2 * pos) f (by omega) (fun p hp => ?_), heapIdx_append]
      · simp
      · have := hl (false :: p) (by simp; omega)
        simpa [posOf, plabelAt] using this
    · simp only [hb, decide_true, if_true, map_verdict_addBit]
      rw [ihr (t ++ [true]) (2 * pos + 1) f (by omega) (fun p hp => ?_), heapIdx_append]
      · simp
      · have := hl (true :: p) (by simp; omega)
        simpa [posOf, plabelAt] using this
lemma posOf_lt : ∀ (p : List Bool) (pos k : ℕ), pos < 2 ^ k → posOf pos p < 2 ^ (k + p.length)
  | [], pos, k, h => by simpa [posOf] using h
  | b :: p, pos, k, h => by
    simp only [posOf, List.length_cons]
    have := posOf_lt p (2 * pos + if b then 1 else 0) (k + 1) (by
      rw [pow_succ]; split_ifs <;> omega)
    rw [show k + (p.length + 1) = k + 1 + p.length by omega]; exact this
lemma heapPath_two (q : ℕ) (b : Bool) (hq : 1 ≤ q) :
    heapPath (2 * q + if b then 1 else 0) = heapPath q ++ [b] := by
  rw [heapPath]
  rw [dif_neg (by split_ifs <;> omega)]
  have h1 : (2 * q + if b then 1 else 0) / 2 = q := by split_ifs <;> omega
  rw [h1]
  cases b <;> simp
lemma heapPath_posOf : ∀ (p : List Bool) (pos : ℕ), 1 ≤ pos → heapPath (posOf pos p) = heapPath pos ++ p
  | [], pos, _ => by simp [posOf]
  | b :: p, pos, h => by
    simp only [posOf]
    rw [heapPath_posOf p _ (by split_ifs <;> omega), heapPath_two pos b h]
    simp
lemma heapPath_one : heapPath 1 = [] := by rw [heapPath]; simp
lemma label_le {n : ℕ} : ∀ (s : Plan n) (p : List Bool), plabelAt s p ≤ 8 * n + 5 := by
  intro s p
  induction p generalizing s with
  | nil =>
    cases s with
    | halt b => simp only [plabelAt, prootLabel]; split_ifs <;> omega
    | query i l r => simp only [plabelAt, prootLabel]; have := i.isLt; omega
    | send b s => simp only [plabelAt, prootLabel]; split_ifs <;> omega
    | receive l r => simp only [plabelAt, prootLabel]; omega
  | cons b p ih =>
    cases s with
    | halt _ => simp [plabelAt]
    | query i l r => simp only [plabelAt]; exact ih _
    | send b' s => simp only [plabelAt]; split_ifs; exact ih _; omega
    | receive l r => simp only [plabelAt]; exact ih _
lemma label_lt {n : ℕ} (s : Plan n) (p : List Bool) : plabelAt s p < 2 ^ width n := by
  have h1 := label_le s p
  have h2 : n < 2 ^ n := Nat.lt_two_pow_self
  unfold width
  rw [pow_add]
  norm_num
  omega
end Embed
open Embed in
theorem _root_.solution {n : ℕ} (y : Input n) (P : ℕ) (s : Plan n) (hs : pdepth s ≤ dep n) :
    accProb (play y (pureProver P) s []) =
      if runCT n (emb s) (idx (inputList y)) P then 1 else 0 := by
  have hg := general y P (fun pos => if h : pos < slots n then (emb s ⟨pos, h⟩ : ℕ) else 0)
    s [] 1 (dep n + 1) (by omega) (by
      intro p hp
      have hlt : posOf 1 p < slots n := by
        have := posOf_lt p 1 1 (by norm_num)
        unfold slots
        calc posOf 1 p < 2 ^ (1 + p.length) := this
          _ ≤ 2 ^ (dep n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [dif_pos hlt]
      show plabelAt s (heapPath (posOf 1 p)) % 2 ^ width n = _
      rw [heapPath_posOf p 1 le_rfl, heapPath_one, List.nil_append]
      exact Nat.mod_eq_of_lt (label_lt s p))
  unfold accProb runCT
  rw [hg]
  have : heapIdx [] = 1 := rfl
  rw [this, PMF.pure_apply]
  generalize runWith _ _ _ _ _ _ = v
  cases v <;> simp
end IPPComplexities.Unconditional.Diag
