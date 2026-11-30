-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FlipEmbed.core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:29.352003+00:00
-- url     : https://prove2.me/submissions/82910225-b313-4e10-9df3-b17387b4ec28

import Mathlib
import Definitions.hex_39.hex_14.Def_NetworkEquilibriumCLS_LinearNash_FlipEmbedding
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FlipEmbed

theorem flipBit_getD (s : List Bool) (j k : ℕ) (hj : j < s.length) :
    (flipBit s j).getD k false = if k = j then !(s.getD k false) else s.getD k false := by
  unfold flipBit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hk : k < s.length
  · rw [List.getElem?_eq_getElem hk]; simp
  · rw [List.getElem?_eq_none (by omega)]; have : k ≠ j := by omega
    simp [this]

namespace MHAux
theorem bv_lt {n : ℕ} (v : Fin n → Bool) : bv v < 2 ^ n := by
  induction n with
  | zero => simp [bv]
  | succ m ih =>
    unfold bv; rw [Fin.sum_univ_castSucc]
    have := ih (fun i => v i.castSucc)
    unfold bv at this
    simp only [Fin.val_castSucc, Fin.val_last] at *
    split_ifs <;> rw [pow_succ] <;> omega

theorem bv_strict {n : ℕ} (v v' : Fin n → Bool) (h : ∀ k, v k = true → v' k = true)
    (i : Fin n) (hi : v i = false) (hi' : v' i = true) : bv v < bv v' := by
  unfold bv
  apply Finset.sum_lt_sum
  · intro k _; by_cases hk : v k <;> simp [hk, h k]
  · exact ⟨i, Finset.mem_univ _, by simp [hi, hi']⟩

theorem lex_lt {n a a' b b' : ℕ} (hb : b < 2 ^ n)
    (h : a < a' ∨ (a = a' ∧ b < b')) : b + 2 ^ n * a < b' + 2 ^ n * a' := by
  rcases h with h | ⟨rfl, h⟩
  · have : 2 ^ n * (a + 1) ≤ 2 ^ n * a' := Nat.mul_le_mul_left _ h
    nlinarith
  · omega

variable {n : ℕ} {P : List Bool → ℕ} {G : List Bool → List Bool}

theorem uF_flip {s : List Bool} {j : ℕ} (hj : j < s.length) (k : Fin n) :
    uF n (flipBit s j) k = if (k : ℕ) = j then !(uF n s k) else uF n s k := by
  unfold uF; rw [flipBit_getD s j k hj]

theorem wF_flip {s : List Bool} {j : ℕ} (hj : j < s.length) (k : Fin n) :
    wF n (flipBit s j) k = if n + (k : ℕ) = j then !(wF n s k) else wF n s k := by
  unfold wF; rw [flipBit_getD s j _ hj]

theorem fB_flip {s : List Bool} {j : ℕ} (hj : j < s.length) :
    fB n (flipBit s j) = if 2 * n = j then !(fB n s) else fB n s := by
  unfold fB; rw [flipBit_getD s j _ hj]

theorem TF_congr {s s' : List Bool} (hu : uF n s' = uF n s) : TF n P G s' = TF n P G s := by
  unfold TF uL; rw [hu]

theorem band_congr {s s' : List Bool} (hu : uF n s' = uF n s) (hw : wF n s' = wF n s) :
    band n P G s' = band n P G s := by
  unfold band; rw [hu, hw, TF_congr hu]

theorem band_iff (s : List Bool) :
    band n P G s = true ↔ ∀ i : Fin n, wF n s i = uF n s i ∨ wF n s i = TF n P G s i := by
  unfold band; simp

theorem bool_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by cases a <;> cases b <;> simp_all

end MHAux
open MHAux

theorem solution {n : ℕ} {P : List Bool → ℕ} {G : List Bool → List Bool} (hP : ∀ x, P x < 2 ^ n) (hG : ∀ x, (G x).length = n) (s : List Bool)
    (hs : s.length = 2 * n + 1) (hopt : ∀ j < 2 * n + 1, V n P G (flipBit s j) ≤ V n P G s) :
    P (uL n s) ≤ P (G (uL n s)) := by
  by_contra hc
  push Not at hc
  have hT : T P G (uL n s) = G (uL n s) := by unfold T; rw [if_pos hc]
  have key : ∃ j < 2 * n + 1, V n P G s < V n P G (flipBit s j) := by
    cases hf : fB n s
    · -- f = false
      by_cases hb : band n P G s = true
      · by_cases hall : ∀ i, wF n s i = TF n P G s i
        · refine ⟨2 * n, by omega, ?_⟩
          have hj : 2 * n < s.length := by omega
          have hu' : uF n (flipBit s (2 * n)) = uF n s := by
            funext k; rw [uF_flip hj]; rw [if_neg (by omega)]
          have hw' : wF n (flipBit s (2 * n)) = wF n s := by
            funext k; rw [wF_flip hj]; rw [if_neg (by omega)]
          have hf' : fB n (flipBit s (2 * n)) = true := by rw [fB_flip hj, if_pos rfl, hf]; rfl
          have hc' : cL n (flipBit s (2 * n)) = G (uL n s) := by
            unfold cL; rw [hf', if_pos rfl]; unfold wL; rw [hw']
            apply List.ext_getElem
            · simp [hG]
            · intro m h1 h2
              simp only [List.getElem_ofFn]
              have := hall ⟨m, by simpa using h1⟩
              rw [this]; unfold TF; rw [hT]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
          have hcs : cL n s = uL n s := by unfold cL; rw [hf]; rfl
          unfold V; apply lex_lt (bv_lt _); left
          unfold hi; rw [hc', hcs, hf', hf]
          have h1 := hP (G (uL n s)); have h2 := hP (uL n s)
          simp only [Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and]
          split_ifs <;> omega
        · push Not at hall
          obtain ⟨i, hne⟩ := hall
          refine ⟨n + i, by omega, ?_⟩
          have hj : n + (i : ℕ) < s.length := by omega
          have hu' : uF n (flipBit s (n + i)) = uF n s := by
            funext k; rw [uF_flip hj]; rw [if_neg (by omega)]
          have hf' : fB n (flipBit s (n + i)) = false := by rw [fB_flip hj, if_neg (by omega), hf]
          have hTF := TF_congr (P := P) (G := G) hu'
          have hw'i : wF n (flipBit s (n + i)) i = TF n P G s i := by
            rw [wF_flip hj, if_pos rfl]; exact bool_ne hne
          have hw'k : ∀ k, k ≠ i → wF n (flipBit s (n + i)) k = wF n s k := by
            intro k hk; rw [wF_flip hj, if_neg]; intro h; exact hk (Fin.ext (by omega))
          have hb' : band n P G (flipBit s (n + i)) = true := by
            rw [band_iff] at hb ⊢; intro k; rw [hu', hTF]
            by_cases hk : k = i
            · subst hk; right; exact hw'i
            · rw [hw'k k hk]; exact hb k
          have hc' : cL n (flipBit s (n + i)) = cL n s := by
            unfold cL uL; rw [hf', hf, hu']; rfl
          unfold V; apply lex_lt (bv_lt _); right
          refine ⟨?_, ?_⟩
          · unfold hi; rw [hc', hf', hf, hb', hb]
          · apply bv_strict _ _ _ i
            · unfold vec; rw [hf, hb]; simp
              exact hne
            · unfold vec; rw [hf', hb', hTF, hw'i]; simp
            · intro k hk; unfold vec at hk ⊢; rw [hf', hb', hTF]; rw [hf, hb] at hk
              by_cases hki : k = i
              · subst hki; rw [hw'i]; simp
              · rw [hw'k k hki]; exact hk
      · have hb0 : band n P G s = false := by simpa using hb
        have hex : ∃ i, wF n s i ≠ uF n s i ∧ wF n s i ≠ TF n P G s i := by
          by_contra hne; push Not at hne
          apply hb; rw [band_iff]; intro k
          by_cases h : wF n s k = uF n s k
          · left; exact h
          · right; exact hne k h
        obtain ⟨i, hi1, hi2⟩ := hex
        refine ⟨n + i, by omega, ?_⟩
        have hj : n + (i : ℕ) < s.length := by omega
        have hu' : uF n (flipBit s (n + i)) = uF n s := by
          funext k; rw [uF_flip hj]; rw [if_neg (by omega)]
        have hf' : fB n (flipBit s (n + i)) = false := by rw [fB_flip hj, if_neg (by omega), hf]
        have hTF := TF_congr (P := P) (G := G) hu'
        have hw'i : wF n (flipBit s (n + i)) i = uF n s i := by
          rw [wF_flip hj, if_pos rfl]; exact bool_ne hi1
        have hw'k : ∀ k, k ≠ i → wF n (flipBit s (n + i)) k = wF n s k := by
          intro k hk; rw [wF_flip hj, if_neg]; intro h; exact hk (Fin.ext (by omega))
        have hc' : cL n (flipBit s (n + i)) = cL n s := by
          unfold cL uL; rw [hf', hf, hu']; rfl
        unfold V; apply lex_lt (bv_lt _)
        cases hb' : band n P G (flipBit s (n + i))
        · right; refine ⟨?_, ?_⟩
          · unfold hi; rw [hc', hf', hf, hb', hb0]
          · apply bv_strict _ _ _ i
            · unfold vec; rw [hf, hb0]; simp [hi1, hi2]
            · unfold vec; rw [hf', hb', hTF, hw'i, hu']; simp
            · intro k hk; unfold vec at hk ⊢; rw [hf', hb', hTF, hu']; rw [hf, hb0] at hk
              by_cases hki : k = i
              · subst hki; rw [hw'i]; simp
              · rw [hw'k k hki]; exact hk
        · left; unfold hi; rw [hc', hf', hf, hb', hb0]; simp
    · -- f = true
      by_cases hall : ∀ i, uF n s i = wF n s i
      · refine ⟨2 * n, by omega, ?_⟩
        have hj : 2 * n < s.length := by omega
        have hu' : uF n (flipBit s (2 * n)) = uF n s := by
          funext k; rw [uF_flip hj]; rw [if_neg (by omega)]
        have hf' : fB n (flipBit s (2 * n)) = false := by rw [fB_flip hj, if_pos rfl, hf]; rfl
        have hc' : cL n (flipBit s (2 * n)) = cL n s := by
          unfold cL; rw [hf', hf]; simp only [Bool.false_eq_true, if_false, if_true]
          unfold uL wL; rw [hu']; congr 1; funext k; exact hall k
        unfold V; apply lex_lt (bv_lt _); left
        unfold hi; rw [hc', hf', hf]; simp
      · push Not at hall
        obtain ⟨i, hne⟩ := hall
        refine ⟨i, by omega, ?_⟩
        have hj : (i : ℕ) < s.length := by omega
        have hw' : wF n (flipBit s i) = wF n s := by
          funext k; rw [wF_flip hj]; rw [if_neg (by omega)]
        have hf' : fB n (flipBit s i) = true := by rw [fB_flip hj, if_neg (by omega), hf]
        have hu'i : uF n (flipBit s i) i = wF n s i := by
          rw [uF_flip hj, if_pos rfl]; exact bool_ne hne
        have hu'k : ∀ k, k ≠ i → uF n (flipBit s i) k = uF n s k := by
          intro k hk; rw [uF_flip hj, if_neg]; intro h; exact hk (Fin.ext (by omega))
        have hc' : cL n (flipBit s i) = cL n s := by
          unfold cL wL; rw [hf', hf, hw']; rfl
        unfold V; apply lex_lt (bv_lt _); right
        refine ⟨?_, ?_⟩
        · unfold hi; rw [hc', hf', hf]; simp
        · apply bv_strict _ _ _ i
          · unfold vec; rw [hf]; simp [hne]
          · unfold vec; rw [hf', hu'i, hw']; simp
          · intro k hk; unfold vec at hk ⊢; rw [hf', hw']; rw [hf] at hk
            by_cases hki : k = i
            · subst hki; rw [hu'i]; simp
            · rw [hu'k k hki]; exact hk
  obtain ⟨j, hj, hlt⟩ := key
  exact absurd (hopt j hj) (not_le.mpr hlt)

