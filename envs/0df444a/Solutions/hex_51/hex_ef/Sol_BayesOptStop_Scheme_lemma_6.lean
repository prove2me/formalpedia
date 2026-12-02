-- Prove2me | solution 1 for BayesOptStop.Scheme.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:27:46.45886+00:00
-- url     : https://prove2.me/submissions/d00ad53f-2adf-4a56-a5b9-3a46ffbdc4ab

import Mathlib
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement

section
namespace BayesOptStop.Scheme.Dev.L6

lemma logb_iter_nonempty (x : ℝ) : ∃ k : ℕ, (Real.logb 2)^[k] x ≤ 1 := by
  suffices h : ∀ N : ℕ, ∀ x : ℝ, x ≤ N → ∃ k : ℕ, (Real.logb 2)^[k] x ≤ 1 from h ⌈x⌉₊ x (Nat.le_ceil x)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hx
    by_cases h1 : x ≤ 1
    · exact ⟨0, by simpa using h1⟩
    · rw [not_le] at h1
      have hN2 : 2 ≤ N := by
        have : (1 : ℝ) < N := lt_of_lt_of_le h1 hx
        exact_mod_cast this
      have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hlog : Real.logb 2 x ≤ ((N - 1 : ℕ) : ℝ) := by
        have hxN : Real.logb 2 x ≤ Real.logb 2 N :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hx
        have h2 : (N : ℝ) ≤ 2 ^ (N - 1) := by
          have := Nat.lt_two_pow_self (n := N - 1)
          have : N ≤ 2 ^ (N - 1) := by omega
          exact_mod_cast this
        have : Real.logb 2 N ≤ ((N - 1 : ℕ) : ℝ) := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
          rw [Real.rpow_natCast]; exact h2
        linarith
      obtain ⟨k, hk⟩ := ih (N - 1) (by omega) (Real.logb 2 x) hlog
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

lemma log_le_div_e (y : ℝ) (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y / Real.exp 1 by positivity)
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma stp (y B : ℝ) (hy : 0 < y) (h : y ≤ B) : Real.log y ≤ B / 2.7 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  calc Real.log y ≤ y / Real.exp 1 := log_le_div_e y hy
    _ ≤ B / 2.7 := by
      have hB : 0 ≤ B := le_trans hy.le h
      calc y / Real.exp 1 ≤ B / Real.exp 1 := by gcongr
        _ ≤ B / 2.7 := by gcongr

lemma three_steps (a : ℝ) (h : a ≤ 8) (h1 : 1 ≤ a) :
    1 + Real.log (1 + Real.log (1 + Real.log a)) ≤ 2 := by
  have l1 := stp a 8 (by linarith) h
  have n1 : 0 ≤ Real.log a := Real.log_nonneg h1
  have l2 := stp (1 + Real.log a) (1 + 8 / 2.7) (by linarith) (by linarith)
  have n2 : 0 ≤ Real.log (1 + Real.log a) := Real.log_nonneg (by linarith)
  have l3 := stp (1 + Real.log (1 + Real.log a)) (1 + (1 + 8 / 2.7) / 2.7) (by linarith)
    (by linarith)
  norm_num at l1 l2 l3 ⊢
  linarith

lemma alpha_pos_le (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (q : ℕ) : 0 < alphaSeq a q ∧ alphaSeq a q ≤ 1 := by
  induction q with
  | zero => exact ⟨h0, h1⟩
  | succ q ih =>
    obtain ⟨p0, p1⟩ := ih
    show 0 < 1 / (1 + Real.log (1 / alphaSeq a q)) ∧ 1 / (1 + Real.log (1 / alphaSeq a q)) ≤ 1
    have : 0 ≤ Real.log (1 / alphaSeq a q) := Real.log_nonneg (by rw [le_div_iff₀ p0]; linarith)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

section seq
variable (α₀ : ℝ)

noncomputable def a (k : ℕ) : ℝ := 1 / alphaSeq α₀ k

lemma a_succ (h0 : 0 < α₀) (h1 : α₀ ≤ 1) (k : ℕ) : a α₀ (k + 1) = 1 + Real.log (a α₀ k) := by
  have := alpha_pos_le α₀ h0 h1 k
  unfold a
  show 1 / (1 / (1 + Real.log (1 / alphaSeq α₀ k))) = _
  rw [one_div_one_div]

lemma a_ge (h0 : 0 < α₀) (h1 : α₀ ≤ 1) (k : ℕ) : 1 ≤ a α₀ k := by
  unfold a
  have := alpha_pos_le α₀ h0 h1 k
  rw [le_div_iff₀ this.1]; linarith [this.2]

lemma phase1 (h0 : 0 < α₀) (h1 : α₀ ≤ 1)
    (hne : ∃ k : ℕ, (Real.logb 2)^[k] (a α₀ 0) ≤ 1) (k : ℕ)
    (hk : k ≤ sInf {k : ℕ | (Real.logb 2)^[k] (a α₀ 0) ≤ 1}) :
    a α₀ k ≤ 2 * (Real.logb 2)^[k] (a α₀ 0) + 6 := by
  induction k with
  | zero => have := a_ge α₀ h0 h1 0; simp; linarith
  | succ k ih =>
    have hkL : k < sInf {k : ℕ | (Real.logb 2)^[k] (a α₀ 0) ≤ 1} := by omega
    have hnot := Nat.notMem_of_lt_sInf hkL
    simp only [Set.mem_setOf_eq, not_le] at hnot
    have ih' := ih (by omega)
    set t := (Real.logb 2)^[k] (a α₀ 0) with ht
    rw [Function.iterate_succ_apply', ← ht, a_succ α₀ h0 h1]
    have hak := a_ge α₀ h0 h1 k
    have hl2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
    have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : 0 ≤ Real.log t := Real.log_nonneg hnot.le
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hmono : Real.log (a α₀ k) ≤ Real.log (8 * t) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), h8] at hmono
    have : Real.log t ≤ Real.logb 2 t := by
      rw [Real.logb, le_div_iff₀ hl2p]; nlinarith
    show 1 + Real.log (a α₀ k) ≤ 2 * Real.logb 2 t + 6
    linarith

lemma log_le_frac (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Real.log (1 + d) ≤ 6 * d / (6 + d) := by
  set s := Real.sqrt (1 + d) with hs
  have hs2 : s ^ 2 = 1 + d := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 + d / 3 ≤ s := by nlinarith
  have hlog : Real.log (1 + d) = 2 * Real.log s := by
    rw [hs, Real.log_sqrt (by linarith)]; ring
  have hsp : 0 < s := by linarith
  have h3 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hsp
  rw [hlog, le_div_iff₀ (by linarith)]
  nlinarith

lemma phase2 (h0 : 0 < α₀) (h1 : α₀ ≤ 1) (J : ℕ) (hJ : a α₀ J ≤ 2) (m : ℕ) :
    a α₀ (J + m) - 1 ≤ 6 / ((m : ℝ) + 6) := by
  induction m with
  | zero => have := a_ge α₀ h0 h1 J; simp; linarith
  | succ m ih =>
    have hge := a_ge α₀ h0 h1 (J + m)
    have hd0 : 0 ≤ a α₀ (J + m) - 1 := by linarith
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hd1 : a α₀ (J + m) - 1 ≤ 1 := by
      have : (6 : ℝ) / (m + 6) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [← add_assoc, a_succ α₀ h0 h1]
    have hl := log_le_frac (a α₀ (J + m) - 1) hd0 hd1
    rw [show 1 + (a α₀ (J + m) - 1) = a α₀ (J + m) by ring] at hl
    set d := a α₀ (J + m) - 1 with hd
    have : 6 * d / (6 + d) ≤ 6 / ((m + 1 : ℕ) + 6 : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : d * (m + 6) ≤ 6 := by
        have := (le_div_iff₀ (show (0 : ℝ) < m + 6 by linarith)).1 ih
        linarith
      nlinarith
    linarith

end seq

end BayesOptStop.Scheme.Dev.L6

namespace BayesOptStop.Scheme

theorem chk_lemma_6 :
    ∃ C : ℝ, 0 < C ∧ ∀ ε α₀ : ℝ, 0 < ε → ε ≤ 1 → 0 < α₀ → α₀ ≤ 1 →
      ∃ J : ℕ, (J : ℝ) ≤ C * ((logStarReal (1 / α₀) : ℝ) + 1 / ε) ∧
        1 - ε / 2 ≤ alphaSeq α₀ J := by
  refine ⟨16, by norm_num, fun ε α₀ hε0 hε1 hα0 hα1 => ?_⟩
  have ha0 : Dev.L6.a α₀ 0 = 1 / α₀ := rfl
  have hne : ∃ k : ℕ, (Real.logb 2)^[k] (Dev.L6.a α₀ 0) ≤ 1 := Dev.L6.logb_iter_nonempty _
  set L := sInf {k : ℕ | (Real.logb 2)^[k] (Dev.L6.a α₀ 0) ≤ 1} with hL
  have hLdef : logStarReal (1 / α₀) = L := by
    unfold logStarReal; rw [hL, ha0]
  have hmem : (Real.logb 2)^[L] (Dev.L6.a α₀ 0) ≤ 1 := Nat.sInf_mem hne
  have hp1 := Dev.L6.phase1 α₀ hα0 hα1 hne L le_rfl
  have hge := Dev.L6.a_ge α₀ hα0 hα1
  have h8 : Dev.L6.a α₀ L ≤ 8 := by linarith
  have h3 : Dev.L6.a α₀ (L + 3) ≤ 2 := by
    rw [Dev.L6.a_succ α₀ hα0 hα1, Dev.L6.a_succ α₀ hα0 hα1 (L + 1),
      Dev.L6.a_succ α₀ hα0 hα1 L]
    exact Dev.L6.three_steps _ h8 (hge L)
  set m := ⌈12 / ε⌉₊ with hm
  have hmge : 12 / ε ≤ m := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmge
  have hp2 := Dev.L6.phase2 α₀ hα0 hα1 (L + 3) h3 m
  have hεm : 12 ≤ ε * m := by
    have := (div_le_iff₀ hε0).1 hmge
    linarith
  have hd : 6 / ((m : ℝ) + 6) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  refine ⟨L + 3 + m, ?_, ?_⟩
  · rw [hLdef]
    have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h1ε : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hmle : (m : ℝ) ≤ 12 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have : 12 / ε = 12 * (1 / ε) := by ring
    push_cast
    nlinarith
  · have hα : alphaSeq α₀ (L + 3 + m) = 1 / Dev.L6.a α₀ (L + 3 + m) := by
      unfold Dev.L6.a; rw [one_div_one_div]
    rw [hα, le_div_iff₀ (by linarith [hge (L + 3 + m)])]
    have := hge (L + 3 + m)
    nlinarith

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_lemma_6 := @BayesOptStop.Scheme.chk_lemma_6
