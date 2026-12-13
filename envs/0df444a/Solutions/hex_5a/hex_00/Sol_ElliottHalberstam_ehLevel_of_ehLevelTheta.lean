-- Prove2me | solution 1 for ElliottHalberstam.ehLevel_of_ehLevelTheta
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.325706+00:00
-- url     : https://prove2.me/submissions/050ef1e4-a4d4-4c25-bbc2-d57182280c43

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_53.hex_0d.Thm_ElliottHalberstam_E_le_ETheta
import Theorems.hex_c5.hex_9b.Thm_ElliottHalberstam_card_class_le
import Theorems.hex_f4.hex_d9.Thm_ElliottHalberstam_sum_trivial_le
import Theorems.hex_df.hex_51.Thm_ElliottHalberstam_transfer

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem ETheta_nonneg (x : ℝ) (q : ℕ) : 0 ≤ ETheta x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem sum_Ico_two_sub (g : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Ico 2 N, (g n - g (n + 1)) = g 2 - g N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [sum_Ico_succ_top hN, ih]; ring

theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

theorem invLog_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
  have h1 := log_natCast_pos hn
  have h2 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le h1 h2

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem card_class_le_real (n : ℕ) {q : ℕ} (a : ZMod q) :
    (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ (n : ℝ) / q + 1 := by
  have h : (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_class_le n a
  exact h.trans (by gcongr; exact Nat.cast_div_le)

theorem thetaMod_nonneg (x : ℝ) (q : ℕ) (a : ZMod q) : 0 ≤ thetaMod x q a :=
  sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _

theorem thetaMod_le (n q : ℕ) (a : ZMod q) :
    thetaMod n q a ≤ Real.log n * ((n : ℝ) / q + 1) := by
  rw [thetaMod, Nat.floor_natCast]
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  calc ∑ p ∈ Ioc 0 n with ((p : ℕ) : ZMod q) = a ∧ p.Prime, Real.log p
      ≤ #{p ∈ Ioc 0 n | ((p : ℕ) : ZMod q) = a ∧ p.Prime} • Real.log n := by
        refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
        rw [mem_filter, mem_Ioc] at hp
        exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2)
    _ = Real.log n * #{p ∈ Ioc 0 n | ((p : ℕ) : ZMod q) = a ∧ p.Prime} := by
        rw [nsmul_eq_mul, mul_comm]
    _ ≤ Real.log n * #{p ∈ Ioc 0 n | ((p : ℕ) : ZMod q) = a} := by
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)) hlog
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
    _ ≤ Real.log n * ((n : ℝ) / q + 1) :=
        mul_le_mul_of_nonneg_left (card_class_le_real n a) hlog

theorem ETheta_le_trivial (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ETheta n q ≤ Real.log n * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  have h1 := thetaMod_nonneg n q u
  have h2 : Chebyshev.theta n ≤ 2 * n := by
    have h := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h3 : 0 ≤ Chebyshev.theta n / (q.totient : ℝ) :=
    div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg _)
  calc |thetaMod n q u - Chebyshev.theta n / (q.totient : ℝ)|
      ≤ |thetaMod n q u| + |Chebyshev.theta n / (q.totient : ℝ)| := abs_sub _ _
    _ = thetaMod n q u + Chebyshev.theta n * ((q.totient : ℝ))⁻¹ := by
        rw [abs_of_nonneg h1, abs_of_nonneg h3, div_eq_mul_inv]
    _ ≤ Real.log n * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ :=
        add_le_add (thetaMod_le n q u)
          (mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (Nat.cast_nonneg _)))

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevelTheta θ') : EHLevel θ := by
  intro A hA
  have htot : ∀ N : ℕ, 2 ≤ N → 1 / Real.log N +
      ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        2 * (2 + Real.log N) := by
    intro N hN
    have h1 := sum_Ico_two_sub (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) hN
    beta_reduce at h1
    rw [h1]
    have h2 : (1 : ℝ) / Real.log ((2 : ℕ) : ℝ) ≤ 2 := by
      rw [Nat.cast_ofNat, div_le_iff₀ (Real.log_pos (by norm_num))]
      linarith [Real.log_two_gt_d9]
    have := log_natCast_pos hN
    linarith
  have htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, ETheta n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q) := by
    intro n N Q hn hnN hQ
    refine (sum_le_sum fun q hq ↦ ETheta_le_trivial n (mem_Icc.1 hq).1).trans ?_
    refine sum_trivial_le (by omega) hQ (Real.log_natCast_nonneg n) ?_
    have : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
    linarith
  have hsrc : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ n : ℕ, 2 < n →
      ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, ETheta n q ≤ C * n / Real.log n ^ A := by
    intro A hA
    obtain ⟨C, hC, hb⟩ := h A hA
    exact ⟨C, hC, fun n hn ↦ hb n (by exact_mod_cast hn)⟩
  obtain ⟨C, hC, hb⟩ := transfer (E₁ := fun n q ↦ ETheta n q) (E₂ := fun N q ↦ E N q)
    (α := fun N ↦ 1 / Real.log N)
    (w := fun n ↦ 1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
    hθ hθθ' hθ'1 (fun n q ↦ ETheta_nonneg n q)
    (fun N hN ↦ by have := log_natCast_pos hN; positivity)
    (fun n hn ↦ invLog_weight_nonneg hn) htot (fun N q hN hq ↦ E_le_ETheta hN hq)
    htriv hsrc hA
  refine ⟨C, hC, fun x hx ↦ hb x ⌊(x : ℝ) ^ θ⌋₊ (by omega) ?_⟩
  exact (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg x) (by linarith) hθ.le)
