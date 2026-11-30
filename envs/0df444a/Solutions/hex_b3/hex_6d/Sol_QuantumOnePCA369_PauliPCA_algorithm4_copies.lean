-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_copies
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:35.50825+00:00
-- url     : https://prove2.me/submissions/267526c2-5f5f-4e46-a46f-1a4324a9be0c

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
namespace QuantumOnePCA369.PauliPCA.CPAux
open QuantumOnePCA369.PauliPCA
theorem ite_prop2 {α : Type 1} {c : Prop} [Decidable c] (P Q : α) (Φ : α → Prop)
    (hP : c → Φ P) (hQ : ¬c → Φ Q) : Φ (if c then P else Q) := by
  split
  next h => exact hP h
  next h => exact hQ h
theorem ceil_le_max (x : ℝ) : (⌈x⌉₊ : ℝ) ≤ max x 0 + 1 := by
  have h1 : ⌈x⌉₊ ≤ ⌈max x 0⌉₊ := Nat.ceil_mono (le_max_left _ _)
  have h2 := Nat.ceil_lt_add_one (le_max_right x 0)
  have : (⌈x⌉₊ : ℝ) ≤ ⌈max x 0⌉₊ := by exact_mod_cast h1
  linarith
theorem log2p_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.log (2 + x) :=
  Real.log_nonneg (by linarith)
theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith
theorem rounds_le (n k M : ℕ) (p : ℝ) (t : ℕ) :
    alg4Rounds n k M p t ≤ alg3R (n - (t + 1)) k M (p / 2 ^ (n - (t + 1))) := by
  unfold alg4Rounds
  split_ifs <;> simp
theorem logb_bound (n k ℓ : ℕ) (Δ ε : ℝ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hℓ : ℓ ≤ n)
    (hΔ : 0 < Δ) (hε : 0 < ε) :
    Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k (alg4p n Δ ε / 2 ^ ℓ)) ≤
      14 * ((n : ℝ) + Real.log (2 + 1 / ε) + Real.log (2 + 1 / Δ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hp : 0 < alg4p n Δ ε := by unfold alg4p; exact div_pos (mul_pos hε hΔ) hn0
  have hqpos : 0 < alg4p n Δ ε / 2 ^ ℓ := div_pos hp h2l
  set q := alg4p n Δ ε / 2 ^ ℓ with hq
  have hratio_pos : 0 < alg3BetaMax k / alg3BetaMin ℓ k q := by
    unfold alg3BetaMax alg3BetaMin
    have : 0 < q ^ 2 + q / 2 ^ ℓ := by positivity
    positivity
  have hX : alg3BetaMax k / alg3BetaMin ℓ k q ≤ 8 * 4 ^ n * (n : ℝ) * (1 / ε) * (1 / Δ) := by
    unfold alg3BetaMax alg3BetaMin
    have hs : 0 < q ^ 2 + q / 2 ^ ℓ := by positivity
    have e1 : 24 * (k : ℝ) / (3 * k * (q ^ 2 + q / 2 ^ ℓ)) = 8 / (q ^ 2 + q / 2 ^ ℓ) := by
      field_simp; ring
    rw [e1]
    have e2 : q / 2 ^ ℓ ≤ q ^ 2 + q / 2 ^ ℓ := by nlinarith [sq_nonneg q]
    have hq2 : 0 < q / 2 ^ ℓ := div_pos hqpos h2l
    calc 8 / (q ^ 2 + q / 2 ^ ℓ) ≤ 8 / (q / 2 ^ ℓ) :=
          div_le_div_of_nonneg_left (by norm_num) hq2 e2
      _ = 8 * ((2 : ℝ) ^ ℓ * 2 ^ ℓ) * n * (1 / ε) * (1 / Δ) := by
          rw [hq]; unfold alg4p
          field_simp
      _ = 8 * 4 ^ ℓ * (n : ℝ) * (1 / ε) * (1 / Δ) := by
          rw [← mul_pow]; norm_num
      _ ≤ 8 * 4 ^ n * (n : ℝ) * (1 / ε) * (1 / Δ) := by
          have h4 : (4 : ℝ) ^ ℓ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hℓ
          have : 0 ≤ (n : ℝ) * (1 / ε) * (1 / Δ) := by positivity
          nlinarith
  have hlogX : Real.log (8 * 4 ^ n * (n : ℝ) * (1 / ε) * (1 / Δ)) ≤
      3 + 3 * n + Real.log (2 + 1 / ε) + Real.log (2 + 1 / Δ) := by
    have h8 : Real.log 8 < 3 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
    have h4 : Real.log 4 < 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
    have hln : Real.log n ≤ n := by
      have := Real.log_le_sub_one_of_pos hn0; linarith
    have he : Real.log (1 / ε) ≤ Real.log (2 + 1 / ε) :=
      Real.log_le_log (by positivity) (by linarith)
    have hd : Real.log (1 / Δ) ≤ Real.log (2 + 1 / Δ) :=
      Real.log_le_log (by positivity) (by linarith)
    have a1 : (8 : ℝ) * 4 ^ n ≠ 0 := by positivity
    have a2 : (8 : ℝ) * 4 ^ n * n ≠ 0 := mul_ne_zero a1 hn0.ne'
    have a3 : (8 : ℝ) * 4 ^ n * n * (1 / ε) ≠ 0 := mul_ne_zero a2 (by positivity)
    rw [Real.log_mul a3 (by positivity), Real.log_mul a2 (by positivity),
      Real.log_mul a1 hn0.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : (n : ℝ) * Real.log 4 ≤ n * 2 := by nlinarith
    linarith
  have hT : 0 ≤ 3 + 3 * (n : ℝ) + Real.log (2 + 1 / ε) + Real.log (2 + 1 / Δ) := by
    have := log2p_nonneg (1 / ε) (by positivity)
    have := log2p_nonneg (1 / Δ) (by positivity)
    linarith
  have hlr : Real.log (alg3BetaMax k / alg3BetaMin ℓ k q) ≤
      3 + 3 * n + Real.log (2 + 1 / ε) + Real.log (2 + 1 / Δ) :=
    (Real.log_le_log hratio_pos hX).trans hlogX
  unfold Real.logb
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  have h2 := log_two_gt_half
  have ha := log2p_nonneg (1 / ε) (by positivity)
  have hb := log2p_nonneg (1 / Δ) (by positivity)
  nlinarith
theorem L_ge_n (n : ℕ) (Δ η ε : ℝ) (hΔ : 0 < Δ) (hη : 0 < η) (hε : 0 < ε) :
    (n : ℝ) + Real.log (2 + 1 / ε) + Real.log (2 + 1 / Δ) ≤ polylogL n Δ η ε ∧
    (n : ℝ) ≤ polylogL n Δ η ε := by
  unfold polylogL
  have := log2p_nonneg (1 / ε) (by positivity)
  have := log2p_nonneg (1 / Δ) (by positivity)
  have := log2p_nonneg η hη.le
  constructor <;> linarith
theorem alg3R_bound (n k ℓ M : ℕ) (Δ η ε : ℝ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hℓ : ℓ ≤ n)
    (hΔ : 0 < Δ) (hη : 0 < η) (hε : 0 < ε) :
    (alg3R ℓ k M (alg4p n Δ ε / 2 ^ ℓ) : ℝ) ≤ 30 * M * polylogL n Δ η ε := by
  have hb := logb_bound n k ℓ Δ ε hn hk hℓ hΔ hε
  obtain ⟨h1, h2⟩ := L_ge_n n Δ η ε hΔ hη hε
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := ceil_le_max (Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k (alg4p n Δ ε / 2 ^ ℓ)))
  have hm : max (Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k (alg4p n Δ ε / 2 ^ ℓ))) 0 ≤
      14 * polylogL n Δ η ε := max_le (by linarith) (by linarith)
  unfold alg3R
  push_cast
  have hM : (0 : ℝ) ≤ M := by positivity
  have : (⌈Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k (alg4p n Δ ε / 2 ^ ℓ))⌉₊ : ℝ) ≤
      15 * polylogL n Δ η ε := by linarith
  nlinarith
theorem log_arg_bound (n : ℕ) (Δ η ε δ : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hη : 0 < η)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) ≤ 3 * polylogL n Δ η ε + confD δ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ) = n ^ 3 * η * (1 / Δ) ^ 2 * (1 / ε) ^ 2 * (1 / δ) := by
    field_simp
  rw [e]
  have a1 : (n : ℝ) ^ 3 ≠ 0 := by positivity
  have a2 : (n : ℝ) ^ 3 * η ≠ 0 := mul_ne_zero a1 hη.ne'
  have a3 : (n : ℝ) ^ 3 * η * (1 / Δ) ^ 2 ≠ 0 := mul_ne_zero a2 (by positivity)
  have a4 : (n : ℝ) ^ 3 * η * (1 / Δ) ^ 2 * (1 / ε) ^ 2 ≠ 0 := mul_ne_zero a3 (by positivity)
  rw [Real.log_mul a4 (by positivity), Real.log_mul a3 (by positivity),
    Real.log_mul a2 (by positivity), Real.log_mul a1 hη.ne', Real.log_pow, Real.log_pow,
    Real.log_pow]
  have hln : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos hn0; linarith
  have he : Real.log (1 / ε) ≤ Real.log (2 + 1 / ε) :=
    Real.log_le_log (by positivity) (by linarith)
  have hd : Real.log (1 / Δ) ≤ Real.log (2 + 1 / Δ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hδ' : Real.log (1 / δ) ≤ Real.log (2 + 1 / δ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hη' : Real.log η ≤ Real.log (2 + η) := Real.log_le_log hη (by linarith)
  have := log2p_nonneg (1 / ε) (by positivity)
  have := log2p_nonneg (1 / Δ) (by positivity)
  have := log2p_nonneg η hη.le
  unfold polylogL confD
  push_cast
  linarith
theorem M_bound (CM : ℝ) (n : ℕ) (Δ η ε δ : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (alg4M CM n Δ η ε δ : ℝ) ≤
      (7 * |CM| + 2) * (η ^ 2 / (Δ ^ 3 * ε ^ 3)) * polylogL n Δ η ε ^ 6 * confD δ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_, hLn⟩ := L_ge_n n Δ η ε hΔ hη hε
  set L := polylogL n Δ η ε with hL
  have hL1 : 1 ≤ L := by linarith
  have hD : 1 / 2 < confD δ := by
    unfold confD
    have : Real.log 2 ≤ Real.log (2 + 1 / δ) := Real.log_le_log (by norm_num) (by
      have : 0 < 1 / δ := by positivity
      linarith)
    linarith [log_two_gt_half]
  set D := confD δ with hDdef
  set B := η ^ 2 / (Δ ^ 3 * ε ^ 3) with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity), one_mul]
    have h3 : Δ ^ 3 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
    have h4 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1.le (by norm_num)
    have h5 : ε ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hε.le hεη 2
    have : Δ ^ 3 * ε ^ 3 ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  set lg := Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) with hlg
  have hlg0 : 0 ≤ lg := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ hnR
    have : Δ ^ 2 * ε ^ 2 * δ ≤ 1 * ε * 1 := by
      apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) hδ1.le hδ.le (by positivity)
    nlinarith
  have hlgB : lg ≤ 7 * L * D := by
    have := log_arg_bound n Δ η ε δ hn hΔ hη hε hδ
    nlinarith
  have hA : (n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3) ≤ L ^ 5 * B := by
    rw [hB, mul_div_assoc]
    have : (n : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ hn0.le hLn 5
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hA0 : 0 ≤ (n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3) := by positivity
  have hc := ceil_le_max (CM * ((n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3)) * lg)
  have hmax : max (CM * ((n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3)) * lg) 0 ≤
      |CM| * (L ^ 5 * B) * (7 * L * D) := by
    apply max_le
    · calc CM * ((n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3)) * lg
          ≤ |CM| * ((n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3)) * lg := by
            apply mul_le_mul_of_nonneg_right _ hlg0
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hA0
        _ ≤ |CM| * (L ^ 5 * B) * (7 * L * D) := by
            apply mul_le_mul _ hlgB hlg0 (by positivity)
            exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    · have : 0 ≤ D := by linarith
      positivity
  have hL6 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ hL1
  have hone : (1 : ℝ) ≤ 2 * B * L ^ 6 * D := by
    have : 1 ≤ B * L ^ 6 := by nlinarith
    nlinarith
  unfold alg4M
  have hCM : 0 ≤ |CM| := abs_nonneg _
  have e : |CM| * (L ^ 5 * B) * (7 * L * D) = 7 * |CM| * B * L ^ 6 * D := by ring
  rw [e] at hmax
  nlinarith
end QuantumOnePCA369.PauliPCA.CPAux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.CPAux in
theorem solution : ∀ CM : ℝ, ∃ C a : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (Δ η ε δ : ℝ),
    1 ≤ n → 0 < Δ → Δ ≤ 1 → 0 < η → 0 < ε → ε ≤ η → 0 < δ →
    (alg4 ch CM n Δ η ε δ).copies ≤
      ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ := by
  intro CM
  refine ⟨30 * (7 * |CM| + 2), ((8 : ℕ) : ℝ), ?_⟩
  intro ch n Δ η ε δ hn hΔ hΔ1 hη hε hεη hδ
  rw [Real.rpow_natCast]
  unfold alg4
  refine ite_prop2 _ _ (fun P : PauliProtocol n (VecDesc n) => P.copies ≤
      ⌈30 * (7 * |CM| + 2) * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ 8 *
        confD δ⌉₊) ?_ ?_
  · intro _
    show Fintype.card Empty ≤ _
    simp
  · intro hc
    push Not at hc
    obtain ⟨hε1, hδ1⟩ := hc
    show Fintype.card (Alg4Copy n (alg4k n Δ η ε) (alg4M CM n Δ η ε δ) (alg4p n Δ ε)) ≤ _
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : 1 ≤ alg4k n Δ η ε := by
      unfold alg4k
      have : 0 < (n : ℝ) * η / (Δ * ε) := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr this))
    obtain ⟨_, hLn⟩ := L_ge_n n Δ η ε hΔ hη hε
    set L := polylogL n Δ η ε with hL
    set M := alg4M CM n Δ η ε δ with hMdef
    have hMb := M_bound CM n Δ η ε δ hn hΔ hΔ1 hη hε hεη hε1 hδ hδ1
    rw [← hL, ← hMdef] at hMb
    have hL0 : (0 : ℝ) ≤ L := by
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    have hcard : Fintype.card (Alg4Copy n (alg4k n Δ η ε) M (alg4p n Δ ε)) =
        ∑ t : Fin n, alg4Rounds n (alg4k n Δ η ε) M (alg4p n Δ ε) t * 2 ^ n := by
      simp only [Alg4Copy, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, ZMod.card]
      apply Finset.sum_congr rfl
      intro t _
      rw [← pow_add]
      congr 2
      omega
    have hreal : (Fintype.card (Alg4Copy n (alg4k n Δ η ε) M (alg4p n Δ ε)) : ℝ) ≤
        30 * (7 * |CM| + 2) * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * L ^ 8 * confD δ := by
      rw [hcard]
      push_cast
      have hterm : ∀ t : Fin n, (alg4Rounds n (alg4k n Δ η ε) M (alg4p n Δ ε) t : ℝ) * 2 ^ n ≤
          30 * M * L * 2 ^ n := by
        intro t
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : (alg4Rounds n (alg4k n Δ η ε) M (alg4p n Δ ε) t : ℝ) ≤
            alg3R (n - (t.val + 1)) (alg4k n Δ η ε) M (alg4p n Δ ε / 2 ^ (n - (t.val + 1))) := by
          exact_mod_cast rounds_le _ _ _ _ _
        exact h1.trans (alg3R_bound n _ _ M Δ η ε hn hk (by omega) hΔ hη hε)
      calc (∑ t : Fin n, (alg4Rounds n (alg4k n Δ η ε) M (alg4p n Δ ε) t : ℝ) * 2 ^ n)
          ≤ ∑ _t : Fin n, 30 * (M : ℝ) * L * 2 ^ n := Finset.sum_le_sum (fun t _ => hterm t)
        _ = n * (30 * (M : ℝ) * L * 2 ^ n) := by simp
        _ ≤ L * (30 * (M : ℝ) * L * 2 ^ n) := by
            apply mul_le_mul_of_nonneg_right hLn (by positivity)
        _ = 30 * 2 ^ n * L ^ 2 * (M : ℝ) := by ring
        _ ≤ 30 * 2 ^ n * L ^ 2 * ((7 * |CM| + 2) * (η ^ 2 / (Δ ^ 3 * ε ^ 3)) * L ^ 6 * confD δ) :=
            mul_le_mul_of_nonneg_left hMb (by
              have : (0 : ℝ) ≤ L := by linarith
              positivity)
        _ = 30 * (7 * |CM| + 2) * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * L ^ 8 * confD δ := by ring
    exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
