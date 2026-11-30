-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:00:44.595145+00:00
-- url     : https://prove2.me/submissions/273ca3e1-939b-47af-8e63-5bcd05c2a4d6

import Theorems.hex_bd.hex_c6.Thm_ExactLearningSeparation678_Randomized_theorem_3_6
import Theorems.hex_da.hex_e2.Thm_ExactLearningSeparation678_Randomized_theorem_3_7
import Theorems.hex_08.hex_8a.Thm_ExactLearningSeparation678_Randomized_fact_3_4
import Theorems.hex_be.hex_f0.Thm_ExactLearningSeparation678_quantumExact_lower_padding

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized

lemma card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

lemma card_domain (m : Size) : Fintype.card (Domain m) = N m := by
  simp only [Domain, Fintype.card_sum, Fintype.card_prod, card_F, Label, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, N]
  have : (2 : ℕ) ^ (2 * m.val) = (t m) ^ 2 := by simp only [t]; rw [← pow_mul]; ring_nf
  rw [this]; ring

lemma t_ge (m : Size) : 4 ≤ t m := by
  have := m.property
  simp only [t]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m.val := Nat.pow_le_pow_right (by norm_num) this

lemma t_ge_pow (m : Size) (M : ℕ) (h : M ≤ m.val) : 2 ^ M ≤ t m :=
  Nat.pow_le_pow_right (by norm_num) h

/-- Real-arithmetic core of the final inequality. -/
lemma final_ineq (Kq κ tR Q Nr R : ℝ) (hKq : 0 < Kq) (hκ : 0 < κ) (ht : 2 ≤ tR)
    (hQu : Q ≤ Kq * tR) (hQl : κ * tR ≤ Q) (hsq : 1 ≤ κ ^ 2 * tR)
    (hN : Nr ≤ 2 * tR ^ 14) (hN0 : 0 < Nr) (hR : tR ^ 3 / 10 < R) (hQ1 : 1 < Q) :
    (1 / (300 * Kq ^ 3)) * Q ^ 3 * Real.log Nr / Real.log Q ≤ R := by
  have htpos : 0 < tR := by linarith
  have hlogt : 0 < Real.log tR := Real.log_pos (by linarith)
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  -- log N ≤ 15 log t
  have hlogN : Real.log Nr ≤ 15 * Real.log tR := by
    have h1 : Real.log Nr ≤ Real.log (2 * tR ^ 14) := Real.log_le_log hN0 hN
    have h2 : Real.log (2 * tR ^ 14) = Real.log 2 + 14 * Real.log tR := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have h3 : Real.log 2 ≤ Real.log tR := Real.log_le_log (by norm_num) ht
    linarith
  -- log Q ≥ (1/2) log t
  have hlogQ' : Real.log tR / 2 ≤ Real.log Q := by
    have hsqrt : Real.sqrt tR ≤ κ * tR := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have : Real.log (Real.sqrt tR) = Real.log tR / 2 := by
      rw [Real.log_sqrt (by positivity)]
    rw [← this]
    exact Real.log_le_log (Real.sqrt_pos.2 htpos) (le_trans hsqrt hQl)
  have hQ0 : 0 ≤ Q := by linarith
  have hQ3 : Q ^ 3 ≤ (Kq * tR) ^ 3 := pow_le_pow_left₀ hQ0 hQu 3
  have hlogN0 : 0 ≤ Real.log Nr ∨ Real.log Nr < 0 := le_or_gt 0 (Real.log Nr)
  rw [div_le_iff₀ hlogQ]
  have hRpos : 0 < R := by have : 0 < tR ^ 3 / 10 := by positivity
                           linarith
  rcases hlogN0 with h0 | h0
  · calc (1 / (300 * Kq ^ 3)) * Q ^ 3 * Real.log Nr
        ≤ (1 / (300 * Kq ^ 3)) * (Kq * tR) ^ 3 * (15 * Real.log tR) := by
          apply mul_le_mul _ hlogN h0 (by positivity)
          exact mul_le_mul_of_nonneg_left hQ3 (by positivity)
      _ = tR ^ 3 / 10 * (Real.log tR / 2) := by field_simp; ring
      _ ≤ R * Real.log Q := by
          apply mul_le_mul (le_of_lt hR) hlogQ' (by positivity) (le_of_lt hRpos)
  · have : (1 / (300 * Kq ^ 3)) * Q ^ 3 * Real.log Nr ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt h0)
    have : 0 ≤ R * Real.log Q := by positivity
    linarith

end ExactLearningSeparation678.Randomized

open ExactLearningSeparation678 ExactLearningSeparation678.Randomized

theorem solution :
    (∀ m : Size, (conceptClass m).Nonempty ∧ Fintype.card (Domain m) = N m) ∧
    (∀ B : ℕ, ∃ M : ℕ, ∀ m : Size, M ≤ m.val → B ≤ Q m) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : Size, m₀ ≤ m.val →
      1 < Q m ∧ c * (Q m : ℝ) ^ 3 * Real.log (N m : ℝ) / Real.log (Q m : ℝ) ≤
        (R m : ℝ)) := by
  obtain ⟨K, hK, h36⟩ := theorem_3_6
  obtain ⟨-, m₁, h37⟩ := theorem_3_7
  obtain ⟨K', hK', hpad⟩ := quantumExact_lower_padding
  -- quantum lower bound Q m ≥ κ t m
  set κ : ℝ := K' * (6 * Real.log 2) / 15 with hκdef
  have hκ : 0 < κ := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have hQlow : ∀ m : Size, κ * (t m : ℝ) ≤ (Q m : ℝ) := by
    intro m
    have ht4 := t_ge m
    have hcard := (fact_3_4 m).2
    -- nonempty learner set
    obtain ⟨-, ⟨T₀, w, A, out, -, hA⟩, -, -⟩ := h36 m
    have hmem : Q m ∈ {T : ℕ | ∃ (w : ℕ) (A : QAlgorithms.QueryAlg (Domain m) Bool (Fin w) T)
        (out : (Domain m × Bool) × Fin w → (Domain m → Bool)),
        QAlgorithms.Learning.IsQExactLearner A out (conceptClass m)} := by
      apply Nat.sInf_mem
      refine ⟨T₀ + t m, w, A, out, ?_⟩
      intro c hc
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
      have h1 := hA p
      have : (1 : ℝ) - 1 / (t m : ℝ) ≥ 2 / 3 := by
        have : (4 : ℝ) ≤ t m := by exact_mod_cast ht4
        rw [ge_iff_le, le_sub_iff_add_le, ← le_sub_iff_add_le']
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    obtain ⟨w', A', out', hL⟩ := hmem
    have hn : Fintype.card (Domain m) ≤ 2 ^ (14 * m.val + 1) := by
      rw [card_domain]; simp only [N, t]
      have e : (2:ℕ) ^ (14 * m.val + 1) = 2 * (2 ^ m.val) ^ 14 := by
        rw [pow_succ, ← pow_mul, mul_comm m.val 14]; ring
      have h13 : (2 ^ m.val) ^ 13 ≤ (2 ^ m.val) ^ 14 :=
        Nat.pow_le_pow_right (by positivity) (by norm_num)
      rw [e]
      calc _ = (2 ^ m.val) ^ 14 + (2 ^ m.val) ^ 13 := by ring
        _ ≤ 2 * (2 ^ m.val) ^ 14 := by omega
    have hC2 : 2 ≤ (conceptClass m).card := by
      rw [hcard]
      calc 2 ≤ 4 := by norm_num
        _ ≤ t m := ht4
        _ = (t m) ^ 1 := (pow_one _).symm
        _ ≤ (t m) ^ (6 * (t m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb := hpad (Domain m) (conceptClass m) hC2 (14 * m.val + 1) (by omega) hn w' (Q m) A'
      out' hL
    rw [hcard] at hb
    -- log |C| = 6 (t+1) m log 2
    have hlogC : Real.log (((t m) ^ (6 * (t m + 1)) : ℕ) : ℝ) =
        (6 * ((t m : ℝ) + 1)) * ((m.val : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Real.log_pow]
      simp only [t]; push_cast; rw [Real.log_pow]; try ring
    rw [hlogC] at hb
    have hm2 : (2 : ℝ) ≤ m.val := by exact_mod_cast m.property
    have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have htpos : (0 : ℝ) < t m := by exact_mod_cast (by omega : 0 < t m)
    push_cast at hb
    rw [div_le_iff₀ (by positivity)] at hb
    -- κ t ≤ Q : from K'·6(t+1) m log2 ≤ Q (14m+1) and (14 m + 1) ≤ 15 m
    have hQ0 : (0 : ℝ) ≤ Q m := by positivity
    by_contra hcon
    push Not at hcon
    have h15 : (14 * (m.val : ℝ) + 1) ≤ 15 * m.val := by linarith
    have : K' * (6 * ((t m : ℝ) + 1) * ((m.val : ℝ) * Real.log 2)) ≤
        (Q m : ℝ) * (15 * m.val) := le_trans hb (mul_le_mul_of_nonneg_left h15 hQ0)
    have h2 : (Q m : ℝ) * (15 * m.val) < κ * t m * (15 * m.val) :=
      mul_lt_mul_of_pos_right hcon (by positivity)
    have h3 : κ * t m * (15 * m.val) ≤ K' * (6 * ((t m : ℝ) + 1) * ((m.val : ℝ) * Real.log 2)) := by
      rw [hκdef]
      have : 0 ≤ K' * 6 * Real.log 2 * m.val := by positivity
      nlinarith
    linarith
  refine ⟨fun m => ⟨?_, card_domain m⟩, ?_, ?_⟩
  · unfold conceptClass; exact Finset.univ_nonempty.image _
  · intro B
    refine ⟨Nat.ceil ((B : ℝ) / κ), fun m hm => ?_⟩
    have h1 : (Nat.ceil ((B : ℝ) / κ) : ℝ) ≤ (t m : ℝ) := by
      have : Nat.ceil ((B : ℝ) / κ) ≤ t m :=
        le_trans (le_of_lt (Nat.lt_two_pow_self)) (t_ge_pow m _ hm)
      exact_mod_cast this
    have h2 : (B : ℝ) ≤ κ * (t m : ℝ) := by
      have := le_trans (Nat.le_ceil ((B : ℝ) / κ)) h1
      rw [div_le_iff₀ hκ] at this; linarith
    have := le_trans h2 (hQlow m)
    exact_mod_cast this
  · set Kq : ℝ := K + 1 with hKq
    refine ⟨1 / (300 * Kq ^ 3), by positivity, max m₁ (Nat.ceil (1 / κ ^ 2 + 1 / κ + 4)), ?_⟩
    intro m hm
    have hm1 : m₁ ≤ m.val := le_trans (le_max_left _ _) hm
    have hm2 : Nat.ceil (1 / κ ^ 2 + 1 / κ + 4) ≤ m.val := le_trans (le_max_right _ _) hm
    have htbig : 1 / κ ^ 2 + 1 / κ + 4 ≤ (t m : ℝ) := by
      have : Nat.ceil (1 / κ ^ 2 + 1 / κ + 4) ≤ t m :=
        le_trans (le_of_lt (Nat.lt_two_pow_self)) (t_ge_pow m _ hm2)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hQl := hQlow m
    have hκt : 1 < κ * (t m : ℝ) := by
      have h1 : 1 / κ < t m := by
        have : 0 < 1 / κ ^ 2 := by positivity
        linarith
      rw [div_lt_iff₀ hκ] at h1; linarith
    have hQ1 : 1 < (Q m : ℝ) := lt_of_lt_of_le hκt hQl
    refine ⟨by exact_mod_cast hQ1, ?_⟩
    apply final_ineq Kq κ (t m) (Q m) (N m) (R m) (by positivity) hκ
    · have := t_ge m; exact_mod_cast (by omega : 2 ≤ t m)
    · exact (h36 m).1
    · exact hQl
    · have h1 : 1 / κ ^ 2 ≤ t m := by
        have : 0 < 1 / κ := by positivity
        linarith
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    · simp only [N]; push_cast
      have : (t m : ℝ) ^ 13 ≤ (t m : ℝ) ^ 14 :=
        pow_le_pow_right₀ (by have := t_ge m; exact_mod_cast (by omega : 1 ≤ t m)) (by norm_num)
      linarith
    · have h := t_ge m
      have : 0 < t m ^ 13 := pow_pos (by omega) 13
      exact_mod_cast (show 0 < N m by unfold N; omega)
    · exact (h37 m hm1).1
    · exact hQ1
