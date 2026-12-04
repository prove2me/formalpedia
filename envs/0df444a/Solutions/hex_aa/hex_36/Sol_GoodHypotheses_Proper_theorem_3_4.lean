-- Prove2me | solution 1 for GoodHypotheses.Proper.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:28:56.062466+00:00
-- url     : https://prove2.me/submissions/60070b77-7412-4119-a295-7036925f8049

import Mathlib
import Definitions.hex_ba.hex_db.Def_GoodHypotheses_Proper_MWU

open GoodHypotheses.Proper

lemma mwu34_weight_eq {n : ℕ} (η : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    weight η ℓ t i = Real.exp (-η * ∑ s ∈ Finset.range t, ℓ s i) := by
  induction t with
  | zero => simp [weight]
  | succ t ih =>
    simp only [weight, ih, Finset.sum_range_succ, ← Real.exp_add]
    ring_nf

lemma mwu34_weight_pos {n : ℕ} (η : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    0 < weight η ℓ t i := by
  rw [mwu34_weight_eq]; exact Real.exp_pos _

lemma mwu34_sum_pos {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    0 < ∑ j, weight η ℓ t j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ => mwu34_weight_pos η ℓ t j) Finset.univ_nonempty

lemma mwu34_mix_mul {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    mixLoss η ℓ t * ∑ j, weight η ℓ t j = ∑ j, weight η ℓ t j * ℓ t j := by
  have hS := (mwu34_sum_pos hn η ℓ t).ne'
  unfold mixLoss normWeight
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

lemma mwu34_mix_mem {n : ℕ} (hn : 1 ≤ n) (η a b : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ)
    (h : ∀ i, a ≤ ℓ t i ∧ ℓ t i ≤ b) : a ≤ mixLoss η ℓ t ∧ mixLoss η ℓ t ≤ b := by
  have hS := mwu34_sum_pos hn η ℓ t
  have hm := mwu34_mix_mul hn η ℓ t
  have h1 : a * ∑ j, weight η ℓ t j ≤ ∑ j, weight η ℓ t j * ℓ t j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      nlinarith [mwu34_weight_pos η ℓ t j, (h j).1]
  have h2 : ∑ j, weight η ℓ t j * ℓ t j ≤ b * ∑ j, weight η ℓ t j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      nlinarith [mwu34_weight_pos η ℓ t j, (h j).2]
  constructor
  · by_contra hc; rw [not_le] at hc; nlinarith
  · by_contra hc; rw [not_le] at hc; nlinarith

lemma mwu34_step {n : ℕ} (hn : 1 ≤ n) (η a b : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ)
    (hη : 0 < η) (hηB : η * (b - a) ≤ 1)
    (h : ∀ i, a ≤ ℓ t i ∧ ℓ t i ≤ b) :
    ∑ j, weight η ℓ (t + 1) j ≤ (∑ j, weight η ℓ t j) *
      Real.exp (-η * mixLoss η ℓ t + η ^ 2 * (b - a) ^ 2) := by
  set m := mixLoss η ℓ t with hmdef
  set S := ∑ j, weight η ℓ t j with hSdef
  set B := b - a
  have hmm := mwu34_mix_mem hn η a b ℓ t h
  have hmS : m * S = ∑ j, weight η ℓ t j * ℓ t j := mwu34_mix_mul hn η ℓ t
  have key : ∀ j, Real.exp (-η * ℓ t j) ≤
      Real.exp (-η * m) * (1 - η * (ℓ t j - m) + η ^ 2 * B ^ 2) := by
    intro j
    have hx : |-η * (ℓ t j - m)| ≤ η * B := by
      rw [abs_le]; constructor <;> nlinarith [(h j).1, (h j).2, hmm.1, hmm.2]
    have hx1 : |-η * (ℓ t j - m)| ≤ 1 := hx.trans hηB
    have e := Real.abs_exp_sub_one_sub_id_le hx1
    have hsq : (-η * (ℓ t j - m)) ^ 2 ≤ η ^ 2 * B ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hle : Real.exp (-η * (ℓ t j - m)) ≤ 1 - η * (ℓ t j - m) + η ^ 2 * B ^ 2 := by
      have := (abs_le.mp e).2
      nlinarith
    have hsplit : Real.exp (-η * ℓ t j) = Real.exp (-η * m) * Real.exp (-η * (ℓ t j - m)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  calc ∑ j, weight η ℓ (t + 1) j
      = ∑ j, weight η ℓ t j * Real.exp (-η * ℓ t j) := by simp [weight]
    _ ≤ ∑ j, weight η ℓ t j *
          (Real.exp (-η * m) * (1 - η * (ℓ t j - m) + η ^ 2 * B ^ 2)) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (key j) (mwu34_weight_pos η ℓ t j).le
    _ = Real.exp (-η * m) * (S * (1 + η ^ 2 * B ^ 2) - η * (∑ j, weight η ℓ t j * ℓ t j - m * S)) := by
        simp only [hSdef, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = S * (Real.exp (-η * m) * (1 + η ^ 2 * B ^ 2)) := by rw [hmS]; ring
    _ ≤ S * (Real.exp (-η * m) * Real.exp (η ^ 2 * B ^ 2)) := by
        have hS : 0 < S := mwu34_sum_pos hn η ℓ t
        have := Real.add_one_le_exp (η ^ 2 * B ^ 2)
        have := Real.exp_pos (-η * m)
        gcongr
        linarith
    _ = S * Real.exp (-η * m + η ^ 2 * B ^ 2) := by rw [Real.exp_add]

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n T : ℕ) (η a b : ℝ) (ℓ : ℕ → Fin n → ℝ), 1 ≤ n → 1 ≤ T → 0 < η → a < b →
        (∀ t, t < T → ∀ i, a ≤ ℓ t i ∧ ℓ t i ≤ b) →
        ∀ i, (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (mixLoss η ℓ t - ℓ t i)
          ≤ C * (Real.log n / (η * T) + η * (b - a) ^ 2) := by
  refine ⟨1, one_pos, ?_⟩
  intro n T η a b ℓ hn hT hη hab hℓ i
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [one_mul]
  by_cases hηB : η * (b - a) ≤ 1
  · -- potential argument
    have hpot : ∀ t, t ≤ T → ∑ j, weight η ℓ t j ≤
        n * Real.exp (-η * ∑ s ∈ Finset.range t, mixLoss η ℓ s + t * (η ^ 2 * (b - a) ^ 2)) := by
      intro t
      induction t with
      | zero => intro _; simp [weight]
      | succ t ih =>
        intro ht
        have h1 := mwu34_step hn η a b ℓ t hη hηB (hℓ t (by omega))
        have h2 := ih (by omega)
        calc ∑ j, weight η ℓ (t + 1) j
            ≤ (∑ j, weight η ℓ t j) * Real.exp (-η * mixLoss η ℓ t + η ^ 2 * (b - a) ^ 2) := h1
          _ ≤ (n * Real.exp (-η * ∑ s ∈ Finset.range t, mixLoss η ℓ s
                + t * (η ^ 2 * (b - a) ^ 2))) *
                Real.exp (-η * mixLoss η ℓ t + η ^ 2 * (b - a) ^ 2) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = n * Real.exp (-η * ∑ s ∈ Finset.range (t + 1), mixLoss η ℓ s
                + ((t + 1 : ℕ) : ℝ) * (η ^ 2 * (b - a) ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
              push_cast; ring_nf
    have hwi : weight η ℓ T i ≤ ∑ j, weight η ℓ T j :=
      Finset.single_le_sum (fun j _ => (mwu34_weight_pos η ℓ T j).le) (Finset.mem_univ i)
    have hfin := hwi.trans (hpot T le_rfl)
    rw [mwu34_weight_eq] at hfin
    have hl := Real.log_le_log (Real.exp_pos _) hfin
    rw [Real.log_exp, Real.log_mul hnpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hsum : η * ∑ t ∈ Finset.range T, (mixLoss η ℓ t - ℓ t i)
        ≤ Real.log n + T * (η ^ 2 * (b - a) ^ 2) := by
      rw [Finset.sum_sub_distrib]; linarith
    set X := ∑ t ∈ Finset.range T, (mixLoss η ℓ t - ℓ t i)
    have e1 : 1 / (T : ℝ) * X = (η * X) / (η * T) := by field_simp
    have e2 : Real.log n / (η * T) + η * (b - a) ^ 2
        = (Real.log n + T * (η ^ 2 * (b - a) ^ 2)) / (η * T) := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  · rw [not_le] at hηB
    have hterm : ∀ t ∈ Finset.range T, mixLoss η ℓ t - ℓ t i ≤ b - a := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have := (mwu34_mix_mem hn η a b ℓ t (hℓ t ht')).2
      linarith [(hℓ t ht' i).1]
    have hs := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have h1 : 1 / (T : ℝ) * ∑ t ∈ Finset.range T, (mixLoss η ℓ t - ℓ t i) ≤ b - a := by
      rw [one_div_mul_eq_div, div_le_iff₀ hTpos]; linarith
    have h2 : b - a ≤ η * (b - a) ^ 2 := by nlinarith
    have h3 : 0 ≤ Real.log n / (η * T) := by positivity
    linarith
