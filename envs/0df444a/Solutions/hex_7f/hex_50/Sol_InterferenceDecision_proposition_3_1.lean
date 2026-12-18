-- Prove2me | solution 1 for InterferenceDecision.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:30:22.122306+00:00
-- url     : https://prove2.me/submissions/52fec470-d23b-4cca-a38b-80dcdc58bc8b

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace BDp
open InterferenceDecision

variable {K : ℕ}

lemma sum_ite_val (f : Fin (K + 1) → ℝ) (n : ℕ) :
    ∑ k : Fin (K + 1), (if (k : ℕ) = n then f k else 0) = if h : n < K + 1 then f ⟨n, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro e
      exact hj (Fin.ext e)
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    have := k.isLt
    rw [if_neg]
    omega

lemma col (b tau π : Fin (K + 1) → ℝ) (k' : Fin (K + 1)) :
    ∑ k, π k * bdGenerator b tau k k' =
      (if h : 0 < (k' : ℕ) then π ⟨k' - 1, by omega⟩ * b ⟨k' - 1, by omega⟩ else 0) +
      (if h : (k' : ℕ) < K then π ⟨k' + 1, by omega⟩ * tau ⟨k' + 1, by omega⟩ else 0) -
      π k' * ((if (k' : ℕ) < K then b k' else 0) + (if 0 < (k' : ℕ) then tau k' else 0)) := by
  have hk' := k'.isLt
  have hQ : ∀ k : Fin (K + 1), π k * bdGenerator b tau k k' =
      (if (k : ℕ) = (k' : ℕ) - 1 then (if 0 < (k' : ℕ) then π k * b k else 0) else 0) +
      (if (k : ℕ) = (k' : ℕ) + 1 then π k * tau k else 0) +
      (if (k : ℕ) = (k' : ℕ) then
        -(π k * ((if (k : ℕ) < K then b k else 0) + (if 0 < (k : ℕ) then tau k else 0))) else 0) := by
    intro k
    have hk := k.isLt
    unfold bdGenerator
    by_cases h1 : (k' : ℕ) = k + 1
    · rw [if_pos h1, if_pos (show (k : ℕ) = k' - 1 by omega), if_pos (show 0 < (k' : ℕ) by omega),
        if_neg (show ¬ (k : ℕ) = k' + 1 by omega), if_neg (show ¬ (k : ℕ) = k' by omega)]
      ring
    · rw [if_neg h1]
      by_cases h2 : (k' : ℕ) + 1 = k
      · rw [if_pos h2, if_neg (show ¬ (k : ℕ) = k' - 1 by omega), if_pos (show (k : ℕ) = k' + 1 by omega),
          if_neg (show ¬ (k : ℕ) = k' by omega)]
        ring
      · rw [if_neg h2]
        by_cases h3 : k' = k
        · have h3' : (k : ℕ) = k' := by rw [h3]
          have hA : (if (k : ℕ) = (k' : ℕ) - 1 then (if 0 < (k' : ℕ) then π k * b k else 0) else 0) = 0 := by
            split_ifs <;> first | rfl | (exfalso; omega)
          rw [hA, if_pos h3, if_neg (show ¬ (k : ℕ) = k' + 1 by omega), if_pos h3']
          subst h3
          ring
        · have h3' : ¬ (k : ℕ) = k' := fun e => h3 (Fin.ext e.symm)
          rw [if_neg h3, if_neg h3', if_neg (show ¬ (k : ℕ) = k' + 1 by omega)]
          by_cases h4 : (k : ℕ) = k' - 1
          · rw [if_pos h4, if_neg (show ¬ 0 < (k' : ℕ) by omega)]
            ring
          · rw [if_neg h4]
            ring
  rw [Finset.sum_congr rfl (fun k _ => hQ k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ite_val, sum_ite_val, sum_ite_val]
  rw [dif_pos (show (k' : ℕ) < K + 1 from hk')]
  simp only [Fin.eta]
  by_cases h0 : 0 < (k' : ℕ)
  · rw [dif_pos (show (k' : ℕ) - 1 < K + 1 by omega), if_pos h0, dif_pos h0]
    by_cases hK : (k' : ℕ) < K
    · rw [dif_pos (show (k' : ℕ) + 1 < K + 1 by omega), dif_pos hK]
      ring
    · rw [dif_neg (show ¬ (k' : ℕ) + 1 < K + 1 by omega), dif_neg hK]
      ring
  · rw [dif_neg h0]
    have : ¬ ((k' : ℕ) - 1 < K + 1 ∧ False) := by simp
    by_cases e : (k' : ℕ) - 1 < K + 1
    · rw [dif_pos e, if_neg h0]
      by_cases hK : (k' : ℕ) < K
      · rw [dif_pos (show (k' : ℕ) + 1 < K + 1 by omega), dif_pos hK]
        ring
      · rw [dif_neg (show ¬ (k' : ℕ) + 1 < K + 1 by omega), dif_neg hK]
        ring
    · omega

/-- Detailed balance in ℕ-indexed form. -/
def DB (b tau π : Fin (K + 1) → ℝ) : Prop :=
  ∀ n (hn : n < K), π ⟨n + 1, by omega⟩ * tau ⟨n + 1, by omega⟩ = b ⟨n, by omega⟩ * π ⟨n, by omega⟩

lemma db_of_sol (b tau π : Fin (K + 1) → ℝ) (h : ∀ k', ∑ k, π k * bdGenerator b tau k k' = 0) :
    DB b tau π := by
  intro n
  induction n with
  | zero =>
    intro hn
    have := h ⟨0, by omega⟩
    rw [col] at this
    simp only [lt_irrefl, dif_neg, not_false_eq_true, if_false, zero_add, Fin.val_mk] at this
    rw [dif_pos hn, if_pos hn] at this
    linarith
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have := h ⟨n + 1, by omega⟩
    rw [col] at this
    simp only [Fin.val_mk, Nat.add_sub_cancel] at this
    rw [dif_pos (by omega), dif_pos hn, if_pos hn, if_pos (by omega)] at this
    linarith

lemma sol_of_db (b tau π : Fin (K + 1) → ℝ) (h : DB b tau π) :
    ∀ k', ∑ k, π k * bdGenerator b tau k k' = 0 := by
  intro k'
  obtain ⟨m, hm⟩ := k'
  rw [col]
  simp only [Fin.val_mk]
  by_cases h0 : 0 < m
  · have e1 := h (m - 1) (by omega)
    simp only [show m - 1 + 1 = m by omega] at e1
    rw [dif_pos h0, if_pos h0]
    by_cases hK : m < K
    · have e2 := h m hK
      rw [dif_pos hK, if_pos hK]
      linear_combination (-1 : ℝ) * e1 + e2
    · rw [dif_neg hK, if_neg hK]
      linear_combination (-1 : ℝ) * e1
  · rw [dif_neg h0, if_neg h0]
    by_cases hK : m < K
    · have e2 := h m hK
      rw [dif_pos hK, if_pos hK]
      linear_combination e2
    · rw [dif_neg hK, if_neg hK]
      ring

/-- Unnormalized product form. -/
noncomputable def wN (b tau : Fin (K + 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => wN b tau n * (if h : n < K + 1 then b ⟨n, h⟩ else 1) /
      (if h : n + 1 < K + 1 then tau ⟨n + 1, h⟩ else 1)

lemma wN_pos (b tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    ∀ n, n ≤ K → 0 < wN b tau n := by
  intro n
  induction n with
  | zero => intro _; simp [wN]
  | succ n ih =>
    intro hn
    simp only [wN]
    rw [dif_pos (by omega), dif_pos (by omega)]
    apply div_pos (mul_pos (ih (by omega)) (hb _ (by simp; omega)))
    apply ht
    intro e
    have := congrArg Fin.val e
    simp at this

lemma db_eq_w (b tau π : Fin (K + 1) → ℝ) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k)
    (h : DB b tau π) : ∀ n (hn : n < K + 1), π ⟨n, hn⟩ = π 0 * wN b tau n := by
  intro n
  induction n with
  | zero => intro hn; simp [wN]
  | succ n ih =>
    intro hn
    have e := h n (by omega)
    have ht' : 0 < tau ⟨n + 1, hn⟩ := by
      apply ht
      intro e
      have := congrArg Fin.val e
      simp at this
    simp only [wN]
    rw [dif_pos (by omega), dif_pos hn]
    rw [show π 0 * (wN b tau n * b ⟨n, by omega⟩ / tau ⟨n + 1, hn⟩) =
      (π 0 * wN b tau n) * b ⟨n, by omega⟩ / tau ⟨n + 1, hn⟩ by ring, ← ih (by omega)]
    field_simp
    linarith [e]

/-- Normalized product form. -/
noncomputable def piW (b tau : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  wN b tau k / ∑ j : Fin (K + 1), wN b tau j

lemma piW_spec (b tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    (∀ k, 0 < piW b tau k) ∧ ∑ k, piW b tau k = 1 ∧ DB b tau (piW b tau) := by
  have hw : ∀ k : Fin (K + 1), 0 < wN b tau k := fun k => wN_pos b tau hb ht k (by have := k.isLt; omega)
  have hS : 0 < ∑ j : Fin (K + 1), wN b tau j :=
    Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  refine ⟨fun k => div_pos (hw k) hS, ?_, ?_⟩
  · unfold piW
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  · intro n hn
    unfold piW
    simp only [Fin.val_mk, wN]
    rw [dif_pos (by omega), dif_pos (by omega)]
    have ht' : 0 < tau ⟨n + 1, by omega⟩ := by
      apply ht
      intro e
      have := congrArg Fin.val e
      simp at this
    field_simp

lemma db_unique (b tau π : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k)
    (h : DB b tau π) (hs : ∑ k, π k = 1) : π = piW b tau := by
  have hw : ∀ k : Fin (K + 1), 0 < wN b tau k := fun k => wN_pos b tau hb ht k (by have := k.isLt; omega)
  have hS : 0 < ∑ j : Fin (K + 1), wN b tau j :=
    Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  have hπ : ∀ k : Fin (K + 1), π k = π 0 * wN b tau k := fun k => db_eq_w b tau π ht h k k.isLt
  have h0 : π 0 * ∑ j : Fin (K + 1), wN b tau j = 1 := by
    rw [Finset.mul_sum, ← hs]
    exact Finset.sum_congr rfl (fun k _ => (hπ k).symm)
  funext k
  unfold piW
  rw [hπ k, eq_div_iff hS.ne']
  calc π 0 * wN b tau k * ∑ j : Fin (K + 1), wN b tau j
        = (π 0 * ∑ j : Fin (K + 1), wN b tau j) * wN b tau k := by ring
    _ = wN b tau k := by rw [h0, one_mul]

lemma ctmc_eq (b tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    ctmcStationary b tau = piW b tau := by
  obtain ⟨hp, hs, hd⟩ := piW_spec b tau hb ht
  have hex : ∃! π : Fin (K + 1) → ℝ,
      (∀ k', ∑ k, π k * bdGenerator b tau k k' = 0) ∧ ∑ k, π k = 1 := by
    refine ⟨piW b tau, ⟨sol_of_db b tau _ hd, hs⟩, ?_⟩
    rintro π ⟨h1, h2⟩
    exact db_unique b tau π hb ht (db_of_sol b tau π h1) h2
  unfold ctmcStationary
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.exists.choose_spec
  exact db_unique b tau _ hb ht (db_of_sol b tau _ h1) h2

lemma ctmc_spec (b tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    (∀ k, 0 < ctmcStationary b tau k) ∧ ∑ k, ctmcStationary b tau k = 1 ∧
      DB b tau (ctmcStationary b tau) := by
  rw [ctmc_eq b tau hb ht]
  exact piW_spec b tau hb ht

/-! ## Chebyshev sum inequality / monotone likelihood ratio -/

lemma cheb_identity (π r f : Fin (K + 1) → ℝ) :
    ∑ m, ∑ n, π m * π n * ((r m - r n) * (f m - f n)) =
      2 * ((∑ m, π m) * (∑ m, π m * r m * f m) - (∑ m, π m * r m) * (∑ m, π m * f m)) := by
  have : ∀ m n, π m * π n * ((r m - r n) * (f m - f n)) =
      (π m * r m * f m) * π n + π m * (π n * r n * f n) - (π m * r m) * (π n * f n) -
        (π m * f m) * (π n * r n) := by intros; ring
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma cheb_term_nonneg (π r f : Fin (K + 1) → ℝ) (hπ : ∀ k, 0 ≤ π k) (hr : Monotone r)
    (hf : Monotone f) (m n : Fin (K + 1)) : 0 ≤ π m * π n * ((r m - r n) * (f m - f n)) := by
  apply mul_nonneg (mul_nonneg (hπ m) (hπ n))
  rcases le_total m n with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hr h]) (by linarith [hf h])
  · exact mul_nonneg (by linarith [hr h]) (by linarith [hf h])

lemma mlr_le (π π' f : Fin (K + 1) → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = ∑ k, π' k)
    (hr : Monotone (fun k => π' k / π k)) (hf : Monotone f) :
    ∑ k, π k * f k ≤ ∑ k, π' k * f k := by
  have hid := cheb_identity π (fun k => π' k / π k) f
  have hpr : ∀ k, π k * (π' k / π k) = π' k := fun k => by field_simp [(hπ k).ne']
  simp only [hpr] at hid
  have h0 : 0 ≤ ∑ m, ∑ n, π m * π n * ((π' m / π m - π' n / π n) * (f m - f n)) :=
    Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun n _ =>
      cheb_term_nonneg π (fun k => π' k / π k) f (fun k => (hπ k).le) hr hf m n))
  have hS : 0 < ∑ k, π k := Finset.sum_pos (fun j _ => hπ j) Finset.univ_nonempty
  rw [hid, ← hs] at h0
  have h1 : 0 ≤ (∑ m, π m) * ((∑ m, π' m * f m) - (∑ m, π m * f m)) := by
    linarith [h0, mul_sub (∑ m, π m) (∑ m, π' m * f m) (∑ m, π m * f m)]
  linarith [(mul_nonneg_iff_of_pos_left hS).1 h1]

lemma mlr_lt (π π' f : Fin (K + 1) → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = ∑ k, π' k)
    (hr : Monotone (fun k => π' k / π k)) (hf : Monotone f) (m₀ n₀ : Fin (K + 1))
    (hrm : π' m₀ / π m₀ < π' n₀ / π n₀) (hfm : f m₀ < f n₀) :
    ∑ k, π k * f k < ∑ k, π' k * f k := by
  have hid := cheb_identity π (fun k => π' k / π k) f
  have hpr : ∀ k, π k * (π' k / π k) = π' k := fun k => by field_simp [(hπ k).ne']
  simp only [hpr] at hid
  set T := fun m n => π m * π n * ((π' m / π m - π' n / π n) * (f m - f n)) with hT
  have hnn : ∀ m n, 0 ≤ T m n := fun m n =>
    cheb_term_nonneg π (fun k => π' k / π k) f (fun k => (hπ k).le) hr hf m n
  have hpos : 0 < T m₀ n₀ := by
    simp only [hT]
    apply mul_pos (mul_pos (hπ m₀) (hπ n₀))
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h0 : 0 < ∑ m, ∑ n, T m n := by
    calc 0 < T m₀ n₀ := hpos
      _ ≤ ∑ n, T m₀ n := Finset.single_le_sum (fun n _ => hnn m₀ n) (Finset.mem_univ n₀)
      _ ≤ ∑ m, ∑ n, T m n := Finset.single_le_sum (f := fun m => ∑ n, T m n)
          (fun m _ => Finset.sum_nonneg (fun n _ => hnn m n)) (Finset.mem_univ m₀)
  have hS : 0 < ∑ k, π k := Finset.sum_pos (fun j _ => hπ j) Finset.univ_nonempty
  simp only [hT] at h0
  rw [hid, ← hs] at h0
  have h1 : 0 < (∑ m, π m) * ((∑ m, π' m * f m) - (∑ m, π m * f m)) := by
    linarith [h0, mul_sub (∑ m, π m) (∑ m, π' m * f m) (∑ m, π m * f m)]
  have := (mul_pos_iff_of_pos_left hS).1 h1
  linarith

/-- Ratio monotonicity for detailed-balance laws with ordered birth rates. -/
lemma ratio_step (b b' tau π π' : Fin (K + 1) → ℝ) (hπ : ∀ k, 0 < π k) (hπ' : ∀ k, 0 < π' k)
    (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) (hd : DB b tau π) (hd' : DB b' tau π') (i : Fin K) :
    π' i.castSucc / π i.castSucc * (b' i.castSucc / b i.castSucc) = π' i.succ / π i.succ := by
  have e := hd i i.isLt
  have e' := hd' i i.isLt
  have ht' : 0 < tau i.succ := ht _ (Fin.succ_ne_zero i)
  change π i.succ * tau i.succ = b i.castSucc * π i.castSucc at e
  change π' i.succ * tau i.succ = b' i.castSucc * π' i.castSucc at e'
  have hb : 0 < b i.castSucc := by
    have := mul_pos (hπ i.succ) ht'
    rw [e] at this
    exact pos_of_mul_pos_left this (hπ _).le
  have h1 : π i.succ = b i.castSucc * π i.castSucc / tau i.succ := by
    field_simp; linarith
  have h2 : π' i.succ = b' i.castSucc * π' i.castSucc / tau i.succ := by
    field_simp; linarith
  rw [h1, h2]
  field_simp [(hπ i.castSucc).ne', hb.ne', ht'.ne']

lemma ratio_mono (b b' tau π π' : Fin (K + 1) → ℝ) (hπ : ∀ k, 0 < π k) (hπ' : ∀ k, 0 < π' k)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (hbb : ∀ k : Fin (K + 1), (k : ℕ) < K → b k ≤ b' k)
    (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) (hd : DB b tau π) (hd' : DB b' tau π') :
    Monotone (fun k => π' k / π k) := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  have e := ratio_step b b' tau π π' hπ hπ' ht hd hd' i
  rw [← e]
  have hbi := hb i.castSucc (by simp)
  have hle : 1 ≤ b' i.castSucc / b i.castSucc := by
    rw [le_div_iff₀ hbi]; linarith [hbb i.castSucc (by simp)]
  have : 0 < π' i.castSucc / π i.castSucc := div_pos (hπ' _) (hπ _)
  nlinarith

lemma ratio_strict (b b' tau π π' : Fin (K + 1) → ℝ) (hπ : ∀ k, 0 < π k) (hπ' : ∀ k, 0 < π' k)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k)
    (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) (hd : DB b tau π) (hd' : DB b' tau π') (i : Fin K)
    (hlt : b i.castSucc < b' i.castSucc) :
    π' i.castSucc / π i.castSucc < π' i.succ / π i.succ := by
  have e := ratio_step b b' tau π π' hπ hπ' ht hd hd' i
  rw [← e]
  have hbi := hb i.castSucc (by simp)
  have hle : 1 < b' i.castSucc / b i.castSucc := by
    rw [lt_div_iff₀ hbi]; linarith
  have : 0 < π' i.castSucc / π i.castSucc := div_pos (hπ' _) (hπ _)
  nlinarith

lemma tailSum_eq (μ : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    tailSum μ k = ∑ k', μ k' * (if k ≤ k' then 1 else 0) := by
  unfold tailSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

theorem dom (b b' tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (hbb : ∀ k : Fin (K + 1), (k : ℕ) < K → b k ≤ b' k)
    (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    (∀ k, tailSum (ctmcStationary b tau) k ≤ tailSum (ctmcStationary b' tau) k) ∧
      ((∃ k : Fin (K + 1), (k : ℕ) < K ∧ b k < b' k) →
        StochDom (ctmcStationary b' tau) (ctmcStationary b tau)) := by
  have hb' : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b' k := fun k hk => lt_of_lt_of_le (hb k hk) (hbb k hk)
  obtain ⟨hp, hs, hd⟩ := ctmc_spec b tau hb ht
  obtain ⟨hp', hs', hd'⟩ := ctmc_spec b' tau hb' ht
  have hr := ratio_mono b b' tau _ _ hp hp' hb hbb ht hd hd'
  have hsum : ∑ k, ctmcStationary b tau k = ∑ k, ctmcStationary b' tau k := by rw [hs, hs']
  have hind : ∀ k : Fin (K + 1), Monotone (fun k' : Fin (K + 1) => (if k ≤ k' then (1 : ℝ) else 0)) := by
    intro k x y hxy
    simp only
    split_ifs with h1 h2 <;> try norm_num
    exact absurd (le_trans h1 hxy) h2
  have hweak : ∀ k, tailSum (ctmcStationary b tau) k ≤ tailSum (ctmcStationary b' tau) k := by
    intro k
    rw [tailSum_eq, tailSum_eq]
    exact mlr_le _ _ _ hp hsum hr (hind k)
  refine ⟨hweak, ?_⟩
  rintro ⟨k, hk, hlt⟩
  refine ⟨hweak, ?_⟩
  let i : Fin K := ⟨k, hk⟩
  have hki : k = i.castSucc := Fin.ext rfl
  refine ⟨i.succ, ?_⟩
  rw [tailSum_eq, tailSum_eq]
  apply mlr_lt _ _ _ hp hsum hr (hind i.succ) i.castSucc i.succ
  · exact ratio_strict b b' tau _ _ hp hp' hb ht hd hd' i (by rw [← hki]; exact hlt)
  · simp only [le_refl, if_true]
    rw [if_neg]
    · norm_num
    · rw [not_le]; exact Fin.castSucc_lt_succ


lemma book_pos {p : Fin (K + 1) → ℝ} (hB : BookingAssumption p) (k : Fin (K + 1))
    (hk : (k : ℕ) < K) : 0 < p k := by
  have hlt : k < Fin.last K := by rw [Fin.lt_def]; simpa using hk
  have := hB.1 hlt
  rw [hB.2.1] at this
  exact this

lemma flux (b tau π : Fin (K + 1) → ℝ) (hd : DB b tau π) (hbK : b (Fin.last K) = 0)
    (ht0 : tau 0 = 0) : ∑ k, π k * b k = ∑ k, π k * tau k := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, hbK, ht0, mul_zero, mul_zero, add_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have e := hd i i.isLt
  change π i.succ * tau i.succ = b i.castSucc * π i.castSucc at e
  rw [e]; ring

lemma neg_mono {p : Fin (K + 1) → ℝ} (hB : BookingAssumption p) : Monotone (fun k => -p k) :=
  fun _ _ h => neg_le_neg (hB.1.antitone h)

theorem pos_case (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hpos : P.StrictlyPositive) : P.GTE < P.ADE a ∧ 0 < P.GTE := by
  obtain ⟨hK, hlam, hB0, hB1, hD⟩ := hP
  obtain ⟨hle, j, hj⟩ := hpos
  have ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < P.tau k := hD.2.1
  have hjK : (j : ℕ) < K := by
    by_contra h
    have : j = Fin.last K := Fin.ext (by simp; have := j.isLt; omega)
    rw [this, hB0.2.1, hB1.2.1] at hj
    exact lt_irrefl _ hj
  let i : Fin K := ⟨j, hjK⟩
  have hji : j = i.castSucc := Fin.ext rfl
  let b0 : Fin (K + 1) → ℝ := fun k => P.lam * P.p0 k
  let b1 : Fin (K + 1) → ℝ := fun k => P.lam * P.p1 k
  let ba : Fin (K + 1) → ℝ := fun k => P.lam * P.qa a k
  have hb0 : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b0 k := fun k hk => mul_pos hlam (book_pos hB0 k hk)
  have hb0a : ∀ k : Fin (K + 1), (k : ℕ) < K → b0 k ≤ ba k := by
    intro k _
    simp only [b0, ba, Platform.qa]
    have := hle k
    apply mul_le_mul_of_nonneg_left _ hlam.le
    nlinarith
  have hba1 : ∀ k : Fin (K + 1), (k : ℕ) < K → ba k ≤ b1 k := by
    intro k _
    simp only [b1, ba, Platform.qa]
    have := hle k
    apply mul_le_mul_of_nonneg_left _ hlam.le
    nlinarith
  have hba : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < ba k := fun k hk => lt_of_lt_of_le (hb0 k hk) (hb0a k hk)
  have hb1 : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b1 k := fun k hk => lt_of_lt_of_le (hba k hk) (hba1 k hk)
  obtain ⟨hp0, hs0, hd0⟩ := ctmc_spec b0 P.tau hb0 ht
  obtain ⟨hpa, hsa, hda⟩ := ctmc_spec ba P.tau hba ht
  obtain ⟨hp1, hs1, hd1⟩ := ctmc_spec b1 P.tau hb1 ht
  have eG : P.GTE = ∑ k, ctmcStationary b1 P.tau k * P.p1 k - ∑ k, ctmcStationary b0 P.tau k * P.p0 k := rfl
  have eA : P.ADE a = ∑ k, ctmcStationary ba P.tau k * P.p1 k - ∑ k, ctmcStationary ba P.tau k * P.p0 k := rfl
  have hra1 := ratio_mono ba b1 P.tau _ _ hpa hp1 hba hba1 ht hda hd1
  have hr0a := ratio_mono b0 ba P.tau _ _ hp0 hpa hb0 hb0a ht hd0 hda
  have hr01 := ratio_mono b0 b1 P.tau _ _ hp0 hp1 hb0 (fun k hk => le_trans (hb0a k hk) (hba1 k hk)) ht hd0 hd1
  have hsa1 : ∑ k, ctmcStationary ba P.tau k = ∑ k, ctmcStationary b1 P.tau k := by rw [hsa, hs1]
  have hs0a : ∑ k, ctmcStationary b0 P.tau k = ∑ k, ctmcStationary ba P.tau k := by rw [hsa, hs0]
  have hs01 : ∑ k, ctmcStationary b0 P.tau k = ∑ k, ctmcStationary b1 P.tau k := by rw [hs1, hs0]
  have hneg : ∀ (π : Fin (K + 1) → ℝ) (p : Fin (K + 1) → ℝ),
      ∑ k, π k * (fun k => -p k) k = -∑ k, π k * p k := by
    intro π p; simp [Finset.sum_neg_distrib]
  have hstrict1 : P.p1 i.succ < P.p1 i.castSucc := hB1.1 Fin.castSucc_lt_succ
  have hstrict0 : P.p0 i.succ < P.p0 i.castSucc := hB0.1 Fin.castSucc_lt_succ
  -- (A) Σ π1 p1 ≤ Σ πa p1, strict if a < 1
  have hA : ∑ k, ctmcStationary b1 P.tau k * P.p1 k ≤ ∑ k, ctmcStationary ba P.tau k * P.p1 k := by
    have := mlr_le _ _ _ hpa hsa1 hra1 (neg_mono hB1)
    rw [hneg, hneg] at this; linarith
  have hB : ∑ k, ctmcStationary ba P.tau k * P.p0 k ≤ ∑ k, ctmcStationary b0 P.tau k * P.p0 k := by
    have := mlr_le _ _ _ hp0 hs0a hr0a (neg_mono hB0)
    rw [hneg, hneg] at this; linarith
  have hlt : P.GTE < P.ADE a := by
    rw [eG, eA]
    rcases lt_or_eq_of_le ha1 with ha | ha
    · have : ∑ k, ctmcStationary b1 P.tau k * P.p1 k < ∑ k, ctmcStationary ba P.tau k * P.p1 k := by
        have hlt' : ba i.castSucc < b1 i.castSucc := by
          simp only [ba, b1, Platform.qa]
          apply mul_lt_mul_of_pos_left _ hlam
          rw [← hji]; nlinarith
        have := mlr_lt _ _ _ hpa hsa1 hra1 (neg_mono hB1) i.castSucc i.succ
          (ratio_strict ba b1 P.tau _ _ hpa hp1 hba ht hda hd1 i hlt') (by show -P.p1 i.castSucc < -P.p1 i.succ; linarith)
        rw [hneg, hneg] at this; linarith
      linarith
    · have : ∑ k, ctmcStationary ba P.tau k * P.p0 k < ∑ k, ctmcStationary b0 P.tau k * P.p0 k := by
        have hlt' : b0 i.castSucc < ba i.castSucc := by
          simp only [ba, b0, Platform.qa]
          apply mul_lt_mul_of_pos_left _ hlam
          rw [← hji, ha]; nlinarith
        have := mlr_lt _ _ _ hp0 hs0a hr0a (neg_mono hB0) i.castSucc i.succ
          (ratio_strict b0 ba P.tau _ _ hp0 hpa hb0 ht hd0 hda i hlt') (by show -P.p0 i.castSucc < -P.p0 i.succ; linarith)
        rw [hneg, hneg] at this; linarith
      linarith
  refine ⟨hlt, ?_⟩
  -- GTE > 0 via λρ = Σ τ π
  have hf0 := flux b0 P.tau _ hd0 (by simp [b0, hB0.2.1]) hD.1
  have hf1 := flux b1 P.tau _ hd1 (by simp [b1, hB1.2.1]) hD.1
  have hlast : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hlt' : b0 i.castSucc < b1 i.castSucc := by
    simp only [b0, b1]; rw [← hji]; exact mul_lt_mul_of_pos_left hj hlam
  have hrs := ratio_strict b0 b1 P.tau _ _ hp0 hp1 hb0 ht hd0 hd1 i hlt'
  have hr0 : ctmcStationary b1 P.tau 0 / ctmcStationary b0 P.tau 0 <
      ctmcStationary b1 P.tau (Fin.last K) / ctmcStationary b0 P.tau (Fin.last K) :=
    lt_of_le_of_lt (hr01 (Fin.zero_le _)) (lt_of_lt_of_le hrs (hr01 (Fin.le_last _)))
  have htl : P.tau 0 < P.tau (Fin.last K) := by rw [hD.1]; exact ht _ hlast.symm
  have key := mlr_lt _ _ _ hp0 hs01 hr01 hD.2.2 0 (Fin.last K) hr0 htl
  rw [← hf0, ← hf1] at key
  have e0 : ∑ k, ctmcStationary b0 P.tau k * b0 k = P.lam * ∑ k, ctmcStationary b0 P.tau k * P.p0 k := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; simp only [b0]; ring
  have e1 : ∑ k, ctmcStationary b1 P.tau k * b1 k = P.lam * ∑ k, ctmcStationary b1 P.tau k * P.p1 k := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; simp only [b1]; ring
  rw [e0, e1] at key
  rw [eG]
  have := lt_of_mul_lt_mul_left key hlam.le
  linarith

/-- The platform with control and treatment swapped. -/
def swapP (P : Platform K) : Platform K := ⟨P.lam, P.p1, P.p0, P.tau⟩

lemma swap_valid (P : Platform K) (hP : P.Valid) : (swapP P).Valid :=
  ⟨hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.1, hP.2.2.2.2⟩

lemma swap_GTE (P : Platform K) : (swapP P).GTE = -P.GTE := by
  have h1 : (swapP P).rho true = P.rho false := rfl
  have h0 : (swapP P).rho false = P.rho true := rfl
  unfold Platform.GTE; rw [h1, h0]; ring

lemma swap_ADE (P : Platform K) (a : ℝ) : (swapP P).ADE (1 - a) = -P.ADE a := by
  have hq : (fun k => (swapP P).lam * (swapP P).qa (1 - a) k) = (fun k => P.lam * P.qa a k) := by
    funext k; simp only [swapP, Platform.qa]; ring
  have hpi : (swapP P).piA (1 - a) = P.piA a := by
    unfold Platform.piA; rw [hq]; rfl
  unfold Platform.ADE; rw [hpi]; simp only [swapP]; ring

lemma swap_strictPos (P : Platform K) (h : P.StrictlyNegative) : (swapP P).StrictlyPositive :=
  ⟨h.1, h.2⟩

theorem thm52 (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (P.StrictlyPositive → P.GTE < P.ADE a ∧ 0 < P.GTE) ∧
    (P.StrictlyNegative → P.ADE a < P.GTE ∧ P.GTE < 0) ∧
    (P.StrictlySignConsistent → |P.GTE| < |P.ADE a| ∧ 0 < |P.GTE|) := by
  have hpos := pos_case P hP a ha0 ha1
  have hneg : P.StrictlyNegative → P.ADE a < P.GTE ∧ P.GTE < 0 := by
    intro h
    have := pos_case (swapP P) (swap_valid P hP) (1 - a) (by linarith) (by linarith) (swap_strictPos P h)
    rw [swap_GTE, swap_ADE] at this
    constructor <;> linarith [this.1, this.2]
  refine ⟨hpos, hneg, ?_⟩
  rintro (h | h)
  · obtain ⟨h1, h2⟩ := hpos h
    rw [abs_of_pos h2, abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hneg h
    rw [abs_of_neg h2, abs_of_neg (by linarith)]
    constructor <;> linarith

end BDp

open InterferenceDecision

theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (hSC : P.SignConsistent)
    (hH0 : P.GTE = 0) : ∀ k, P.p1 k = P.p0 k := by
  by_contra hne
  push Not at hne
  obtain ⟨k, hk⟩ := hne
  have h := BDp.thm52 P hP 0 le_rfl zero_le_one
  rcases hSC with hpos | hneg
  · have := (h.1 ⟨hpos, k, lt_of_le_of_ne (hpos k) (Ne.symm hk)⟩).2
    linarith
  · have := (h.2.1 ⟨hneg, k, lt_of_le_of_ne (hneg k) hk⟩).2
    linarith
