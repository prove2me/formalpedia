-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.majority_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:56.955204+00:00
-- url     : https://prove2.me/submissions/1c9ee74e-0c50-443d-a583-c3ede613c703

import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

namespace PMAux.MT

open Finset

noncomputable def wt {R : ℕ} (q : ℝ) (c : Fin R → Bool) : ℝ := ∏ r, if c r then q else 1 - q

noncomputable def ind {R : ℕ} (c : Fin R → Bool) : ℝ :=
  if R < 2 * (Finset.univ.filter (fun r => c r = true)).card then (1 : ℝ) else 0

lemma sum_wt_mul (R : ℕ) (q : ℝ) (f : Bool → ℝ) :
    ∑ c : Fin R → Bool, wt q c * ∏ r, f (c r) = (q * f true + (1 - q) * f false) ^ R := by
  calc ∑ c : Fin R → Bool, wt q c * ∏ r, f (c r)
      = ∑ c : Fin R → Bool, ∏ r, ((if c r then q else 1 - q) * f (c r)) := by
        unfold wt; refine Finset.sum_congr rfl (fun c _ => ?_); rw [← Finset.prod_mul_distrib]
    _ = ∏ _r : Fin R, ∑ b : Bool, ((if b then q else 1 - q) * f b) :=
        (Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => (if b then q else 1 - q) * f b)).symm
    _ = _ := by simp [Finset.prod_const, Finset.card_univ]

lemma sum_wt_three (R : ℕ) (q : ℝ) :
    ∑ c : Fin R → Bool, wt q c * ∏ r, (if c r then (3 : ℝ) else 1) = (1 + 2 * q) ^ R := by
  have h := sum_wt_mul R q (fun b => if b then (3 : ℝ) else 1)
  simp only at h
  rw [h]; congr 1; simp; ring

lemma sum_wt (R : ℕ) (q : ℝ) : ∑ c : Fin R → Bool, wt q c = 1 := by
  have h := sum_wt_mul R q (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]; simp

lemma wt_nonneg {R : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (c : Fin R → Bool) : 0 ≤ wt q c := by
  unfold wt; apply Finset.prod_nonneg; intro r _; split_ifs <;> linarith

lemma pow_card (R : ℕ) (c : Fin R → Bool) (t : ℝ) :
    ∏ r, (if c r then t else 1) = t ^ (Finset.univ.filter (fun r => c r = true)).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma ind_le {R : ℕ} (c : Fin R → Bool) :
    ind c ≤ (3 : ℝ) ^ (Finset.univ.filter (fun r => c r = true)).card / Real.sqrt 3 ^ (R + 1) := by
  unfold ind
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  split_ifs with h
  · rw [le_div_iff₀ (by positivity), one_mul]
    rw [show (3 : ℝ) ^ (Finset.univ.filter (fun r => c r = true)).card
        = Real.sqrt 3 ^ (2 * (Finset.univ.filter (fun r => c r = true)).card) by
          rw [pow_mul, Real.sq_sqrt (by norm_num)]]
    apply pow_le_pow_right₀ (by
      have : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
      exact this)
    omega
  · positivity

lemma tail_le (R : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    ∑ c : Fin R → Bool, wt q c * ind c ≤ (Real.sqrt 3 / 2) ^ R := by
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc ∑ c : Fin R → Bool, wt q c * ind c
      ≤ ∑ c : Fin R → Bool, wt q c *
          ((3 : ℝ) ^ (Finset.univ.filter (fun r => c r = true)).card / Real.sqrt 3 ^ (R + 1)) := by
        apply Finset.sum_le_sum; intro c _
        exact mul_le_mul_of_nonneg_left (ind_le c) (wt_nonneg q hq0 (by linarith) c)
    _ = (∑ c : Fin R → Bool, wt q c * ∏ r, (if c r then (3 : ℝ) else 1)) /
          Real.sqrt 3 ^ (R + 1) := by
        rw [Finset.sum_div]; congr 1; funext c; rw [pow_card]; ring
    _ = (1 + 2 * q) ^ R / Real.sqrt 3 ^ (R + 1) := by
        rw [sum_wt_three]
    _ ≤ (3 / 2) ^ R / Real.sqrt 3 ^ R := by
        rw [pow_succ]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (1 + 2 * q) ^ R ≤ (3 / 2) ^ R := pow_le_pow_left₀ (by linarith) (by linarith) R
        have h2 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
        have h3 : (0 : ℝ) ≤ (1 + 2 * q) ^ R := by positivity
        calc (1 + 2 * q) ^ R * Real.sqrt 3 ^ R ≤ (3 / 2) ^ R * Real.sqrt 3 ^ R :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (3 / 2) ^ R * (Real.sqrt 3 ^ R * Real.sqrt 3) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith [show (0 : ℝ) ≤ Real.sqrt 3 ^ R by positivity]
    _ = (Real.sqrt 3 / 2) ^ R := by
        rw [← div_pow]; congr 1
        field_simp
        nlinarith [hs3]

lemma card_flip {R : ℕ} (c : Fin R → Bool) :
    (Finset.univ.filter (fun r => (!c r) = true)).card +
      (Finset.univ.filter (fun r => c r = true)).card = R := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have : ∀ r : Fin R, ((if (!c r) = true then 1 else 0) + (if c r = true then 1 else 0) : ℕ) = 1 := by
    intro r; cases c r <;> simp
  simp_rw [this]; simp

lemma ind_flip_aux {R : ℕ} (hR : Odd R) (c c' : Fin R → Bool)
    (h : (Finset.univ.filter (fun r => c' r = true)).card +
      (Finset.univ.filter (fun r => c r = true)).card = R) : ind c + ind c' = 1 := by
  unfold ind
  obtain ⟨a, ha⟩ := hR
  split_ifs <;> first | omega | norm_num

lemma ind_flip {R : ℕ} (hR : Odd R) (c : Fin R → Bool) : ind c + ind (fun r => !c r) = 1 :=
  ind_flip_aux hR c _ (card_flip c)

lemma wt_flip {R : ℕ} (q : ℝ) (c : Fin R → Bool) : wt (1 - q) (fun r => !c r) = wt q c := by
  unfold wt; congr 1; funext r; rcases Bool.eq_false_or_eq_true (c r) with h | h <;> simp [h]

lemma flip_sum {R : ℕ} (hR : Odd R) (q : ℝ) :
    ∑ c : Fin R → Bool, wt q c * ind c = 1 - ∑ c : Fin R → Bool, wt (1 - q) c * ind c := by
  have e : ∑ c : Fin R → Bool, wt (1 - q) c * ind c =
      ∑ c : Fin R → Bool, wt (1 - q) (fun r => !c r) * ind (fun r => !c r) := by
    let E : (Fin R → Bool) ≃ (Fin R → Bool) :=
      { toFun := fun c r => !c r, invFun := fun c r => !c r,
        left_inv := fun c => by funext r; simp, right_inv := fun c => by funext r; simp }
    exact (Fintype.sum_equiv E _ _ (fun c => rfl)).symm
  rw [e]
  simp_rw [wt_flip]
  have : ∀ c : Fin R → Bool, wt q c * ind (fun r => !c r) = wt q c - wt q c * ind c := by
    intro c; have := ind_flip hR c
    rw [show ind (fun r => !c r) = 1 - ind c by linarith]; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, sum_wt]; ring

lemma sqrt_bound (δ : ℝ) (hδ0 : 0 < δ) (R : ℕ) (hR : 16 * Real.log (1 / δ) ≤ R) :
    (Real.sqrt 3 / 2) ^ R ≤ δ := by
  have h1 : Real.sqrt 3 / 2 ≤ Real.exp (-1 / 16) := by
    have := Real.add_one_le_exp (-1 / 16)
    have hs : Real.sqrt 3 ≤ 1.875 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  calc (Real.sqrt 3 / 2) ^ R ≤ Real.exp (-1 / 16) ^ R :=
        pow_le_pow_left₀ (by positivity) h1 R
    _ = Real.exp (R * (-1 / 16)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (- Real.log (1 / δ)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

end PMAux.MT

open PMAux.MT in
theorem solution (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q ≤ 1 / 4 →
      ∑ c : Fin (PauliMixedness.Randomized.krawtRepetitions δ) → Bool, (∏ r, if c r then q else 1 - q) *
        (if PauliMixedness.Randomized.krawtRepetitions δ < 2 * (Finset.univ.filter (fun r => c r = true)).card
          then (1 : ℝ) else 0) ≤ δ) ∧
    (3 / 4 ≤ q →
      1 - δ ≤ ∑ c : Fin (PauliMixedness.Randomized.krawtRepetitions δ) → Bool, (∏ r, if c r then q else 1 - q) *
        (if PauliMixedness.Randomized.krawtRepetitions δ < 2 * (Finset.univ.filter (fun r => c r = true)).card
          then (1 : ℝ) else 0)) := by
  set R := PauliMixedness.Randomized.krawtRepetitions δ with hRd
  have hRe : R = 2 * ⌈8 * Real.log (1 / δ)⌉₊ + 1 := by
    rw [hRd]; unfold PauliMixedness.Randomized.krawtRepetitions; rw [if_neg (by linarith)]
  have hodd : Odd R := ⟨_, hRe⟩
  have hL : 16 * Real.log (1 / δ) ≤ R := by
    rw [hRe]; push_cast
    have := Nat.le_ceil (8 * Real.log (1 / δ)); linarith
  have key : ∀ q', 0 ≤ q' → q' ≤ 1 / 4 → ∑ c : Fin R → Bool, wt q' c * ind c ≤ δ :=
    fun q' h0 h1 => (tail_le R q' h0 h1).trans (sqrt_bound δ hδ0 R hL)
  refine ⟨fun hq => key q hq0 hq, fun hq => ?_⟩
  have := flip_sum hodd q
  have h2 := key (1 - q) (by linarith) (by linarith)
  change 1 - δ ≤ ∑ c : Fin R → Bool, wt q c * ind c
  linarith
