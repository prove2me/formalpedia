-- Prove2me | solution 1 for PerishableInventory.two_day_example
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T05:23:56.303195+00:00
-- url     : https://prove2.me/submissions/a476ec63-c326-452c-9db6-f33ec66365ae

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Mathlib.Probability.Independence.Integration
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace TwoDayAux


noncomputable def cst (x y d : ℝ) : ℝ :=
  1 * max 0 (max x y - d) + 50 * max 0 (d - max x y) + 65 * min x (max 0 (x - d))

noncomputable def nxt (x y d : ℝ) : ℝ := min (max 0 (y - x)) (max 0 (max x y - d))

noncomputable def QV (V : ℝ → ℝ) (x y : ℝ) : ℝ :=
  1 / 4 * (cst x y 0 + V (nxt x y 0)) + 1 / 2 * (cst x y 1 + V (nxt x y 1)) +
    1 / 4 * (cst x y 2 + V (nxt x y 2))

noncomputable def phi (x : ℝ) : ℝ := 9 * x + 33 * max 0 (x - 1)

noncomputable def Vb (s x : ℝ) : ℝ := 5 * x + 8 * max 0 (x - s + 1) + 32 * max 0 (x - 1)

noncomputable def rule (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 else 2

lemma nxt_eq (x y d : ℝ) : nxt x y d = max 0 (max x y - max x d) := by
  unfold nxt
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma exp_eq {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) : min x (max 0 (x - d)) = max 0 (x - d) :=
  min_eq_right (max_le hx (by linarith))

lemma mx0 (a : ℝ) : 0 ≤ max 0 a := le_max_left _ _
lemma mx1 (a : ℝ) : a ≤ max 0 a := le_max_right _ _

/-- The Bellman inequality behind `O ≥ 15`, with potential `phi`. -/
lemma bellman (x y : ℝ) (hx : 0 ≤ x) : 15 + phi x ≤ QV phi x y := by
  have e0 := exp_eq hx (le_refl (0 : ℝ))
  have e1 := exp_eq hx (show (0 : ℝ) ≤ 1 by norm_num)
  have e2 := exp_eq hx (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [QV, cst, phi, nxt_eq, e0, e1, e2]
  have hY : x ≤ max x y := le_max_left x y
  generalize max x y = Y at hY ⊢
  have ex0 : max x 0 = x := max_eq_left hx
  rcases max_cases x 1 with ⟨k1, j1⟩ | ⟨k1, j1⟩ <;>
  rcases max_cases x 2 with ⟨k2, j2⟩ | ⟨k2, j2⟩ <;>
  rcases max_cases 0 (x - 1) with ⟨k3, j3⟩ | ⟨k3, j3⟩ <;>
  linarith [mx0 (Y - 0), mx1 (Y - 0), mx0 (0 - Y), mx1 (0 - Y), mx0 (x - 0), mx1 (x - 0),
    mx0 (Y - max x 0), mx1 (Y - max x 0), mx0 (max 0 (Y - max x 0) - 1),
    mx1 (max 0 (Y - max x 0) - 1),
    mx0 (Y - 1), mx1 (Y - 1), mx0 (1 - Y), mx1 (1 - Y), mx0 (x - 1), mx1 (x - 1),
    mx0 (Y - max x 1), mx1 (Y - max x 1), mx0 (max 0 (Y - max x 1) - 1),
    mx1 (max 0 (Y - max x 1) - 1),
    mx0 (Y - 2), mx1 (Y - 2), mx0 (2 - Y), mx1 (2 - Y), mx0 (x - 2), mx1 (x - 2),
    mx0 (Y - max x 2), mx1 (Y - max x 2), mx0 (max 0 (Y - max x 2) - 1),
    mx1 (max 0 (Y - max x 2) - 1)]

/-- Base-stock lower bound `16`, with potential `Vb s`, for `s ≥ 0`. -/
lemma base_lower_pos (s x : ℝ) (hx : 0 ≤ x) (hxs : x ≤ s) :
    16 + Vb s x ≤ QV (Vb s) x s := by
  have e0 := exp_eq hx (le_refl (0 : ℝ))
  have e1 := exp_eq hx (show (0 : ℝ) ≤ 1 by norm_num)
  have e2 := exp_eq hx (show (0 : ℝ) ≤ 2 by norm_num)
  have es : max x s = s := max_eq_right hxs
  simp only [QV, cst, Vb, nxt_eq, e0, e1, e2, es]
  have ex0 : max x 0 = x := max_eq_left hx
  rcases max_cases x 1 with ⟨k1, j1⟩ | ⟨k1, j1⟩ <;>
  rcases max_cases x 2 with ⟨k2, j2⟩ | ⟨k2, j2⟩ <;>
  rcases max_cases 0 (x - 1) with ⟨k3, j3⟩ | ⟨k3, j3⟩ <;>
  rcases max_cases 0 (x - s + 1) with ⟨k4, j4⟩ | ⟨k4, j4⟩ <;>
  linarith [mx0 (s - 0), mx1 (s - 0), mx0 (0 - s), mx1 (0 - s), mx0 (x - 0), mx1 (x - 0),
    mx0 (s - max x 0), mx1 (s - max x 0), mx0 (max 0 (s - max x 0) - s + 1),
    mx1 (max 0 (s - max x 0) - s + 1), mx0 (max 0 (s - max x 0) - 1),
    mx1 (max 0 (s - max x 0) - 1),
    mx0 (s - 1), mx1 (s - 1), mx0 (1 - s), mx1 (1 - s), mx0 (x - 1), mx1 (x - 1),
    mx0 (s - max x 1), mx1 (s - max x 1), mx0 (max 0 (s - max x 1) - s + 1),
    mx1 (max 0 (s - max x 1) - s + 1), mx0 (max 0 (s - max x 1) - 1),
    mx1 (max 0 (s - max x 1) - 1),
    mx0 (s - 2), mx1 (s - 2), mx0 (2 - s), mx1 (2 - s), mx0 (x - 2), mx1 (x - 2),
    mx0 (s - max x 2), mx1 (s - max x 2), mx0 (max 0 (s - max x 2) - s + 1),
    mx1 (max 0 (s - max x 2) - s + 1), mx0 (max 0 (s - max x 2) - 1),
    mx1 (max 0 (s - max x 2) - 1)]

/-- Base-stock lower bound for a negative base stock: the store never holds stock. -/
lemma base_lower_neg (s : ℝ) (hs : s < 0) : 16 + Vb s 0 ≤ QV (Vb s) 0 s := by
  have h1 : max (0 : ℝ) s = 0 := max_eq_left hs.le
  have h2 : max (0 : ℝ) (s - 0) = 0 := max_eq_left (by linarith)
  simp only [QV, cst, nxt, h1, h2]
  norm_num
  linarith

/-- Base-stock exact cost `16` on `[1, 2]`. -/
lemma base_upper (s x : ℝ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hx : 0 ≤ x) (hxs : x ≤ s) :
    QV (Vb s) x s ≤ 16 + Vb s x := by
  have e0 := exp_eq hx (le_refl (0 : ℝ))
  have e1 := exp_eq hx (show (0 : ℝ) ≤ 1 by norm_num)
  have e2 := exp_eq hx (show (0 : ℝ) ≤ 2 by norm_num)
  have es : max x s = s := max_eq_right hxs
  simp only [QV, cst, Vb, nxt_eq, e0, e1, e2, es]
  have ex0 : max x 0 = x := max_eq_left hx
  have ex2 : max x 2 = 2 := max_eq_right (by linarith)
  have hm1 : 1 ≤ max x 1 := le_max_right x 1
  have hm1' : max x 1 ≤ s := max_le hxs hs1
  have t1 : max 0 (s - 0) = s - 0 := max_eq_right (by linarith)
  have t2 : max 0 (0 - s) = 0 := max_eq_left (by linarith)
  have t3 : max 0 (x - 0) = x - 0 := max_eq_right (by linarith)
  have t4 : max 0 (s - max x 0) = s - max x 0 := max_eq_right (by linarith)
  have u1 : max 0 (s - 1) = s - 1 := max_eq_right (by linarith)
  have u2 : max 0 (1 - s) = 0 := max_eq_left (by linarith)
  have u4 : max 0 (s - max x 1) = s - max x 1 := max_eq_right (by linarith)
  have u5 : max 0 (max 0 (s - max x 1) - s + 1) = 0 := max_eq_left (by linarith)
  have u6 : max 0 (max 0 (s - max x 1) - 1) = 0 := max_eq_left (by linarith)
  have w1 : max 0 (s - 2) = 0 := max_eq_left (by linarith)
  have w2 : max 0 (2 - s) = 2 - s := max_eq_right (by linarith)
  have w3 : max 0 (x - 2) = 0 := max_eq_left (by linarith)
  have w4 : max 0 (s - max x 2) = 0 := max_eq_left (by linarith)
  have w5 : max 0 (max 0 (s - max x 2) - s + 1) = 0 := max_eq_left (by linarith)
  have w6 : max 0 (max 0 (s - max x 2) - 1) = 0 := max_eq_left (by linarith)
  rcases le_total x (s - 1) with h1 | h1
  · have t5 : max 0 (max 0 (s - max x 0) - s + 1) = max 0 (s - max x 0) - s + 1 :=
      max_eq_right (by linarith)
    have t6 : max 0 (max 0 (s - max x 0) - 1) = max 0 (s - max x 0) - 1 :=
      max_eq_right (by linarith)
    have v3 : max 0 (x - 1) = 0 := max_eq_left (by linarith)
    have l1 : max 0 (x - s + 1) = 0 := max_eq_left (by linarith)
    have ex1 : max x 1 = 1 := max_eq_right (by linarith)
    linarith
  · rcases le_total x 1 with h2 | h2
    · have t5 : max 0 (max 0 (s - max x 0) - s + 1) = max 0 (s - max x 0) - s + 1 :=
        max_eq_right (by linarith)
      have t6 : max 0 (max 0 (s - max x 0) - 1) = 0 := max_eq_left (by linarith)
      have v3 : max 0 (x - 1) = 0 := max_eq_left (by linarith)
      have l1 : max 0 (x - s + 1) = x - s + 1 := max_eq_right (by linarith)
      have ex1 : max x 1 = 1 := max_eq_right h2
      linarith
    · have t5 : max 0 (max 0 (s - max x 0) - s + 1) = 0 := max_eq_left (by linarith)
      have t6 : max 0 (max 0 (s - max x 0) - 1) = 0 := max_eq_left (by linarith)
      have v3 : max 0 (x - 1) = x - 1 := max_eq_right (by linarith)
      have l1 : max 0 (x - s + 1) = x - s + 1 := max_eq_right (by linarith)
      have ex1 : max x 1 = x := max_eq_left h2
      linarith

lemma policy_zero : QV phi 0 (rule 0) ≤ 15 + phi 0 := by
  simp only [QV, cst, nxt, phi, rule, max_def, min_def]
  norm_num

lemma policy_one : QV phi 1 (rule 1) ≤ 15 + phi 1 := by
  simp only [QV, cst, nxt, phi, rule, max_def, min_def]
  norm_num


/-! ### Facts about the pointwise quantities -/

lemma cst_nonneg {x : ℝ} (hx : 0 ≤ x) (y d : ℝ) : 0 ≤ cst x y d := by
  unfold cst
  have h1 := le_max_left (0 : ℝ) (max x y - d)
  have h2 := le_max_left (0 : ℝ) (d - max x y)
  have h3 : 0 ≤ min x (max 0 (x - d)) := le_min hx (le_max_left _ _)
  linarith

lemma nxt_nonneg (x y d : ℝ) : 0 ≤ nxt x y d := le_min (le_max_left _ _) (le_max_left _ _)

lemma nxt_le_cst {x : ℝ} (hx : 0 ≤ x) (y d : ℝ) : nxt x y d ≤ cst x y d := by
  unfold nxt cst
  have h1 := min_le_right (max 0 (y - x)) (max 0 (max x y - d))
  have h2 := le_max_left (0 : ℝ) (d - max x y)
  have h3 : 0 ≤ min x (max 0 (x - d)) := le_min hx (le_max_left _ _)
  linarith

lemma phi_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi
  have := le_max_left (0 : ℝ) (x - 1)
  linarith

lemma phi_le (x : ℝ) (hx : 0 ≤ x) : phi x ≤ 42 * x := by
  unfold phi
  have : max 0 (x - 1) ≤ x := max_le hx (by linarith)
  linarith

lemma Vb_nonneg (s x : ℝ) (hx : 0 ≤ x) : 0 ≤ Vb s x := by
  unfold Vb
  have := le_max_left (0 : ℝ) (x - s + 1)
  have := le_max_left (0 : ℝ) (x - 1)
  linarith

lemma Vb_le (s x : ℝ) (hx : 0 ≤ x) (hxs : x ≤ max s 0) :
    Vb s x ≤ 45 * max s 0 + 8 * max 0 (1 - s) := by
  unfold Vb
  have h1 : max 0 (x - s + 1) ≤ x + max 0 (1 - s) :=
    max_le (add_nonneg hx (le_max_left _ _)) (by linarith [le_max_right (0 : ℝ) (1 - s)])
  have h2 : max 0 (x - 1) ≤ x := max_le hx (by linarith)
  have h3 := le_max_left (0 : ℝ) (1 - s)
  linarith

lemma cst_meas : Measurable (fun q : (ℝ × ℝ) × ℝ => cst q.1.1 q.1.2 q.2) := by
  unfold cst
  fun_prop

lemma nxt_meas : Measurable (fun q : (ℝ × ℝ) × ℝ => nxt q.1.1 q.1.2 q.2) := by
  unfold nxt
  fun_prop

lemma phi_meas : Measurable phi := by
  unfold phi
  fun_prop

lemma Vb_meas (s : ℝ) : Measurable (Vb s) := by
  unfold Vb
  fun_prop

lemma rule_meas : Measurable rule :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-! ### Two-period FIFO dynamics -/

lemma postOrder_nonneg {m : ℕ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact add_nonneg (hx k) (le_max_left _ _)
  · simp only [postOrder, if_neg hk]
    exact hx k

lemma leftover_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (dd : ℝ) (k : ℕ) :
    0 ≤ leftover v dd k :=
  le_min (hv k) (le_max_left _ _)

lemma preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      exact leftover_nonneg (postOrder_nonneg ih _) _ _
    · simp only [preInv, ageStock, if_neg hk]
      exact le_refl 0

lemma pre_one (d y : ℕ → ℝ) (t : ℕ) {k : ℕ} (hk : 1 ≤ k) : preInv 2 d y t k = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [preInv, ageStock]
    rw [if_neg (by omega)]

lemma post_zero (d y : ℕ → ℝ) (t : ℕ) : postInv 2 d y t 0 = preInv 2 d y t 0 := by
  simp [postInv, postOrder]

lemma post_one (d y : ℕ → ℝ) (t : ℕ) :
    postInv 2 d y t 1 = max 0 (y t - preInv 2 d y t 0) := by
  simp only [postInv, postOrder, Finset.sum_range_succ, Finset.sum_range_zero,
    pre_one d y t le_rfl, zero_add, add_zero]
  rw [if_pos (by norm_num)]

lemma stock_two (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder 2 d y t = max (preInv 2 d y t 0) (y t) := by
  rw [stockAfterOrder, Finset.sum_range_succ, Finset.sum_range_one, post_zero, post_one]
  rcases le_total (y t) (preInv 2 d y t 0) with h | h
  · rw [max_eq_left (by linarith), max_eq_left h]; ring
  · rw [max_eq_right (by linarith), max_eq_right h]; ring

lemma expiry_two (d y : ℕ → ℝ) (t : ℕ) :
    expiry 2 d y t = min (preInv 2 d y t 0) (max 0 (preInv 2 d y t 0 - d t)) := by
  simp only [expiry, leftover, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, post_zero]

lemma next_two (d y : ℕ → ℝ) (t : ℕ) :
    preInv 2 d y (t + 1) 0 = nxt (preInv 2 d y t 0) (y t) (d t) := by
  have h1 : preInv 2 d y (t + 1) 0 = leftover (postInv 2 d y t) (d t) 1 := by
    show ageStock 2 (postOrder 2 (preInv 2 d y t) (y t)) (d t) 0 = _
    rw [ageStock, if_pos (by norm_num)]
    rfl
  rw [h1, leftover, post_one]
  have h2 : ∑ j ∈ Finset.range (1 + 1), postInv 2 d y t j = stockAfterOrder 2 d y t := rfl
  rw [h2, stock_two]
  rfl

lemma cost_two (d y : ℕ → ℝ) (t : ℕ) :
    periodCost 2 1 50 65 d y t = cst (preInv 2 d y t 0) (y t) (d t) := by
  rw [periodCost, stock_two, expiry_two]
  rfl

/-! ### Measurability and independence -/

lemma meas_postOrder {Ω : Type*} {M : MeasurableSpace Ω} (m : ℕ) {X : Ω → ℕ → ℝ} {r : Ω → ℝ}
    (hX : ∀ j, Measurable[M] (fun ω => X ω j)) (hr : Measurable[M] r) (k : ℕ) :
    Measurable[M] (fun ω => postOrder m (X ω) (r ω) k) := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact (hX k).add (measurable_const.max
      (hr.sub (Finset.measurable_sum (Finset.range m) (fun j _ => hX j))))
  · simp only [postOrder, if_neg hk]
    exact hX k

lemma meas_leftover {Ω : Type*} {M : MeasurableSpace Ω} {V : Ω → ℕ → ℝ} {D : Ω → ℝ}
    (hV : ∀ j, Measurable[M] (fun ω => V ω j)) (hD : Measurable[M] D) (k : ℕ) :
    Measurable[M] (fun ω => leftover (V ω) (D ω) k) := by
  simp only [leftover]
  exact (hV k).min (measurable_const.max
    ((Finset.measurable_sum (Finset.range (k + 1)) (fun j _ => hV j)).sub hD))

lemma meas_preInv {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) :
    ∀ t k, Measurable[S.𝓕 t]
      (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t k) := by
  intro t
  induction t with
  | zero =>
    intro k
    simp only [preInv]
    exact measurable_const
  | succ t ih =>
    intro k
    have hle : S.𝓕 t ≤ S.𝓕 (t + 1) := S.𝓕.mono (Nat.le_succ t)
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      have hX : ∀ i, Measurable[S.𝓕 (t + 1)]
          (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t i) :=
        fun i => (ih i).mono hle le_rfl
      have hy : Measurable[S.𝓕 (t + 1)] (fun ω => π.y t ω) := (π.adapted t).mono hle le_rfl
      have hV : ∀ j, Measurable[S.𝓕 (t + 1)] (fun ω =>
          postOrder m (preInv m (fun j => S.D j ω) (fun j => π.y j ω) t) (π.y t ω) j) :=
        fun j => meas_postOrder m hX hy j
      exact meas_leftover hV (S.meas t) (k + 1)
    · simp only [preInv, ageStock, if_neg hk]
      exact measurable_const

lemma demand_meas {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) : Measurable (S.D k) :=
  (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl

lemma lintegral_indep2 {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → β} {X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X)
    (hind : IndepFun Y X P) (G : β × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G (Y ω, X ω) ∂P = ∫⁻ ω, (∫⁻ x, G (Y ω, x) ∂(P.map X)) ∂P := by
  have hlaw : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← lintegral_map hG (hY.prodMk hX), hlaw, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' (ν := P.map X) hG) hY]

/-! ### The demand law -/

noncomputable abbrev mu3 : Measure ℝ :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (2 : ℝ)

lemma q4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

lemma q2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

lemma lint_mu3 (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂mu3 = 1 / 4 * f 0 + 1 / 2 * f 1 + 1 / 4 * f 2 := by
  simp only [mu3, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma lint3 (g : ℝ → ℝ) (h0 : 0 ≤ g 0) (h1 : 0 ≤ g 1) (h2 : 0 ≤ g 2) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂mu3 = ENNReal.ofReal (1 / 4 * g 0 + 1 / 2 * g 1 + 1 / 4 * g 2) := by
  have a0 : 0 ≤ 1 / 4 * g 0 := mul_nonneg (by norm_num) h0
  have a1 : 0 ≤ 1 / 2 * g 1 := mul_nonneg (by norm_num) h1
  have a2 : 0 ≤ 1 / 4 * g 2 := mul_nonneg (by norm_num) h2
  rw [lint_mu3, ENNReal.ofReal_add (add_nonneg a0 a1) a2, ENNReal.ofReal_add a0 a1,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ← q4, ← q2]

instance mu3_prob : IsProbabilityMeasure mu3 := by
  constructor
  simp only [mu3, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [q4, q2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma demand_ae3 (S : DemandEnv mu3) :
    ∀ᵐ ω ∂S.P, ∀ k, S.D k ω = 0 ∨ S.D k ω = 1 ∨ S.D k ω = 2 := by
  rw [ae_all_iff]
  intro k
  have hA : MeasurableSet ({0, 1, 2} : Set ℝ)ᶜ := (Set.toFinite _).measurableSet.compl
  have h0 : S.P (S.D k ⁻¹' ({0, 1, 2} : Set ℝ)ᶜ) = 0 := by
    rw [← Measure.map_apply (demand_meas S k) hA, S.law k]
    simp [mu3, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hA]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simpa using hω

/-! ### One step of the dynamics in expectation -/

/-- Old stock at the start of period `t`. -/
noncomputable def Xs {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (t : ℕ) (ω : S.Ω) : ℝ :=
  preInv 2 (fun k => S.D k ω) (fun k => π.y k ω) t 0

/-- Expected cost of period `t`. -/
noncomputable def aC {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (periodCost 2 1 50 65 (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P

/-- Expected potential at the start of period `t`. -/
noncomputable def Ph {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (V : ℝ → ℝ) (t : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (V (Xs π t ω)) ∂S.P

noncomputable def Gf (V : ℝ → ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cst q.1.1 q.1.2 q.2 + V (nxt q.1.1 q.1.2 q.2))

lemma Gf_meas (V : ℝ → ℝ) (hV : Measurable V) : Measurable (Gf V) :=
  ENNReal.measurable_ofReal.comp (cst_meas.add (hV.comp nxt_meas))

lemma lint_Gf (V : ℝ → ℝ) (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    ∫⁻ d, Gf V ((x, y), d) ∂mu3 = ENNReal.ofReal (QV V x y) := by
  have hg : ∀ d, 0 ≤ cst x y d + V (nxt x y d) := fun d =>
    add_nonneg (cst_nonneg hx y d) (hV0 _ (nxt_nonneg x y d))
  exact lint3 (fun d => cst x y d + V (nxt x y d)) (hg 0) (hg 1) (hg 2)

lemma Xs_meas {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (t : ℕ) :
    Measurable[S.𝓕 t] (Xs π t) :=
  meas_preInv S π 2 t 0

lemma Xs_nonneg {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (t : ℕ) (ω : S.Ω) :
    0 ≤ Xs π t ω :=
  preInv_nonneg 2 _ _ t 0

lemma cost_meas {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (t : ℕ) :
    Measurable (fun ω => ENNReal.ofReal
      (periodCost 2 1 50 65 (fun k => S.D k ω) (fun k => π.y k ω) t)) := by
  have e : (fun ω => ENNReal.ofReal
      (periodCost 2 1 50 65 (fun k => S.D k ω) (fun k => π.y k ω) t)) =
      fun ω => ENNReal.ofReal (cst (Xs π t ω) (π.y t ω) (S.D t ω)) := by
    funext ω
    rw [cost_two]
    rfl
  rw [e]
  have hX : Measurable (Xs π t) := (Xs_meas S π t).mono (S.𝓕.le t) le_rfl
  have hy : Measurable (π.y t) := (π.adapted t).mono (S.𝓕.le t) le_rfl
  exact ENNReal.measurable_ofReal.comp (cst_meas.comp ((hX.prodMk hy).prodMk (demand_meas S t)))

lemma step (S : DemandEnv mu3) (π : Policy S) (V : ℝ → ℝ) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (t : ℕ) :
    aC π t + Ph π V (t + 1) = ∫⁻ ω, ENNReal.ofReal (QV V (Xs π t ω) (π.y t ω)) ∂S.P := by
  have hXm : Measurable (Xs π t) := (Xs_meas S π t).mono (S.𝓕.le t) le_rfl
  have hym : Measurable (π.y t) := (π.adapted t).mono (S.𝓕.le t) le_rfl
  have hpair : Measurable[S.𝓕 t] (fun ω => (Xs π t ω, π.y t ω)) :=
    (Xs_meas S π t).prodMk (π.adapted t)
  have hind : IndepFun (fun ω => (Xs π t ω, π.y t ω)) (S.D t) S.P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (S.indep t).symm hpair.comap_le
  have h1 : aC π t = ∫⁻ ω, ENNReal.ofReal (cst (Xs π t ω) (π.y t ω) (S.D t ω)) ∂S.P := by
    unfold aC
    congr 1
    funext ω
    rw [cost_two]
    rfl
  have h2 : Ph π V (t + 1) =
      ∫⁻ ω, ENNReal.ofReal (V (nxt (Xs π t ω) (π.y t ω) (S.D t ω))) ∂S.P := by
    unfold Ph
    congr 1
    funext ω
    rw [Xs, next_two]
    rfl
  have hcm : Measurable (fun ω => ENNReal.ofReal (cst (Xs π t ω) (π.y t ω) (S.D t ω))) :=
    ENNReal.measurable_ofReal.comp (cst_meas.comp ((hXm.prodMk hym).prodMk (demand_meas S t)))
  rw [h1, h2, ← lintegral_add_left hcm]
  have h3 : ∀ ω, ENNReal.ofReal (cst (Xs π t ω) (π.y t ω) (S.D t ω)) +
      ENNReal.ofReal (V (nxt (Xs π t ω) (π.y t ω) (S.D t ω))) =
      Gf V ((Xs π t ω, π.y t ω), S.D t ω) := by
    intro ω
    rw [Gf, ENNReal.ofReal_add (cst_nonneg (Xs_nonneg π t ω) _ _)
      (hV0 _ (nxt_nonneg _ _ _))]
  simp_rw [h3]
  rw [lintegral_indep2 (hXm.prodMk hym) (demand_meas S t) hind (Gf V) (Gf_meas V hVm), S.law t]
  congr 1
  funext ω
  exact lint_Gf V hV0 (Xs_nonneg π t ω) _

lemma const_add_Ph (S : DemandEnv mu3) (π : Policy S) (V : ℝ → ℝ) (hVm : Measurable V)
    (κ : ℝ≥0∞) (t : ℕ) :
    ∫⁻ ω, (κ + ENNReal.ofReal (V (Xs π t ω))) ∂S.P = κ + Ph π V t := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

lemma rel_ge (S : DemandEnv mu3) (π : Policy S) (V : ℝ → ℝ) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (κ : ℝ) (hκ : 0 ≤ κ) (t : ℕ)
    (h : ∀ ω, κ + V (Xs π t ω) ≤ QV V (Xs π t ω) (π.y t ω)) :
    ENNReal.ofReal κ + Ph π V t ≤ aC π t + Ph π V (t + 1) := by
  rw [step S π V hVm hV0 t, ← const_add_Ph S π V hVm]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← ENNReal.ofReal_add hκ (hV0 _ (Xs_nonneg π t ω))]
  exact ENNReal.ofReal_le_ofReal (h ω)

lemma rel_le (S : DemandEnv mu3) (π : Policy S) (V : ℝ → ℝ) (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (κ : ℝ) (hκ : 0 ≤ κ) (t : ℕ)
    (h : ∀ᵐ ω ∂S.P, QV V (Xs π t ω) (π.y t ω) ≤ κ + V (Xs π t ω)) :
    aC π t + Ph π V (t + 1) ≤ ENNReal.ofReal κ + Ph π V t := by
  rw [step S π V hVm hV0 t, ← const_add_Ph S π V hVm]
  apply lintegral_mono_ae
  filter_upwards [h] with ω hω
  rw [← ENNReal.ofReal_add hκ (hV0 _ (Xs_nonneg π t ω))]
  exact ENNReal.ofReal_le_ofReal hω

/-! ### Telescoping and long-run averages -/

lemma tele_ge (a Φ : ℕ → ℝ≥0∞) (κ : ℝ≥0∞) (h : ∀ t, κ + Φ t ≤ a t + Φ (t + 1)) :
    ∀ n : ℕ, κ * n + Φ 0 ≤ (∑ t ∈ Finset.range n, a t) + Φ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc κ * ((n + 1 : ℕ) : ℝ≥0∞) + Φ 0 = (κ * n + Φ 0) + κ := by push_cast; ring
      _ ≤ ((∑ t ∈ Finset.range n, a t) + Φ n) + κ := by gcongr
      _ = (∑ t ∈ Finset.range n, a t) + (κ + Φ n) := by ring
      _ ≤ (∑ t ∈ Finset.range n, a t) + (a n + Φ (n + 1)) := add_le_add le_rfl (h n)
      _ = (∑ t ∈ Finset.range (n + 1), a t) + Φ (n + 1) := by
        rw [Finset.sum_range_succ]; ring

lemma tele_le (a Φ : ℕ → ℝ≥0∞) (κ : ℝ≥0∞) (h : ∀ t, a t + Φ (t + 1) ≤ κ + Φ t) :
    ∀ n : ℕ, (∑ t ∈ Finset.range n, a t) + Φ n ≤ κ * n + Φ 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc (∑ t ∈ Finset.range (n + 1), a t) + Φ (n + 1)
        = (∑ t ∈ Finset.range n, a t) + (a n + Φ (n + 1)) := by
          rw [Finset.sum_range_succ]; ring
      _ ≤ (∑ t ∈ Finset.range n, a t) + (κ + Φ n) := add_le_add le_rfl (h n)
      _ = ((∑ t ∈ Finset.range n, a t) + Φ n) + κ := by ring
      _ ≤ (κ * n + Φ 0) + κ := by gcongr
      _ = κ * ((n + 1 : ℕ) : ℝ≥0∞) + Φ 0 := by push_cast; ring

lemma grow_bound (a Φ : ℕ → ℝ≥0∞)
    (h1 : ∀ n : ℕ, 15 * (n : ℝ≥0∞) ≤ (∑ t ∈ Finset.range n, a t) + Φ n)
    (h2 : ∀ n, Φ (n + 1) ≤ 42 * a n) :
    ∀ n : ℕ, 15 * (n : ℝ≥0∞) ≤ (∑ t ∈ Finset.range n, a t) + 630 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : 15 * ((n + 1 : ℕ) : ℝ≥0∞) ≤ (∑ t ∈ Finset.range n, a t) + 43 * a n := by
      calc 15 * ((n + 1 : ℕ) : ℝ≥0∞) ≤ (∑ t ∈ Finset.range (n + 1), a t) + Φ (n + 1) :=
            h1 (n + 1)
        _ ≤ (∑ t ∈ Finset.range (n + 1), a t) + 42 * a n := by gcongr; exact h2 n
        _ = (∑ t ∈ Finset.range n, a t) + 43 * a n := by
          rw [Finset.sum_range_succ]; ring
    have key : 43 * (15 * ((n + 1 : ℕ) : ℝ≥0∞)) ≤
        43 * ((∑ t ∈ Finset.range (n + 1), a t) + 630) := by
      calc 43 * (15 * ((n + 1 : ℕ) : ℝ≥0∞))
          = 15 * ((n + 1 : ℕ) : ℝ≥0∞) + 42 * (15 * (n : ℝ≥0∞)) + 630 := by push_cast; ring
        _ ≤ ((∑ t ∈ Finset.range n, a t) + 43 * a n) +
              42 * ((∑ t ∈ Finset.range n, a t) + 630) + 630 := by gcongr
        _ = 43 * ((∑ t ∈ Finset.range (n + 1), a t) + 630) := by
          rw [Finset.sum_range_succ]; ring
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 key

lemma limsup_le_of_sum (A : ℕ → ℝ≥0∞) (κ : ℝ≥0∞) (h : ∀ n : ℕ, A n ≤ κ * n) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop ≤ κ := by
  refine limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : A 0 = 0 := le_antisymm (by simpa using h 0) zero_le
    simp [this]
  · have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    calc (n : ℝ≥0∞)⁻¹ * A n ≤ (n : ℝ≥0∞)⁻¹ * (κ * n) := by gcongr; exact h n
      _ = κ := by
        rw [mul_comm κ, ← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n),
          one_mul]

lemma le_limsup_of_sum (A : ℕ → ℝ≥0∞) (κ K : ℝ≥0∞) (hK : K ≠ ⊤)
    (h : ∀ n : ℕ, κ * n ≤ A n + K) :
    κ ≤ limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hK hε')
  rw [← tsub_le_iff_right]
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine (Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩).frequently
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [tsub_le_iff_right]
  have e1 : κ = (n : ℝ≥0∞)⁻¹ * (κ * n) := by
    rw [mul_comm κ, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  have e2 : (n : ℝ≥0∞)⁻¹ * K ≤ ε := by
    rw [ENNReal.inv_mul_le_iff hn0 hnt]
    have hlt : K / ε < n := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega))
    exact (ENNReal.div_le_iff_le_mul (Or.inl hε') (Or.inl ENNReal.coe_ne_top)).1 hlt.le
  calc κ = (n : ℝ≥0∞)⁻¹ * (κ * n) := e1
    _ ≤ (n : ℝ≥0∞)⁻¹ * (A n + K) := by gcongr; exact h n
    _ = (n : ℝ≥0∞)⁻¹ * A n + (n : ℝ≥0∞)⁻¹ * K := mul_add _ _ _
    _ ≤ (n : ℝ≥0∞)⁻¹ * A n + ε := by gcongr

lemma avg_eq {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) :
    avgCost S 2 1 50 65 π.y =
      limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n, aC π t) atTop := by
  unfold avgCost aC
  congr 1
  funext n
  rw [lintegral_finsetSum _ (fun t _ => cost_meas S π t)]

/-! ### Every policy costs at least 15 -/

lemma Ph_zero {μ : Measure ℝ} {S : DemandEnv μ} [IsProbabilityMeasure S.P] (π : Policy S)
    (V : ℝ → ℝ) : Ph π V 0 = ENNReal.ofReal (V 0) := by
  unfold Ph Xs
  simp only [preInv]
  rw [lintegral_const, measure_univ, mul_one]

lemma opt_lower (S : DemandEnv mu3) (π : Policy S) : 15 ≤ avgCost S 2 1 50 65 π.y := by
  have hrel : ∀ t, ENNReal.ofReal 15 + Ph π phi t ≤ aC π t + Ph π phi (t + 1) := fun t =>
    rel_ge S π phi phi_meas phi_nonneg 15 (by norm_num) t
      (fun ω => bellman _ _ (Xs_nonneg π t ω))
  have h1 := tele_ge _ _ _ hrel
  have hP0 : Ph π phi 0 = 0 := by
    rw [Ph_zero]
    simp [phi]
  have h2 : ∀ n, Ph π phi (n + 1) ≤ 42 * aC π n := by
    intro n
    unfold Ph aC
    rw [← lintegral_const_mul _ (cost_meas S π n)]
    apply lintegral_mono
    intro ω
    dsimp only
    have hX := Xs_nonneg π n ω
    have e : Xs π (n + 1) ω = nxt (Xs π n ω) (π.y n ω) (S.D n ω) := by
      rw [Xs, next_two]
      rfl
    have e2 : periodCost 2 1 50 65 (fun k => S.D k ω) (fun k => π.y k ω) n =
        cst (Xs π n ω) (π.y n ω) (S.D n ω) := by
      rw [cost_two]
      rfl
    rw [e, e2]
    have hle : phi (nxt (Xs π n ω) (π.y n ω) (S.D n ω)) ≤
        42 * cst (Xs π n ω) (π.y n ω) (S.D n ω) :=
      (phi_le _ (nxt_nonneg _ _ _)).trans (by linarith [nxt_le_cst hX (π.y n ω) (S.D n ω)])
    calc ENNReal.ofReal (phi (nxt (Xs π n ω) (π.y n ω) (S.D n ω)))
        ≤ ENNReal.ofReal (42 * cst (Xs π n ω) (π.y n ω) (S.D n ω)) :=
          ENNReal.ofReal_le_ofReal hle
      _ = 42 * ENNReal.ofReal (cst (Xs π n ω) (π.y n ω) (S.D n ω)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp
  have h1' : ∀ n : ℕ, 15 * (n : ℝ≥0∞) ≤ (∑ t ∈ Finset.range n, aC π t) + Ph π phi n := by
    intro n
    have := h1 n
    rw [hP0, add_zero, show ENNReal.ofReal 15 = 15 by simp] at this
    exact this
  have h3 := grow_bound (aC π) (Ph π phi) h1' h2
  rw [avg_eq]
  exact le_limsup_of_sum _ 15 630 (by norm_num) h3

/-! ### Base-stock policies -/

/-- The policy that always orders up to `s`. -/
def bsPolicy {μ : Measure ℝ} (S : DemandEnv μ) (s : ℝ) : Policy S :=
  ⟨fun _ _ => s, fun _ => measurable_const⟩

lemma bs_state (d : ℕ → ℝ) (s : ℝ) : ∀ t, preInv 2 d (fun _ => s) t 0 ≤ max s 0 := by
  intro t
  induction t with
  | zero => exact le_max_right s 0
  | succ t ih =>
    rw [next_two]
    have hX := preInv_nonneg 2 d (fun _ => s) t 0
    show min (max 0 (s - preInv 2 d (fun _ => s) t 0))
      (max 0 (max (preInv 2 d (fun _ => s) t 0) s - d t)) ≤ max s 0
    refine le_trans (min_le_left _ _) (max_le (le_max_right _ _) ?_)
    linarith [le_max_left s 0]

lemma base_ge (S : DemandEnv mu3) (s : ℝ) : 16 ≤ avgCost S 2 1 50 65 (fun _ _ => s) := by
  have hrel : ∀ t, ENNReal.ofReal 16 + Ph (bsPolicy S s) (Vb s) t ≤
      aC (bsPolicy S s) t + Ph (bsPolicy S s) (Vb s) (t + 1) := by
    intro t
    refine rel_ge S (bsPolicy S s) (Vb s) (Vb_meas s) (Vb_nonneg s) 16 (by norm_num) t
      (fun ω => ?_)
    have hX0 := Xs_nonneg (bsPolicy S s) t ω
    have hXs : Xs (bsPolicy S s) t ω ≤ max s 0 := bs_state (fun k => S.D k ω) s t
    show 16 + Vb s (Xs (bsPolicy S s) t ω) ≤ QV (Vb s) (Xs (bsPolicy S s) t ω) s
    rcases le_or_gt 0 s with hs | hs
    · exact base_lower_pos s _ hX0 (by rwa [max_eq_left hs] at hXs)
    · have hX : Xs (bsPolicy S s) t ω = 0 :=
        le_antisymm (by rwa [max_eq_right hs.le] at hXs) hX0
      rw [hX]
      exact base_lower_neg s hs
  have h1 := tele_ge _ _ _ hrel
  have hK : ∀ n, Ph (bsPolicy S s) (Vb s) n ≤ ENNReal.ofReal (45 * max s 0 + 8 * max 0 (1 - s)) := by
    intro n
    unfold Ph
    calc ∫⁻ ω, ENNReal.ofReal (Vb s (Xs (bsPolicy S s) n ω)) ∂S.P
        ≤ ∫⁻ _ω, ENNReal.ofReal (45 * max s 0 + 8 * max 0 (1 - s)) ∂S.P := by
          apply lintegral_mono
          intro ω
          exact ENNReal.ofReal_le_ofReal (Vb_le s _ (Xs_nonneg _ n ω)
            (bs_state (fun k => S.D k ω) s n))
      _ = ENNReal.ofReal (45 * max s 0 + 8 * max 0 (1 - s)) := by
          rw [lintegral_const, measure_univ, mul_one]
  show (16 : ℝ≥0∞) ≤ avgCost S 2 1 50 65 (bsPolicy S s).y
  rw [avg_eq]
  refine le_limsup_of_sum _ 16 (ENNReal.ofReal (45 * max s 0 + 8 * max 0 (1 - s)))
    ENNReal.ofReal_ne_top (fun n => ?_)
  calc (16 : ℝ≥0∞) * n ≤ ENNReal.ofReal 16 * n + Ph (bsPolicy S s) (Vb s) 0 := by
        rw [show ENNReal.ofReal 16 = 16 by simp]
        exact le_self_add
    _ ≤ (∑ t ∈ Finset.range n, aC (bsPolicy S s) t) + Ph (bsPolicy S s) (Vb s) n := h1 n
    _ ≤ (∑ t ∈ Finset.range n, aC (bsPolicy S s) t) +
          ENNReal.ofReal (45 * max s 0 + 8 * max 0 (1 - s)) := by gcongr; exact hK n

lemma base_le (S : DemandEnv mu3) (s : ℝ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    avgCost S 2 1 50 65 (fun _ _ => s) ≤ 16 := by
  have hrel : ∀ t, aC (bsPolicy S s) t + Ph (bsPolicy S s) (Vb s) (t + 1) ≤
      ENNReal.ofReal 16 + Ph (bsPolicy S s) (Vb s) t := by
    intro t
    refine rel_le S (bsPolicy S s) (Vb s) (Vb_meas s) (Vb_nonneg s) 16 (by norm_num) t
      (ae_of_all _ fun ω => ?_)
    have hX0 := Xs_nonneg (bsPolicy S s) t ω
    have hXs : Xs (bsPolicy S s) t ω ≤ max s 0 := bs_state (fun k => S.D k ω) s t
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ s)] at hXs
    show QV (Vb s) (Xs (bsPolicy S s) t ω) s ≤ 16 + Vb s (Xs (bsPolicy S s) t ω)
    exact base_upper s _ hs1 hs2 hX0 hXs
  have h1 := tele_le _ _ _ hrel
  have hP0 : Ph (bsPolicy S s) (Vb s) 0 = 0 := by
    rw [Ph_zero]
    have : Vb s 0 = 0 := by
      unfold Vb
      rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
      ring
    simp [this]
  show avgCost S 2 1 50 65 (bsPolicy S s).y ≤ 16
  rw [avg_eq]
  refine limsup_le_of_sum _ 16 (fun n => ?_)
  calc (∑ t ∈ Finset.range n, aC (bsPolicy S s) t)
      ≤ (∑ t ∈ Finset.range n, aC (bsPolicy S s) t) + Ph (bsPolicy S s) (Vb s) n := le_self_add
    _ ≤ ENNReal.ofReal 16 * n + Ph (bsPolicy S s) (Vb s) 0 := h1 n
    _ = 16 * n := by rw [hP0, add_zero, show ENNReal.ofReal 16 = 16 by simp]

/-! ### The one-unit order -/

noncomputable def stt (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => nxt (stt d t) (rule (stt d t)) (d t)

lemma stt_meas {μ : Measure ℝ} (S : DemandEnv μ) :
    ∀ t, Measurable[S.𝓕 t] (fun ω => stt (fun k => S.D k ω) t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hle : S.𝓕 t ≤ S.𝓕 (t + 1) := S.𝓕.mono (Nat.le_succ t)
    have h1 : Measurable[S.𝓕 (t + 1)] (fun ω => stt (fun k => S.D k ω) t) := ih.mono hle le_rfl
    show Measurable[S.𝓕 (t + 1)] (fun ω => nxt (stt (fun k => S.D k ω) t)
      (rule (stt (fun k => S.D k ω) t)) (S.D t ω))
    exact nxt_meas.comp ((h1.prodMk (rule_meas.comp h1)).prodMk (S.meas t))

/-- Order one unit each period: target `1` with no carried stock and `2` otherwise. -/
noncomputable def ordPolicy {μ : Measure ℝ} (S : DemandEnv μ) : Policy S where
  y t ω := rule (stt (fun k => S.D k ω) t)
  adapted t := rule_meas.comp (stt_meas S t)

lemma pre_stt (d : ℕ → ℝ) : ∀ t, preInv 2 d (fun k => rule (stt d k)) t 0 = stt d t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next_two, ih]
    rfl

lemma stt_vals (d : ℕ → ℝ) (hd : ∀ k, d k = 0 ∨ d k = 1 ∨ d k = 2) :
    ∀ t, stt d t = 0 ∨ stt d t = 1 := by
  intro t
  induction t with
  | zero => left; rfl
  | succ t ih =>
    show nxt (stt d t) (rule (stt d t)) (d t) = 0 ∨ nxt (stt d t) (rule (stt d t)) (d t) = 1
    rcases ih with h | h <;> rcases hd t with h' | h' | h' <;>
      · rw [h, h']
        simp only [nxt, rule, max_def, min_def]
        norm_num

lemma ord_le (S : DemandEnv mu3) : avgCost S 2 1 50 65 (ordPolicy S).y ≤ 15 := by
  have hrel : ∀ t, aC (ordPolicy S) t + Ph (ordPolicy S) phi (t + 1) ≤
      ENNReal.ofReal 15 + Ph (ordPolicy S) phi t := by
    intro t
    refine rel_le S (ordPolicy S) phi phi_meas phi_nonneg 15 (by norm_num) t ?_
    filter_upwards [demand_ae3 S] with ω hω
    have hX : Xs (ordPolicy S) t ω = stt (fun k => S.D k ω) t := pre_stt _ t
    have hy : (ordPolicy S).y t ω = rule (stt (fun k => S.D k ω) t) := rfl
    rw [hX, hy]
    rcases stt_vals _ hω t with h | h <;> rw [h]
    · exact policy_zero
    · exact policy_one
  have h1 := tele_le _ _ _ hrel
  have hP0 : Ph (ordPolicy S) phi 0 = 0 := by
    rw [Ph_zero]
    simp [phi]
  rw [avg_eq]
  refine limsup_le_of_sum _ 15 (fun n => ?_)
  calc (∑ t ∈ Finset.range n, aC (ordPolicy S) t)
      ≤ (∑ t ∈ Finset.range n, aC (ordPolicy S) t) + Ph (ordPolicy S) phi n := le_self_add
    _ ≤ ENNReal.ofReal 15 * n + Ph (ordPolicy S) phi 0 := h1 n
    _ = 15 * n := by rw [hP0, add_zero, show ENNReal.ofReal 15 = 15 by simp]

/-! ### The newsvendor cost -/

lemma mu3_apply (A : Set ℝ) (hA : MeasurableSet A) :
    (mu3 A).toReal = 1 / 4 * A.indicator 1 0 + 1 / 2 * A.indicator 1 1 +
      1 / 4 * A.indicator 1 2 := by
  have hnn : ∀ x, 0 ≤ A.indicator (1 : ℝ → ℝ) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one)
  have h : mu3 A = ∫⁻ x, ENNReal.ofReal (A.indicator (1 : ℝ → ℝ) x) ∂mu3 := by
    rw [← lintegral_indicator_one hA]
    congr 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h, lint3 _ (hnn 0) (hnn 1) (hnn 2), ENNReal.toReal_ofReal]
  have := hnn 0
  have := hnn 1
  have := hnn 2
  positivity

lemma nv_target : nvTarget mu3 1 50 = 2 := by
  have hset : {y : ℝ | 0 ≤ y ∧ 50 / (50 + 1) ≤ (mu3 (Set.Iic y)).toReal} = Set.Ici 2 := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [mu3_apply _ measurableSet_Iic]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    constructor
    · rintro ⟨hy0, hy⟩
      by_contra hlt
      rw [not_le] at hlt
      rw [if_neg (show ¬ (2 : ℝ) ≤ y by linarith)] at hy
      split_ifs at hy <;> norm_num at hy
    · intro hy
      refine ⟨by linarith, ?_⟩
      rw [if_pos (by linarith), if_pos (by linarith), if_pos hy]
      norm_num
  unfold nvTarget
  rw [hset, csInf_Ici]

lemma nv_part : nvCost mu3 1 50 = 1 := by
  unfold nvCost mismatch
  rw [nv_target]
  have hf : Measurable (fun x : ℝ => 1 * max 0 (2 - x) + 50 * max 0 (x - 2)) := by fun_prop
  have hnn : ∀ x : ℝ, 0 ≤ 1 * max 0 (2 - x) + 50 * max 0 (x - 2) := fun x => by
    have := le_max_left (0 : ℝ) (2 - x)
    have := le_max_left (0 : ℝ) (x - 2)
    linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hf.aestronglyMeasurable,
    lint3 _ (hnn 0) (hnn 1) (hnn 2), ENNReal.toReal_ofReal (by
      have := hnn 0; have := hnn 1; have := hnn 2; positivity)]
  simp only [max_def]
  norm_num

lemma omega_nonempty {μ : Measure ℝ} (S : DemandEnv μ) : Nonempty S.Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : S.P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.2 h]
  rw [measure_univ] at h1
  exact one_ne_zero h1

end TwoDayAux

open TwoDayAux in
theorem solution (μ : Measure ℝ)
    (hμ : μ = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 2) :
    nvCost μ 1 50 = 1 ∧
      (∀ (S : DemandEnv μ) (s : ℝ), s ∈ Set.Icc (1 : ℝ) 2 →
        avgCost S 2 1 50 65 (fun _ _ => s) = 16) ∧
      menuCost μ 2 1 50 65 1 = 16 ∧
      optCost μ 2 1 50 65 = 15 ∧
      menuCost μ 2 1 50 65 2 = 15 ∧
      ∃ (S : DemandEnv μ) (π : Policy S), (∀ t ω, π.y t ω = 1 ∨ π.y t ω = 2) ∧
        avgCost S 2 1 50 65 π.y = 15 := by
  subst hμ
  obtain ⟨S0⟩ := demandEnv_nonempty mu3
  have hord : avgCost S0 2 1 50 65 (ordPolicy S0).y = 15 :=
    le_antisymm (ord_le S0) (opt_lower S0 _)
  have hvals : ∀ t ω, (ordPolicy S0).y t ω = 1 ∨ (ordPolicy S0).y t ω = 2 := by
    intro t ω
    show rule _ = 1 ∨ rule _ = 2
    unfold rule
    split_ifs
    · left; rfl
    · right; rfl
  have hopt : optCost mu3 2 1 50 65 = 15 := by
    apply le_antisymm
    · exact (iInf₂_le S0 (ordPolicy S0)).trans hord.le
    · exact le_iInf₂ fun S π => opt_lower S π
  refine ⟨nv_part, fun S s hs => le_antisymm (base_le S s hs.1 hs.2) (base_ge S s), ?_, hopt,
    ?_, S0, ordPolicy S0, hvals, hord⟩
  · apply le_antisymm
    · refine iInf_le_of_le S0 (iInf_le_of_le {1} (iInf_le_of_le (by simp)
        (iInf_le_of_le (bsPolicy S0 1) (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self 1)
          ?_))))
      exact base_le S0 1 le_rfl (by norm_num)
    · refine le_iInf fun S => le_iInf fun T => le_iInf fun hT => le_iInf fun π =>
        le_iInf fun hπ => ?_
      obtain ⟨ω0⟩ := omega_nonempty S
      have hall : ∀ t ω, π.y t ω = π.y 0 ω0 := fun t ω =>
        Finset.card_le_one.1 hT _ (hπ t ω) _ (hπ 0 ω0)
      have hy : π.y = fun _ _ => π.y 0 ω0 := funext fun t => funext fun ω => hall t ω
      rw [hy]
      exact base_ge S _
  · apply le_antisymm
    · refine iInf_le_of_le S0 (iInf_le_of_le {1, 2} (iInf_le_of_le
        ((Finset.card_insert_le _ _).trans (by simp)) (iInf_le_of_le (ordPolicy S0)
          (iInf_le_of_le (fun t ω => ?_) hord.le))))
      rcases hvals t ω with h | h <;> rw [h] <;> simp
    · exact le_iInf fun S => le_iInf fun T => le_iInf fun _ => le_iInf fun π =>
        le_iInf fun _ => opt_lower S π
