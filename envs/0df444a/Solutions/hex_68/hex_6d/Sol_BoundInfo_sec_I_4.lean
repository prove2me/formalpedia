-- Prove2me | solution 1 for BoundInfo.sec_I_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:38:53.815541+00:00
-- url     : https://prove2.me/submissions/5cca0aaf-cf27-4c2a-a81f-54514d5e4531
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki
import Theorems.hex_d8.hex_a3.Thm_BoundInfo_eq_I_34
import Theorems.hex_63.hex_04.Thm_BoundInfo_sec_I_6
import Theorems.hex_25.hex_47.Thm_BoundInfo_theorem_I_2

set_option autoImplicit false

open Classical

open BoundInfo

namespace P2M_SI4

lemma rc0 : residueClass 2 0 = {![0, 0], ![1, 2], ![2, 1]} := by
  decide

lemma rc1 : residueClass 2 1 = {![0, 1], ![1, 0], ![2, 2]} := by
  decide

lemma rc2 : residueClass 2 2 = {![0, 2], ![2, 0], ![1, 1]} := by
  decide

lemma sc (u : Fin 2 → ZMod 3) (k : ZMod 3) : symCount u k =
    (if u 0 = k then 1 else 0) + (if u 1 = k then 1 else 0) := by
  unfold symCount
  rw [Finset.card_filter, Fin.sum_univ_two]

lemma S0 (α : ℝ) : residueSumS α 2 1 0 = 4 + 2 * (α * (5 - α)) := by
  unfold residueSumS
  rw [rc0]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : ((2 : ZMod 3) = 1) = False := by decide
  have e2 : ((2 : ZMod 3) = 0) = False := by decide
  have e3 : ((1 : ZMod 3) = 2) = False := by decide
  have e4 : ((1 : ZMod 3) = 0) = False := by decide
  have e5 : ((0 : ZMod 3) = 1) = False := by decide
  have e6 : ((0 : ZMod 3) = 2) = False := by decide
  simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, e1, e2, e3, e4, e5, e6,
    if_true, if_false]
  norm_num
  ring

lemma S1 (α : ℝ) : residueSumS α 2 1 1 = 4 * α + (5 - α) ^ 2 := by
  unfold residueSumS
  rw [rc1]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : ((2 : ZMod 3) = 1) = False := by decide
  have e2 : ((2 : ZMod 3) = 0) = False := by decide
  have e3 : ((1 : ZMod 3) = 2) = False := by decide
  have e4 : ((1 : ZMod 3) = 0) = False := by decide
  have e5 : ((0 : ZMod 3) = 1) = False := by decide
  have e6 : ((0 : ZMod 3) = 2) = False := by decide
  simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, e1, e2, e3, e4, e5, e6,
    if_true, if_false]
  norm_num
  ring

lemma S2 (α : ℝ) : residueSumS α 2 1 2 = 4 * (5 - α) + α ^ 2 := by
  unfold residueSumS
  rw [rc2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : ((2 : ZMod 3) = 1) = False := by decide
  have e2 : ((2 : ZMod 3) = 0) = False := by decide
  have e3 : ((1 : ZMod 3) = 2) = False := by decide
  have e4 : ((1 : ZMod 3) = 0) = False := by decide
  have e5 : ((0 : ZMod 3) = 1) = False := by decide
  have e6 : ((0 : ZMod 3) = 2) = False := by decide
  simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, e1, e2, e3, e4, e5, e6,
    if_true, if_false]
  norm_num
  ring

lemma T1 (α : ℝ) : residueSumT α 2 1 1 = (5 - α) ^ 2 := by
  unfold residueSumT
  have : (residueClass 2 1).filter (fun u => ∀ i, u i ≠ 0) = {![2, 2]} := by
    rw [rc1]; decide
  rw [this, Finset.sum_singleton]
  have e1 : ((2 : ZMod 3) = 1) = False := by decide
  have e2 : ((2 : ZMod 3) = 0) = False := by decide
  simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, e1, e2,
    if_true, if_false]
  norm_num

lemma crit_iff (α : ℝ) : ParityCriterion α 2 1 1 ↔ 0 < ggkQuartic α := by
  unfold ParityCriterion
  have hm : (-(1 : ZMod 3)) = 2 := by decide
  rw [hm, S0, S1, S2, T1]
  unfold ggkQuartic
  constructor
  · intro h; nlinarith [h]
  · intro h; nlinarith [h]

lemma ggk_iff (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    GGKInequality (horSource α) 2 twoCopyL (twoCopyShift 1) (twoCopyShift 1) (twoCopyShift 2) ↔
      0 < ggkQuartic α := by
  have h := (eq_I_34 2 1 le_rfl le_rfl 1 (Or.inl rfl) α h₂ h₅).2
  obtain ⟨-, -, -, -, -, -, -, -, -, e0, e1, e2⟩ := sec_I_6
  have hm : (-(1 : ZMod 3)) = 2 := by decide
  rw [hm, e0, e1, e2] at h
  rw [← crit_iff]
  exact h

lemma q_hasDeriv (x : ℝ) :
    HasDerivAt ggkQuartic (4 * x ^ 3 - 27 * x ^ 2 + 92 * x - 92) x := by
  have h := ((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 9)).add
    ((hasDerivAt_pow 2 x).const_mul 46)).sub ((hasDerivAt_id x).const_mul 92)).sub_const 40
  exact h.congr_deriv (by norm_num; ring)

lemma q_cont : Continuous ggkQuartic := by
  unfold ggkQuartic
  fun_prop

lemma q_mono : StrictMonoOn ggkQuartic (Set.Icc 3 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 3 5) q_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(q_hasDeriv x).deriv]
  obtain ⟨h1, _⟩ := hx
  have ht : 0 ≤ x - 3 := by linarith
  nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]

lemma q3 : ggkQuartic 3 = -64 := by unfold ggkQuartic; norm_num
lemma q4 : ggkQuartic 4 = 8 := by unfold ggkQuartic; norm_num
lemma q5 : ggkQuartic 5 = 150 := by unfold ggkQuartic; norm_num

lemma q_lo : ggkQuartic (3917737700 / 1000000000) < 0 := by unfold ggkQuartic; norm_num
lemma q_hi : 0 < ggkQuartic (3917737701 / 1000000000) := by unfold ggkQuartic; norm_num

end P2M_SI4

open P2M_SI4

/-- Sec. I.4 (two-copy coset filter), arXiv:2607.25838v2, pp. 16-17: for `L = {00, 12, 21}`,
`e = (0, 1)` and `A₁ = L`, `A₂ = B₁ = L + e`, `B₂ = L + 2e` (I.11)-(I.12), the strict GGK
inequality (I.10) on two copies of the source (I.1) is equivalent to
`q(α) = α⁴ − 9α³ + 46α² − 92α − 40 > 0` (I.18)-(I.19) for `2 ≤ α ≤ 5`; `q` is strictly increasing
on `[3, 5]` with `q(3) = −64`, `q(4) = 8`, so it has a unique root `α₂ = 3.917737700…` there (I.20);
the source has `S(X;Y‖Z) > 0` for `α₂ < α ≤ 5`; at `α = 4`,
`√(3(16+4) · 3(4+8)) = 12√15 < 48 = 12α` (I.21). -/
theorem solution :
    (∀ α : ℝ, 2 ≤ α → α ≤ 5 →
      (GGKInequality (horSource α) 2 twoCopyL (twoCopyShift 1) (twoCopyShift 1) (twoCopyShift 2)
        ↔ 0 < ggkQuartic α)) ∧
    StrictMonoOn ggkQuartic (Set.Icc 3 5) ∧
    ggkQuartic 3 = -64 ∧ ggkQuartic 4 = 8 ∧
    (∃! α₂ : ℝ, α₂ ∈ Set.Icc (3 : ℝ) 5 ∧ ggkQuartic α₂ = 0) ∧
    (∀ α₂ : ℝ, α₂ ∈ Set.Icc (3 : ℝ) 5 → ggkQuartic α₂ = 0 →
      (3917737700 / 1000000000 : ℝ) ≤ α₂ ∧ α₂ < 3917737701 / 1000000000 ∧
      ∀ α : ℝ, α₂ < α → α ≤ 5 → 0 < secretKeyRate (horSource α)) ∧
    Real.sqrt (3 * (16 + 4) * (3 * (4 + 8))) = 12 * Real.sqrt 15 ∧
    12 * Real.sqrt 15 < 12 * 4 := by
  refine ⟨fun α h2 h5 => ggk_iff α h2 h5, q_mono, q3, q4, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (ggkQuartic 3) (ggkQuartic 5) := by
      rw [q3, q5]; constructor <;> norm_num
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 5) q_cont.continuousOn h0
    refine ⟨a, ⟨ha, hfa⟩, fun b hb => ?_⟩
    exact q_mono.injOn hb.1 ha (hb.2.trans hfa.symm)
  · intro a ha hfa
    have hlo_mem : (3917737700 / 1000000000 : ℝ) ∈ Set.Icc (3 : ℝ) 5 := by
      constructor <;> norm_num
    have hhi_mem : (3917737701 / 1000000000 : ℝ) ∈ Set.Icc (3 : ℝ) 5 := by
      constructor <;> norm_num
    have h1 : (3917737700 / 1000000000 : ℝ) ≤ a := by
      by_contra hlt
      have hlt' := not_le.mp hlt
      have := q_mono ha hlo_mem hlt'
      rw [hfa] at this
      linarith [q_lo]
    have h2 : a < 3917737701 / 1000000000 := by
      by_contra hge
      have hge' := not_lt.mp hge
      rcases eq_or_lt_of_le hge' with heq | hlt
      · rw [← heq] at hfa
        linarith [q_hi]
      · have := q_mono hhi_mem ha hlt
        rw [hfa] at this
        linarith [q_hi]
    refine ⟨h1, h2, fun α hα h5 => (theorem_I_2 α (by linarith) h5).2⟩
  · rw [show (3 * (16 + 4) * (3 * (4 + 8)) : ℝ) = 12 ^ 2 * 15 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · have h15 : Real.sqrt 15 < 4 := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
