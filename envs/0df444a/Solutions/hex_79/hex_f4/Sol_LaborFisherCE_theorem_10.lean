-- Prove2me | solution 1 for LaborFisherCE.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T07:58:25.165699+00:00
-- url     : https://prove2.me/submissions/d51b0de7-7b3f-4360-bc89-587db6fbc872

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

namespace LF10

open LaborFisherCE Finset

variable {n m k : ℕ}

/-- Equilibrium written in money: `q i ℓ` is what user `i` spends on task `ℓ`, `f j ℓ` what
worker `j` earns on it; `g i` is the price of one unit of utility of `i`, and `b j` the pay per
unit of disutility of `j`. All conditions are linear in `(p, g, b)`. -/
structure MoneyEq (M : LinearMarket n m k) (p : Fin k → ℝ) (g : Fin n → ℝ) (b : Fin m → ℝ)
    (q : Fin n → Fin k → ℝ) (f : Fin m → Fin k → ℝ) : Prop where
  p_pos : ∀ ℓ, 0 < p ℓ
  g_pos : ∀ i, 0 < g i
  b_pos : ∀ j, 0 < b j
  q_nn : ∀ i ℓ, 0 ≤ q i ℓ
  f_nn : ∀ j ℓ, 0 ≤ f j ℓ
  q_sum : ∀ i, ∑ ℓ, q i ℓ = M.B i
  f_sum : ∀ j, ∑ ℓ, f j ℓ = M.E j
  clear : ∀ ℓ, ∑ i, q i ℓ = ∑ j, f j ℓ
  g_le : ∀ i ℓ, g i * M.v i ℓ ≤ p ℓ
  g_eq : ∀ i ℓ, 0 < q i ℓ → g i * M.v i ℓ = p ℓ
  b_le : ∀ j ℓ, p ℓ ≤ b j * M.c j ℓ
  b_eq : ∀ j ℓ, 0 < f j ℓ → p ℓ = b j * M.c j ℓ

lemma cost_single (p : Fin k → ℝ) (ℓ : Fin k) (t : ℝ) : cost p (Pi.single ℓ t) = p ℓ * t := by
  simp [cost, Pi.single_apply]

lemma linFun_single (a : Fin k → ℝ) (ℓ : Fin k) (t : ℝ) :
    linFun a (Pi.single ℓ t) = a ℓ * t := by
  simp [linFun, Pi.single_apply]

lemma single_orthant (ℓ : Fin k) {t : ℝ} (ht : 0 ≤ t) : Pi.single ℓ t ∈ orthant k := by
  intro h
  by_cases e : h = ℓ
  · subst e; simpa using ht
  · simp [e]

/-- A competitive equilibrium gives a money equilibrium. -/
lemma toMoney {M : LinearMarket n m k} (hM : M.Standing) (hA : M.Assumption1)
    {p : Fin k → ℝ} (hp : M.IsCEPrice p) : ∃ g b q f, MoneyEq M p g b q f := by
  obtain ⟨⟨_, _, _, hB, hE, _⟩, hv, hc⟩ := hM
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨x, y, hp0, hx, hy, hcl⟩ := hp
  change ∀ i, 0 < M.B i at hB
  change ∀ j, 0 < M.E j at hE
  change ∀ i, x i ∈ demandSet (linFun (M.v i)) p (M.B i) at hx
  change ∀ j, y j ∈ supplySet (linFun (M.c j)) p (M.E j) at hy
  have ppos : ∀ ℓ, 0 < p ℓ := by
    intro ℓ
    rcases (hp0 ℓ).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨i, hi⟩ := hA1 ℓ
    obtain ⟨⟨hxo, hxc⟩, hopt⟩ := hx i
    have h1 := hopt (x i + Pi.single ℓ 1) ⟨fun h => add_nonneg (hxo h) (single_orthant ℓ zero_le_one h), by
      have : cost p (x i + Pi.single ℓ 1) = cost p (x i) + cost p (Pi.single ℓ 1) := by
        simp only [cost, Pi.add_apply, mul_add, sum_add_distrib]
      rw [this, cost_single, ← h]; simpa using hxc⟩
    have : linFun (M.v i) (x i + Pi.single ℓ 1)
        = linFun (M.v i) (x i) + linFun (M.v i) (Pi.single ℓ 1) := by
      simp only [linFun, Pi.add_apply, mul_add, sum_add_distrib]
    rw [this, linFun_single] at h1
    linarith
  -- users
  have hU : ∀ i ℓ, M.v i ℓ * (M.B i / p ℓ) ≤ linFun (M.v i) (x i) := by
    intro i ℓ
    rw [← linFun_single]
    refine (hx i).2 _ ⟨single_orthant ℓ (div_pos (hB i) (ppos ℓ)).le, ?_⟩
    rw [cost_single, mul_div_cancel₀ _ (ppos ℓ).ne']
  have hUpos : ∀ i, 0 < linFun (M.v i) (x i) := by
    intro i
    obtain ⟨ℓ, hℓ⟩ := hA3 i
    exact lt_of_lt_of_le (mul_pos hℓ (div_pos (hB i) (ppos ℓ))) (hU i ℓ)
  have hgle : ∀ i ℓ, M.B i / linFun (M.v i) (x i) * M.v i ℓ ≤ p ℓ := by
    intro i ℓ
    have h := hU i ℓ
    rw [← mul_div_assoc, div_le_iff₀ (ppos ℓ)] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (hUpos i)]
    linarith
  have hus : ∀ i, (∀ ℓ, (p ℓ - M.B i / linFun (M.v i) (x i) * M.v i ℓ) * x i ℓ = 0) ∧
      cost p (x i) = M.B i := by
    intro i
    have e : ∑ ℓ, (p ℓ - M.B i / linFun (M.v i) (x i) * M.v i ℓ) * x i ℓ
        = cost p (x i) - M.B i := by
      have : ∑ ℓ, (p ℓ - M.B i / linFun (M.v i) (x i) * M.v i ℓ) * x i ℓ
          = cost p (x i) - M.B i / linFun (M.v i) (x i) * linFun (M.v i) (x i) := by
        simp only [cost, linFun, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
      rw [this, div_mul_cancel₀ _ (hUpos i).ne']
    have nn : ∀ ℓ ∈ univ, 0 ≤ (p ℓ - M.B i / linFun (M.v i) (x i) * M.v i ℓ) * x i ℓ :=
      fun ℓ _ => mul_nonneg (sub_nonneg.2 (hgle i ℓ)) ((hx i).1.1 ℓ)
    have hle := (hx i).1.2
    have h0 := sum_nonneg nn
    have hz : ∑ ℓ, (p ℓ - M.B i / linFun (M.v i) (x i) * M.v i ℓ) * x i ℓ = 0 := by linarith
    exact ⟨fun ℓ => (sum_eq_zero_iff_of_nonneg nn).1 hz ℓ (mem_univ ℓ), by linarith⟩
  -- workers
  have hD : ∀ j ℓ, linFun (M.c j) (y j) ≤ M.c j ℓ * (M.E j / p ℓ) := by
    intro j ℓ
    rw [← linFun_single]
    refine (hy j).2 _ ⟨single_orthant ℓ (div_pos (hE j) (ppos ℓ)).le, ?_⟩
    rw [cost_single, mul_div_cancel₀ _ (ppos ℓ).ne']
  have hDpos : ∀ j, 0 < linFun (M.c j) (y j) := by
    intro j
    have hcost : 0 < cost p (y j) := lt_of_lt_of_le (hE j) (hy j).1.2
    obtain ⟨ℓ, -, hℓ⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin k => (0 : ℝ))
      (g := fun ℓ => p ℓ * y j ℓ) (by simpa [cost] using hcost)
    have hyl : 0 < y j ℓ := (pos_iff_pos_of_mul_pos hℓ).1 (ppos ℓ)
    exact sum_pos' (fun h _ => mul_nonneg (hc j h) ((hy j).1.1 h))
      ⟨ℓ, mem_univ ℓ, mul_pos (hA2 j ℓ) hyl⟩
  have hble : ∀ j ℓ, p ℓ ≤ M.E j / linFun (M.c j) (y j) * M.c j ℓ := by
    intro j ℓ
    have h := hD j ℓ
    rw [← mul_div_assoc, le_div_iff₀ (ppos ℓ)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (hDpos j)]
    linarith
  have hws : ∀ j, (∀ ℓ, (M.E j / linFun (M.c j) (y j) * M.c j ℓ - p ℓ) * y j ℓ = 0) ∧
      cost p (y j) = M.E j := by
    intro j
    have e : ∑ ℓ, (M.E j / linFun (M.c j) (y j) * M.c j ℓ - p ℓ) * y j ℓ
        = M.E j - cost p (y j) := by
      have : ∑ ℓ, (M.E j / linFun (M.c j) (y j) * M.c j ℓ - p ℓ) * y j ℓ
          = M.E j / linFun (M.c j) (y j) * linFun (M.c j) (y j) - cost p (y j) := by
        simp only [cost, linFun, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
      rw [this, div_mul_cancel₀ _ (hDpos j).ne']
    have nn : ∀ ℓ ∈ univ, 0 ≤ (M.E j / linFun (M.c j) (y j) * M.c j ℓ - p ℓ) * y j ℓ :=
      fun ℓ _ => mul_nonneg (sub_nonneg.2 (hble j ℓ)) ((hy j).1.1 ℓ)
    have hle := (hy j).1.2
    have h0 := sum_nonneg nn
    have hz : ∑ ℓ, (M.E j / linFun (M.c j) (y j) * M.c j ℓ - p ℓ) * y j ℓ = 0 := by linarith
    exact ⟨fun ℓ => (sum_eq_zero_iff_of_nonneg nn).1 hz ℓ (mem_univ ℓ), by linarith⟩
  refine ⟨fun i => M.B i / linFun (M.v i) (x i), fun j => M.E j / linFun (M.c j) (y j),
    fun i ℓ => p ℓ * x i ℓ, fun j ℓ => p ℓ * y j ℓ, ?_⟩
  exact
    { p_pos := ppos
      g_pos := fun i => div_pos (hB i) (hUpos i)
      b_pos := fun j => div_pos (hE j) (hDpos j)
      q_nn := fun i ℓ => mul_nonneg (ppos ℓ).le ((hx i).1.1 ℓ)
      f_nn := fun j ℓ => mul_nonneg (ppos ℓ).le ((hy j).1.1 ℓ)
      q_sum := fun i => (hus i).2
      f_sum := fun j => (hws j).2
      clear := fun ℓ => by rw [← mul_sum, ← mul_sum, hcl ℓ]
      g_le := hgle
      g_eq := fun i ℓ h => by
        have h1 := (mul_eq_zero.1 ((hus i).1 ℓ)).resolve_right
          (fun h0 => by simp [h0] at h)
        linarith
      b_le := hble
      b_eq := fun j ℓ h => by
        have h1 := (mul_eq_zero.1 ((hws j).1 ℓ)).resolve_right
          (fun h0 => by simp [h0] at h)
        linarith }

/-- A money equilibrium gives a competitive equilibrium. -/
lemma ofMoney {M : LinearMarket n m k} {p : Fin k → ℝ} {g : Fin n → ℝ} {b : Fin m → ℝ}
    {q : Fin n → Fin k → ℝ} {f : Fin m → Fin k → ℝ} (h : MoneyEq M p g b q f) :
    M.IsCEPrice p := by
  have pne : ∀ ℓ, p ℓ ≠ 0 := fun ℓ => (h.p_pos ℓ).ne'
  refine ⟨fun i ℓ => q i ℓ / p ℓ, fun j ℓ => f j ℓ / p ℓ, fun ℓ => (h.p_pos ℓ).le, ?_, ?_, ?_⟩
  · intro i
    change _ ∈ demandSet (linFun (M.v i)) p (M.B i)
    have hcost : cost p (fun ℓ => q i ℓ / p ℓ) = M.B i := by
      rw [← h.q_sum i]
      exact sum_congr rfl fun ℓ _ => mul_div_cancel₀ _ (pne ℓ)
    refine ⟨⟨fun ℓ => div_nonneg (h.q_nn i ℓ) (h.p_pos ℓ).le, hcost.le⟩, fun z hz => ?_⟩
    have h1 : g i * linFun (M.v i) z ≤ M.B i := by
      refine le_trans ?_ hz.2
      simp only [linFun, cost, mul_sum, ← mul_assoc]
      exact sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_right (h.g_le i ℓ) (hz.1 ℓ)
    have h2 : g i * linFun (M.v i) (fun ℓ => q i ℓ / p ℓ) = M.B i := by
      rw [← h.q_sum i]
      simp only [linFun, mul_sum, ← mul_assoc]
      refine sum_congr rfl fun ℓ _ => ?_
      rcases (h.q_nn i ℓ).lt_or_eq with hq | hq
      · rw [h.g_eq i ℓ hq, mul_div_cancel₀ _ (pne ℓ)]
      · simp [← hq]
    exact le_of_mul_le_mul_left (h1.trans h2.ge) (h.g_pos i)
  · intro j
    change _ ∈ supplySet (linFun (M.c j)) p (M.E j)
    have hcost : cost p (fun ℓ => f j ℓ / p ℓ) = M.E j := by
      rw [← h.f_sum j]
      exact sum_congr rfl fun ℓ _ => mul_div_cancel₀ _ (pne ℓ)
    refine ⟨⟨fun ℓ => div_nonneg (h.f_nn j ℓ) (h.p_pos ℓ).le, hcost.ge⟩, fun z hz => ?_⟩
    have h1 : M.E j ≤ b j * linFun (M.c j) z := by
      refine le_trans hz.2 ?_
      simp only [linFun, cost, mul_sum, ← mul_assoc]
      exact sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_right (h.b_le j ℓ) (hz.1 ℓ)
    have h2 : b j * linFun (M.c j) (fun ℓ => f j ℓ / p ℓ) = M.E j := by
      rw [← h.f_sum j]
      simp only [linFun, mul_sum, ← mul_assoc]
      refine sum_congr rfl fun ℓ _ => ?_
      rcases (h.f_nn j ℓ).lt_or_eq with hq | hq
      · rw [← h.b_eq j ℓ hq, mul_div_cancel₀ _ (pne ℓ)]
      · simp [← hq]
    exact le_of_mul_le_mul_left (h2.le.trans h1) (h.b_pos j)
  · intro ℓ
    simp only [← sum_div, h.clear ℓ]

/-- The dual potential, up to sign. -/
noncomputable def pot (M : LinearMarket n m k) (g : Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ j, M.E j * Real.log (b j) - ∑ i, M.B i * Real.log (g i)

/-- The value of a money flow, which does not depend on prices. -/
noncomputable def val (M : LinearMarket n m k) (q : Fin n → Fin k → ℝ) (f : Fin m → Fin k → ℝ) :
    ℝ :=
  ∑ i, ∑ ℓ, q i ℓ * Real.log (M.v i ℓ) - ∑ j, ∑ ℓ, f j ℓ * Real.log (M.c j ℓ)

/-- Total slack of the flow `(q, f)` at the prices `(p', g', b')` equals `pot - val`. -/
lemma slack {M : LinearMarket n m k} {p p' : Fin k → ℝ} {g g' : Fin n → ℝ} {b b' : Fin m → ℝ}
    {q : Fin n → Fin k → ℝ} {f : Fin m → Fin k → ℝ} (h : MoneyEq M p g b q f) :
    (∑ i, ∑ ℓ, q i ℓ * (Real.log (p' ℓ) - (Real.log (g' i) + Real.log (M.v i ℓ)))) +
      ∑ j, ∑ ℓ, f j ℓ * ((Real.log (b' j) + Real.log (M.c j ℓ)) - Real.log (p' ℓ))
      = pot M g' b' - val M q f := by
  have e1 : ∑ i, ∑ ℓ, q i ℓ * Real.log (p' ℓ) = ∑ j, ∑ ℓ, f j ℓ * Real.log (p' ℓ) := by
    rw [sum_comm, sum_comm (f := fun j ℓ => f j ℓ * Real.log (p' ℓ))]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← sum_mul, ← sum_mul, h.clear ℓ]
  have e2 : ∑ i, ∑ ℓ, q i ℓ * Real.log (g' i) = ∑ i, M.B i * Real.log (g' i) :=
    sum_congr rfl fun i _ => by rw [← sum_mul, h.q_sum i]
  have e3 : ∑ j, ∑ ℓ, f j ℓ * Real.log (b' j) = ∑ j, M.E j * Real.log (b' j) :=
    sum_congr rfl fun j _ => by rw [← sum_mul, h.f_sum j]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, e1, e2, e3, pot, val]
  ring

section

variable {M : LinearMarket n m k} {p p' : Fin k → ℝ} {g g' : Fin n → ℝ} {b b' : Fin m → ℝ}
    {q q' : Fin n → Fin k → ℝ} {f f' : Fin m → Fin k → ℝ}

lemma v_pos (h : MoneyEq M p g b q f) {i : Fin n} {ℓ : Fin k} (hq : 0 < q i ℓ) :
    0 < M.v i ℓ := by
  have := h.g_eq i ℓ hq
  have h2 := h.p_pos ℓ
  rw [← this] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (h.g_pos i)

lemma c_pos (h : MoneyEq M p g b q f) (j : Fin m) (ℓ : Fin k) : 0 < M.c j ℓ := by
  have h2 := lt_of_lt_of_le (h.p_pos ℓ) (h.b_le j ℓ)
  exact (pos_iff_pos_of_mul_pos h2).1 (h.b_pos j)

lemma nn_user (h : MoneyEq M p g b q f) (h' : MoneyEq M p' g' b' q' f') (i : Fin n) (ℓ : Fin k) :
    0 ≤ q i ℓ * (Real.log (p' ℓ) - (Real.log (g' i) + Real.log (M.v i ℓ))) := by
  rcases (h.q_nn i ℓ).lt_or_eq with hq | hq
  · have hv := v_pos h hq
    refine mul_nonneg hq.le (sub_nonneg.2 ?_)
    rw [← Real.log_mul (h'.g_pos i).ne' hv.ne']
    exact Real.log_le_log (mul_pos (h'.g_pos i) hv) (h'.g_le i ℓ)
  · simp [← hq]

lemma nn_worker (h : MoneyEq M p g b q f) (h' : MoneyEq M p' g' b' q' f') (j : Fin m)
    (ℓ : Fin k) :
    0 ≤ f j ℓ * ((Real.log (b' j) + Real.log (M.c j ℓ)) - Real.log (p' ℓ)) := by
  refine mul_nonneg (h.f_nn j ℓ) (sub_nonneg.2 ?_)
  rw [← Real.log_mul (h'.b_pos j).ne' (c_pos h j ℓ).ne']
  exact Real.log_le_log (h'.p_pos ℓ) (h'.b_le j ℓ)

lemma pot_self (h : MoneyEq M p g b q f) : pot M g b - val M q f = 0 := by
  rw [← slack (p' := p) (g' := g) (b' := b) h]
  have e1 : ∀ i ℓ, q i ℓ * (Real.log (p ℓ) - (Real.log (g i) + Real.log (M.v i ℓ))) = 0 := by
    intro i ℓ
    rcases (h.q_nn i ℓ).lt_or_eq with hq | hq
    · rw [← Real.log_mul (h.g_pos i).ne' (v_pos h hq).ne', h.g_eq i ℓ hq, sub_self, mul_zero]
    · simp [← hq]
  have e2 : ∀ j ℓ, f j ℓ * ((Real.log (b j) + Real.log (M.c j ℓ)) - Real.log (p ℓ)) = 0 := by
    intro j ℓ
    rcases (h.f_nn j ℓ).lt_or_eq with hq | hq
    · rw [← Real.log_mul (h.b_pos j).ne' (c_pos h j ℓ).ne', ← h.b_eq j ℓ hq, sub_self, mul_zero]
    · simp [← hq]
  simp [e1, e2]

lemma val_le (h : MoneyEq M p g b q f) (h' : MoneyEq M p' g' b' q' f') :
    0 ≤ pot M g' b' - val M q f := by
  rw [← slack (p' := p') (g' := g') (b' := b') h]
  exact add_nonneg (sum_nonneg fun i _ => sum_nonneg fun ℓ _ => nn_user h h' i ℓ)
    (sum_nonneg fun j _ => sum_nonneg fun ℓ _ => nn_worker h h' j ℓ)

/-- The flow of one equilibrium is also optimal at the prices of any other equilibrium. -/
lemma cross (h : MoneyEq M p g b q f) (h' : MoneyEq M p' g' b' q' f') :
    MoneyEq M p' g' b' q f := by
  have hz : pot M g' b' - val M q f = 0 := by
    have a1 := pot_self h
    have a2 := pot_self h'
    have a3 := val_le h h'
    have a4 := val_le h' h
    linarith
  rw [← slack (p' := p') (g' := g') (b' := b') h] at hz
  have n1 := sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    sum_nonneg fun ℓ (_ : ℓ ∈ (univ : Finset (Fin k))) => nn_user h h' i ℓ
  have n2 := sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin m))) =>
    sum_nonneg fun ℓ (_ : ℓ ∈ (univ : Finset (Fin k))) => nn_worker h h' j ℓ
  have z1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun ℓ _ => nn_user h h' i ℓ).1
    (le_antisymm (by linarith) n1)
  have z2 := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun ℓ _ => nn_worker h h' j ℓ).1
    (le_antisymm (by linarith) n2)
  refine { h' with
    q_nn := h.q_nn, f_nn := h.f_nn, q_sum := h.q_sum, f_sum := h.f_sum, clear := h.clear
    g_eq := fun i ℓ hq => ?_, b_eq := fun j ℓ hf => ?_ }
  · have t := (sum_eq_zero_iff_of_nonneg fun ℓ _ => nn_user h h' i ℓ).1 (z1 i (mem_univ i)) ℓ
      (mem_univ ℓ)
    have t2 := (mul_eq_zero.1 t).resolve_left hq.ne'
    have hv := v_pos h hq
    rw [← Real.log_mul (h'.g_pos i).ne' hv.ne'] at t2
    exact (Real.log_injOn_pos (h'.p_pos ℓ) (mul_pos (h'.g_pos i) hv) (by linarith)).symm
  · have t := (sum_eq_zero_iff_of_nonneg fun ℓ _ => nn_worker h h' j ℓ).1 (z2 j (mem_univ j)) ℓ
      (mem_univ ℓ)
    have t2 := (mul_eq_zero.1 t).resolve_left hf.ne'
    have hc := c_pos h j ℓ
    rw [← Real.log_mul (h'.b_pos j).ne' hc.ne'] at t2
    exact Real.log_injOn_pos (h'.p_pos ℓ) (mul_pos (h'.b_pos j) hc) (by linarith)

/-- With a common flow, the equilibrium conditions are preserved by positive combinations. -/
lemma comb (h : MoneyEq M p g b q f) (h' : MoneyEq M p' g' b' q f) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) :
    MoneyEq M (s • p + t • p') (s • g + t • g') (s • b + t • b') q f where
  p_pos ℓ := add_pos_of_pos_of_nonneg (mul_pos hs (h.p_pos ℓ)) (mul_nonneg ht (h'.p_pos ℓ).le)
  g_pos i := add_pos_of_pos_of_nonneg (mul_pos hs (h.g_pos i)) (mul_nonneg ht (h'.g_pos i).le)
  b_pos j := add_pos_of_pos_of_nonneg (mul_pos hs (h.b_pos j)) (mul_nonneg ht (h'.b_pos j).le)
  q_nn := h.q_nn
  f_nn := h.f_nn
  q_sum := h.q_sum
  f_sum := h.f_sum
  clear := h.clear
  g_le i ℓ := by
    have a1 := mul_le_mul_of_nonneg_left (h.g_le i ℓ) hs.le
    have a2 := mul_le_mul_of_nonneg_left (h'.g_le i ℓ) ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  g_eq i ℓ hq := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h.g_eq i ℓ hq, ← h'.g_eq i ℓ hq]; ring
  b_le j ℓ := by
    have a1 := mul_le_mul_of_nonneg_left (h.b_le j ℓ) hs.le
    have a2 := mul_le_mul_of_nonneg_left (h'.b_le j ℓ) ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  b_eq j ℓ hf := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.b_eq j ℓ hf, h'.b_eq j ℓ hf]; ring

end

end LF10

open LaborFisherCE LF10 in
theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) :
    Convex ℝ {p : Fin k → ℝ | M.IsCEPrice p} ∧
      (∀ p : Fin k → ℝ, M.IsCEPrice p → ∀ μ : ℝ, 0 < μ → M.IsCEPrice (μ • p)) ∧
      ∀ p : Fin k → ℝ, M.IsCEPrice p → (∀ ℓ, 0 ≤ p ℓ) ∧ p ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp p' hp' s t hs ht hst
    obtain ⟨g, b, q, f, h⟩ := toMoney hM hA hp
    obtain ⟨g', b', q', f', h'⟩ := toMoney hM hA hp'
    rcases hs.lt_or_eq with hs | hs
    · exact ofMoney (comb h (cross h h') hs ht)
    · have : t = 1 := by linarith
      subst this
      rw [← hs]
      simpa using hp'
  · intro p hp μ hμ
    obtain ⟨g, b, q, f, h⟩ := toMoney hM hA hp
    have := ofMoney (comb h h hμ le_rfl)
    simpa using this
  · intro p hp
    obtain ⟨g, b, q, f, h⟩ := toMoney hM hA hp
    refine ⟨fun ℓ => (h.p_pos ℓ).le, fun h0 => ?_⟩
    have := h.p_pos ⟨0, hM.1.2.2.1⟩
    rw [h0] at this
    exact lt_irrefl _ this
