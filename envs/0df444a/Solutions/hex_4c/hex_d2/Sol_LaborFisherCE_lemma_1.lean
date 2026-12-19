-- Prove2me | solution 1 for LaborFisherCE.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T09:12:20.803145+00:00
-- url     : https://prove2.me/submissions/6d3c8742-b911-409a-8438-4bcf2dfe8d0a

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_89.hex_d7.Def_LaborFisherCE_DualEG

namespace LF1L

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
lemma toMoney' {M : LinearMarket n m k} (hM : M.Standing) (hA : M.Assumption1)
    {p : Fin k → ℝ} {x : Fin n → Fin k → ℝ} {y : Fin m → Fin k → ℝ} (hp : M.IsCE p x y) :
    ∃ g b, MoneyEq M p g b (fun i ℓ => p ℓ * x i ℓ) (fun j ℓ => p ℓ * y j ℓ) := by
  obtain ⟨⟨_, _, _, hB, hE, _⟩, hv, hc⟩ := hM
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨hp0, hx, hy, hcl⟩ := hp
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
  refine ⟨fun i => M.B i / linFun (M.v i) (x i), fun j => M.E j / linFun (M.c j) (y j), ?_⟩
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
    M.IsCE p (fun i ℓ => q i ℓ / p ℓ) (fun j ℓ => f j ℓ / p ℓ) := by
  have pne : ∀ ℓ, p ℓ ≠ 0 := fun ℓ => (h.p_pos ℓ).ne'
  refine ⟨fun ℓ => (h.p_pos ℓ).le, ?_, ?_, ?_⟩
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



lemma exists_pos_of_sum_pos {s : Fin k → ℝ} (h : 0 < ∑ ℓ, s ℓ) : ∃ ℓ, 0 < s ℓ := by
  by_contra hne
  push Not at hne
  exact absurd (Finset.sum_nonpos fun ℓ _ => hne ℓ) (not_le.2 h)

end LF1L

open LaborFisherCE LF1L Finset in
theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (p : Fin k → ℝ) (β : Fin n → ℝ) (α : Fin m → ℝ) (γ : Fin n → Fin k → ℝ)
    (lam : Fin m → Fin k → ℝ) :
    M.DualEGKKT p β α γ lam ↔ M.IsCE p γ lam ∧ M.IsMinRatio p β ∧ M.IsMaxRatio p α := by
  have hM' := hM
  have hA' := hA
  obtain ⟨⟨_, _, _, hB, hE, _⟩, hv, hc⟩ := hM
  change ∀ i, 0 < M.B i at hB
  change ∀ j, 0 < M.E j at hE
  obtain ⟨hA1, hA2, hA3⟩ := hA
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have e1 : ∀ i, ∑ ℓ, M.v i ℓ * γ i ℓ = M.B i / β i := by
      intro i
      obtain ⟨_, hb, h0⟩ := h1 i
      have : -M.B i / β i + ∑ ℓ, M.v i ℓ * γ i ℓ = 0 := (mul_eq_zero.1 h0).resolve_left hb.ne'
      rw [neg_div] at this; linarith
    have e2 : ∀ j, ∑ ℓ, M.c j ℓ * lam j ℓ = M.E j / α j := by
      intro j
      obtain ⟨_, hb, h0⟩ := h2 j
      have : -M.E j / α j + ∑ ℓ, M.c j ℓ * lam j ℓ = 0 := (mul_eq_zero.1 h0).resolve_left hb.ne'
      rw [neg_div] at this; linarith
    have ppos : ∀ ℓ, 0 < p ℓ := fun ℓ => by
      obtain ⟨i, hi⟩ := hA1 ℓ
      exact lt_of_lt_of_le (mul_pos hi (h1 i).2.1) (h4 i ℓ).1
    have hqi : ∀ i ℓ, p ℓ * γ i ℓ = β i * (M.v i ℓ * γ i ℓ) := by
      intro i ℓ
      have hc4 : γ i ℓ * (M.v i ℓ * β i - p ℓ) = 0 := (h4 i ℓ).2.2
      linear_combination (-1) * hc4
    have hqj : ∀ j ℓ, p ℓ * lam j ℓ = α j * (M.c j ℓ * lam j ℓ) := by
      intro j ℓ
      have hc5 : lam j ℓ * (p ℓ - M.c j ℓ * α j) = 0 := (h5 j ℓ).2.2
      linear_combination hc5
    have hmo : MoneyEq M p β α (fun i ℓ => p ℓ * γ i ℓ) (fun j ℓ => p ℓ * lam j ℓ) :=
      { p_pos := ppos
        g_pos := fun i => (h1 i).2.1
        b_pos := fun j => (h2 j).2.1
        q_nn := fun i ℓ => mul_nonneg (ppos ℓ).le (h4 i ℓ).2.1
        f_nn := fun j ℓ => mul_nonneg (ppos ℓ).le (h5 j ℓ).2.1
        q_sum := fun i => by
          simp only [hqi, ← mul_sum, e1]
          exact mul_div_cancel₀ _ (h1 i).2.1.ne'
        f_sum := fun j => by
          simp only [hqj, ← mul_sum, e2]
          exact mul_div_cancel₀ _ (h2 j).2.1.ne'
        clear := fun ℓ => by
          simp only [← mul_sum]
          linear_combination (-1) * (h3 ℓ).2.2
        g_le := fun i ℓ => by rw [mul_comm]; exact (h4 i ℓ).1
        g_eq := fun i ℓ h => by
          have hγ : γ i ℓ ≠ 0 := fun h0 => by simp [h0] at h
          have := (mul_eq_zero.1 (h4 i ℓ).2.2).resolve_left hγ
          linarith [mul_comm (M.v i ℓ) (β i)]
        b_le := fun j ℓ => by rw [mul_comm]; exact (h5 j ℓ).1
        b_eq := fun j ℓ h => by
          have hγ : lam j ℓ ≠ 0 := fun h0 => by simp [h0] at h
          have := (mul_eq_zero.1 (h5 j ℓ).2.2).resolve_left hγ
          linarith [mul_comm (M.c j ℓ) (α j)] }
    refine ⟨?_, ?_, ?_⟩
    · have hce := ofMoney hmo
      have ex : (fun i ℓ => p ℓ * γ i ℓ / p ℓ) = γ :=
        funext fun i => funext fun ℓ => mul_div_cancel_left₀ _ (ppos ℓ).ne'
      have ey : (fun j ℓ => p ℓ * lam j ℓ / p ℓ) = lam :=
        funext fun i => funext fun ℓ => mul_div_cancel_left₀ _ (ppos ℓ).ne'
      rw [ex, ey] at hce
      exact hce
    · intro i
      refine ⟨?_, fun ℓ hℓ => ?_⟩
      · have hpos : 0 < ∑ ℓ, M.v i ℓ * γ i ℓ := by
          rw [e1 i]; exact div_pos (hB i) (h1 i).2.1
        obtain ⟨ℓ, hℓ⟩ := exists_pos_of_sum_pos hpos
        have hv' : 0 < M.v i ℓ := by
          rcases (hv i ℓ).lt_or_eq with h | h
          · exact h
          · rw [← h] at hℓ; simp at hℓ
        have hg' : γ i ℓ ≠ 0 := fun h0 => by simp [h0] at hℓ
        have := (mul_eq_zero.1 (h4 i ℓ).2.2).resolve_left hg'
        refine ⟨ℓ, hv', ?_⟩
        rw [eq_div_iff hv'.ne']
        linarith [mul_comm (M.v i ℓ) (β i)]
      · rw [le_div_iff₀ hℓ]
        linarith [(h4 i ℓ).1, mul_comm (M.v i ℓ) (β i)]
    · intro j
      refine ⟨?_, fun ℓ => ?_⟩
      · have hpos : 0 < ∑ ℓ, M.c j ℓ * lam j ℓ := by
          rw [e2 j]; exact div_pos (hE j) (h2 j).2.1
        obtain ⟨ℓ, hℓ⟩ := exists_pos_of_sum_pos hpos
        have hg' : lam j ℓ ≠ 0 := fun h0 => by simp [h0] at hℓ
        have := (mul_eq_zero.1 (h5 j ℓ).2.2).resolve_left hg'
        refine ⟨ℓ, ?_⟩
        rw [eq_div_iff (hA2 j ℓ).ne']
        linarith [mul_comm (M.c j ℓ) (α j)]
      · rw [div_le_iff₀ (hA2 j ℓ)]
        linarith [(h5 j ℓ).1, mul_comm (M.c j ℓ) (α j)]
  · rintro ⟨hce, hmin, hmax⟩
    obtain ⟨g, b, h⟩ := toMoney' hM' hA' hce
    have ppos := h.p_pos
    have hγ0 : ∀ i ℓ, 0 ≤ γ i ℓ := fun i ℓ =>
      (mul_nonneg_iff_of_pos_left (ppos ℓ)).1 (h.q_nn i ℓ)
    have hl0 : ∀ j ℓ, 0 ≤ lam j ℓ := fun j ℓ =>
      (mul_nonneg_iff_of_pos_left (ppos ℓ)).1 (h.f_nn j ℓ)
    have hgb : ∀ i, g i = β i := by
      intro i
      obtain ⟨⟨ℓ0, hv0, hβ0⟩, hle⟩ := hmin i
      apply le_antisymm
      · have := h.g_le i ℓ0
        rw [hβ0, le_div_iff₀ hv0]; exact this
      · have hpos : 0 < ∑ ℓ, p ℓ * γ i ℓ := by rw [h.q_sum i]; exact hB i
        obtain ⟨ℓ, hℓ⟩ := exists_pos_of_sum_pos hpos
        have hge := h.g_eq i ℓ hℓ
        have hv' : 0 < M.v i ℓ := by
          rcases (hv i ℓ).lt_or_eq with h' | h'
          · exact h'
          · rw [← h'] at hge; have := ppos ℓ; simp at hge; linarith
        have := hle ℓ hv'
        rw [le_div_iff₀ hv'] at this
        rw [← hge] at this
        have : β i * M.v i ℓ ≤ g i * M.v i ℓ := by linarith
        exact le_of_mul_le_mul_right this hv'
    have hab : ∀ j, b j = α j := by
      intro j
      obtain ⟨⟨ℓ0, hα0⟩, hle⟩ := hmax j
      apply le_antisymm
      · have hpos : 0 < ∑ ℓ, p ℓ * lam j ℓ := by rw [h.f_sum j]; exact hE j
        obtain ⟨ℓ, hℓ⟩ := exists_pos_of_sum_pos hpos
        have hge := h.b_eq j ℓ hℓ
        have := hle ℓ
        rw [div_le_iff₀ (hA2 j ℓ)] at this
        rw [hge] at this
        exact le_of_mul_le_mul_right (by linarith [mul_comm (b j) (M.c j ℓ), mul_comm (α j) (M.c j ℓ)]) (hA2 j ℓ)
      · have := h.b_le j ℓ0
        rw [hα0, div_le_iff₀ (hA2 j ℓ0)]; exact this
    have hgb' : g = β := funext hgb
    have hab' : b = α := funext hab
    subst hgb' hab'
    have hpq : ∀ i ℓ, p ℓ * γ i ℓ = g i * (M.v i ℓ * γ i ℓ) := by
      intro i ℓ
      rcases (hγ0 i ℓ).lt_or_eq with hh | hh
      · have := h.g_eq i ℓ (mul_pos (ppos ℓ) hh)
        rw [← mul_assoc, this]
      · rw [← hh]; simp
    have hpl : ∀ j ℓ, p ℓ * lam j ℓ = b j * (M.c j ℓ * lam j ℓ) := by
      intro j ℓ
      rcases (hl0 j ℓ).lt_or_eq with hh | hh
      · have := h.b_eq j ℓ (mul_pos (ppos ℓ) hh)
        rw [← mul_assoc, ← this]
      · rw [← hh]; simp
    have s1 : ∀ i, ∑ ℓ, M.v i ℓ * γ i ℓ = M.B i / g i := by
      intro i
      rw [eq_div_iff (h.g_pos i).ne']
      have := h.q_sum i
      simp only [hpq, ← mul_sum] at this
      linarith [mul_comm (∑ ℓ, M.v i ℓ * γ i ℓ) (g i)]
    have s2 : ∀ j, ∑ ℓ, M.c j ℓ * lam j ℓ = M.E j / b j := by
      intro j
      rw [eq_div_iff (h.b_pos j).ne']
      have := h.f_sum j
      simp only [hpl, ← mul_sum] at this
      linarith [mul_comm (∑ ℓ, M.c j ℓ * lam j ℓ) (b j)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hz : -M.B i / g i + ∑ ℓ, M.v i ℓ * γ i ℓ = 0 := by rw [s1 i, neg_div]; ring
      exact ⟨hz.ge, h.g_pos i, by rw [hz, mul_zero]⟩
    · intro j
      have hz : -M.E j / b j + ∑ ℓ, M.c j ℓ * lam j ℓ = 0 := by rw [s2 j, neg_div]; ring
      exact ⟨hz.ge, h.b_pos j, by rw [hz, mul_zero]⟩
    · intro ℓ
      have hcl := h.clear ℓ
      simp only [← mul_sum] at hcl
      have hz : -(∑ i, γ i ℓ) + ∑ j, lam j ℓ = 0 := by
        have := mul_left_cancel₀ (ppos ℓ).ne' hcl
        linarith
      exact ⟨hz.ge, (ppos ℓ).le, by rw [hz, mul_zero]⟩
    · intro i ℓ
      refine ⟨by rw [mul_comm]; exact h.g_le i ℓ, hγ0 i ℓ, ?_⟩
      rcases (hγ0 i ℓ).lt_or_eq with hh | hh
      · have := h.g_eq i ℓ (mul_pos (ppos ℓ) hh)
        rw [mul_comm (M.v i ℓ) (g i), this, sub_self, mul_zero]
      · rw [← hh]; simp
    · intro j ℓ
      refine ⟨by rw [mul_comm]; exact h.b_le j ℓ, hl0 j ℓ, ?_⟩
      rcases (hl0 j ℓ).lt_or_eq with hh | hh
      · have := h.b_eq j ℓ (mul_pos (ppos ℓ) hh)
        rw [mul_comm (M.c j ℓ) (b j), ← this, sub_self, mul_zero]
      · rw [← hh]; simp
