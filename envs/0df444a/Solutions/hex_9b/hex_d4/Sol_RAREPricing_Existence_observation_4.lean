-- Prove2me | solution 1 for RAREPricing.Existence.observation_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:37.099795+00:00
-- url     : https://prove2.me/submissions/20ccee0a-b476-4a2b-9538-ef88b6d8f3c2

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model

section
namespace RAREPricing.Dev.Basic

open RAREPricing.Existence

variable {n m : ℕ}

theorem cost_le_sum {p z : Fin m → ℝ} (hp : 0 ≤ p) (hz : z ∈ cube m) :
    ∑ j, p j * z j ≤ ∑ j, p j := by
  apply Finset.sum_le_sum
  intro j _
  have h1 : 0 ≤ p j := hp j
  have h2 : 0 ≤ z j := hz.1 j
  have h3 : z j ≤ 1 := hz.2 j
  nlinarith

theorem one_mem_cube : (1 : Fin m → ℝ) ∈ cube m := ⟨fun _ => zero_le_one, le_rfl⟩

theorem cost_one (p : Fin m → ℝ) : ∑ j, p j * (1 : Fin m → ℝ) j = ∑ j, p j := by simp

/-- strict monotonicity in the form used: `z ≤ z'`, `z ≠ z'` gives `u z < u z'`. -/
theorem u_lt_of_le_ne (M : Market n m) (i : Fin n) {z z' : Fin m → ℝ} (hz : z ∈ cube m)
    (hz' : z' ∈ cube m) (hle : z ≤ z') (hne : z ≠ z') : M.u i z < M.u i z' :=
  M.u_strictMonoOn i hz hz' (lt_of_le_of_ne hle hne)


theorem bump_apply (z : Fin m → ℝ) (j : Fin m) (ε : ℝ) (k : Fin m) :
    (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k = z k + if k = j then ε else 0 := by
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem bump_mem {z : Fin m → ℝ} (hz : z ∈ cube m) (j : Fin m) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : z j + ε ≤ 1) : z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ) ∈ cube m := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h0 : 0 ≤ z k := hz.1 k
    show 0 ≤ (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k
    rw [bump_apply]; split_ifs <;> linarith
  · have h1 : z k ≤ 1 := hz.2 k
    show (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k ≤ 1
    rw [bump_apply]; split_ifs with h
    · subst h; exact hle
    · linarith

theorem bump_lt (M : Market n m) (i : Fin n) {z : Fin m → ℝ} (hz : z ∈ cube m) (j : Fin m)
    {ε : ℝ} (hε : 0 < ε) (hb : z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ) ∈ cube m) :
    M.u i z < M.u i (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) := by
  apply u_lt_of_le_ne M i hz hb
  · intro k
    show z k ≤ (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k
    rw [bump_apply]; split_ifs <;> linarith
  · intro h
    have := congrFun h j
    rw [bump_apply] at this
    simp at this; linarith

/-- Increase one coordinate of an affordable bundle. -/
theorem exists_increase (p : Fin m → ℝ) (hp : 0 ≤ p) (z : Fin m → ℝ) (j : Fin m) (c b : ℝ)
    (hzc : z j < c) (hz : ∑ k, p k * z k ≤ b) (hs : p j = 0 ∨ ∑ k, p k * z k < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ c - z j ∧
      ∑ k, p k * (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k ≤ b := by
  have hsum : ∀ ε : ℝ, ∑ k, p k * (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k
      = ∑ k, p k * z k + ε * p j := by
    intro ε
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1
    simp [mul_comm, mul_left_comm]
  have hpj : 0 ≤ p j := hp j
  rcases hs with h0 | hlt
  · refine ⟨c - z j, by linarith, le_rfl, ?_⟩
    rw [hsum, h0]; linarith
  · refine ⟨min (c - z j) ((b - ∑ k, p k * z k) / (p j + 1)), ?_, min_le_left _ _, ?_⟩
    · apply lt_min (by linarith)
      apply div_pos (by linarith) (by linarith)
    · rw [hsum]
      have h1 : min (c - z j) ((b - ∑ k, p k * z k) / (p j + 1)) ≤
          (b - ∑ k, p k * z k) / (p j + 1) := min_le_right _ _
      have h2 : min (c - z j) ((b - ∑ k, p k * z k) / (p j + 1)) * (p j + 1) ≤
          b - ∑ k, p k * z k := by
        calc _ ≤ (b - ∑ k, p k * z k) / (p j + 1) * (p j + 1) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = _ := by field_simp [show p j + 1 ≠ 0 by linarith]
      have h3 : 0 ≤ min (c - z j) ((b - ∑ k, p k * z k) / (p j + 1)) := by
        apply le_min (by linarith)
        apply div_nonneg (by linarith) (by linarith)
      nlinarith

theorem sum_update_apply (x : Fin n → Fin m → ℝ) (i : Fin n) (y : Fin m → ℝ) (k : Fin m) :
    ∑ l, Function.update x i y l k = ∑ l, x l k - x i k + y k := by
  have : ∀ l, Function.update x i y l k = x l k + (if l = i then y k - x i k else 0) := by
    intro l
    by_cases h : l = i
    · subst h; simp
    · simp [h, Function.update_of_ne h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Replacing one buyer's bundle by a strictly better affordable one contradicts demand. -/
theorem dem_no_improve (M : Market n m) (s : Setting) (p : Fin m → ℝ) (hp : 0 ≤ p)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ Dem M s p) (i : Fin n) (y : Fin m → ℝ) (hy : y ∈ cube m)
    (hcost : ∑ k, p k * y k ≤ M.b i)
    (hstock : s = Setting.rivalrous → ∀ k, ∑ l, x l k - x i k + y k ≤ 1) :
    ¬ M.u i (x i) < M.u i y := by
  intro hlt
  cases s with
  | nonrivalrous =>
    have h := hx i
    exact absurd (h.2 y ⟨hy, hcost⟩) (not_le.2 hlt)
  | rivalrous =>
    have hs := hstock rfl
    obtain ⟨⟨hc, hst, hb⟩, hpo⟩ := hx
    apply hpo (Function.update x i y)
    · refine ⟨?_, ?_, ?_⟩
      · intro l
        by_cases h : l = i
        · subst h; simpa using hy
        · simpa [Function.update_of_ne h] using hc l
      · intro k
        rw [sum_update_apply]; exact hs k
      · intro l
        by_cases h : l = i
        · subst h; simpa using hcost
        · simpa [Function.update_of_ne h] using hb l
    · refine ⟨?_, i, ?_⟩
      · intro l
        by_cases h : l = i
        · subst h; simpa using hlt.le
        · simp [Function.update_of_ne h]
      · simpa using hlt

/-- Non-rivalrous demanders spend `min (b i) (∑ p)`. -/
theorem nr_cost (M : Market n m) (p : Fin m → ℝ) (hp : 0 ≤ p) (i : Fin n)
    (z : Fin m → ℝ) (hz : z ∈ demandBuyer M p i) :
    ∑ j, p j * z j = min (M.b i) (∑ j, p j) := by
  obtain ⟨⟨hzc, hzb⟩, hopt⟩ := hz
  have hle : ∑ j, p j * z j ≤ ∑ j, p j := cost_le_sum hp hzc
  rcases hzb.eq_or_lt with heq | hlt
  · rw [heq]; exact (min_eq_left (heq ▸ hle)).symm
  · have hall : ∀ j, z j = 1 := by
      intro j
      by_contra hne
      have hj : z j < 1 := lt_of_le_of_ne (hzc.2 j) hne
      obtain ⟨ε, hε, hεc, hcost⟩ := exists_increase p hp z j 1 (M.b i) hj hzb (Or.inr hlt)
      have hz' := bump_mem hzc j hε.le (by linarith)
      have := hopt _ ⟨hz', hcost⟩
      have hlt2 := bump_lt M i hzc j hε hz'
      linarith
    have : z = 1 := funext hall
    subst this
    rw [cost_one] at hlt ⊢
    exact (min_eq_right hlt.le).symm

/-- total revenue is the sum of the buyers' spending -/
theorem totalRevenue_eq (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ) :
    totalRevenue p x = ∑ i, ∑ j, p j * x i j := by
  unfold totalRevenue revenue
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Rivalrous demand: every good with price `0`... or generally, an unsold good yields an
improvement if some buyer has slack or the price is zero. -/
theorem dR_improve (M : Market n m) (p : Fin m → ℝ) (hp : 0 ≤ p) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ DemR M p) (i : Fin n) (j : Fin m) (hj : ∑ l, x l j < 1)
    (hs : p j = 0 ∨ ∑ k, p k * x i k < M.b i) : False := by
  obtain ⟨⟨hc, hst, hb⟩, _⟩ := id hx
  have hxij : x i j ≤ ∑ l, x l j :=
    Finset.single_le_sum (f := fun l => x l j) (fun l _ => (hc l).1 j) (Finset.mem_univ i)
  obtain ⟨ε, hε, hεc, hcost⟩ := exists_increase p hp (x i) j (1 - ∑ l, x l j + x i j) (M.b i)
    (by linarith) (hb i) hs
  have hy := bump_mem (hc i) j hε.le (by linarith)
  have hlt := bump_lt M i (hc i) j hε hy
  refine dem_no_improve M .rivalrous p hp x hx i _ hy hcost ?_ hlt
  · intro _ k
    rw [bump_apply]
    split_ifs with hk
    · subst hk; linarith
    · linarith [hst k]

theorem stock_le_one (M : Market n m) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ DemR M p) (j : Fin m) : ∑ l, x l j ≤ 1 := hx.1.2.1 j

theorem R_total (M : Market n m) (p : Fin m → ℝ) (hp : 0 ≤ p) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ DemR M p) : totalRevenue p x = min M.totalBudget (∑ j, p j) := by
  have hc := hx.1.1
  have hb := hx.1.2.2
  have h1 : totalRevenue p x ≤ M.totalBudget := by
    rw [totalRevenue_eq]; exact Finset.sum_le_sum fun i _ => hb i
  have h2 : totalRevenue p x ≤ ∑ j, p j := by
    unfold totalRevenue revenue
    exact Finset.sum_le_sum fun j _ => by
      have := hp j
      have := stock_le_one M p x hx j
      nlinarith [(show (0:ℝ) ≤ p j from hp j)]
  by_cases hs : ∃ i, ∑ k, p k * x i k < M.b i
  · obtain ⟨i, hi⟩ := hs
    have hfull : ∀ j, ∑ l, x l j = 1 := by
      intro j
      by_contra hne
      exact dR_improve M p hp x hx i j (lt_of_le_of_ne (stock_le_one M p x hx j) hne) (Or.inr hi)
    have : totalRevenue p x = ∑ j, p j := by
      unfold totalRevenue revenue; simp [hfull]
    rw [this]; exact (min_eq_right (this ▸ h1)).symm
  · push_neg at hs
    have : totalRevenue p x = M.totalBudget := by
      apply le_antisymm h1
      rw [totalRevenue_eq]; exact Finset.sum_le_sum fun i _ => hs i
    rw [this]; exact (min_eq_left (this ▸ h2)).symm

theorem R_full (M : Market n m) (p : Fin m → ℝ) (hp : 0 ≤ p) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ DemR M p) (hle : ∑ j, p j ≤ M.totalBudget) (j : Fin m) : ∑ l, x l j = 1 := by
  by_contra hne
  have hlt : ∑ l, x l j < 1 := lt_of_le_of_ne (stock_le_one M p x hx j) hne
  by_cases hpj : p j = 0
  · exact dR_improve M p hp x hx ⟨0, by have := M.one_le_n; omega⟩ j hlt (Or.inl hpj)
  · have hpos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm hpj)
    have htot := R_total M p hp x hx
    rw [min_eq_right hle] at htot
    have hall : ∀ k ∈ Finset.univ, revenue p x k ≤ p k := by
      intro k _
      unfold revenue
      have := stock_le_one M p x hx k
      nlinarith [(show (0:ℝ) ≤ p k from hp k)]
    have heq : ∑ k, revenue p x k = ∑ k, p k := htot
    have := (Finset.sum_eq_sum_iff_of_le hall).1 heq j (Finset.mem_univ j)
    unfold revenue at this
    nlinarith

theorem nr_full (M : Market n m) (p : Fin m → ℝ) (hp : 0 ≤ p) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ DemNR M p) (hle : ∑ j, p j ≤ M.bmin) (i : Fin n) : x i = 1 := by
  have hbi : M.bmin ≤ M.b i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨⟨hzc, hzb⟩, hopt⟩ := hx i
  by_contra hne
  have hlt := u_lt_of_le_ne M i hzc one_mem_cube hzc.2 hne
  have := hopt 1 ⟨one_mem_cube, by rw [cost_one]; linarith⟩
  linarith

end RAREPricing.Dev.Basic
end

section
namespace RAREPricing.Existence

theorem chk_observation_4 {n m : ℕ} (M : Market n m) (s : Setting) (p : Fin m → ℝ) (hp : 0 ≤ p)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ Dem M s p) :
    (∀ j, revenue p x j ≤ nu M s * p j) ∧
    (∑ j, p j ≤ beta M s →
      (∀ j, ∑ i, x i j = nu M s) ∧ ∀ j, revenue p x j = nu M s * p j) ∧
    (beta M s ≤ ∑ j, p j → nu M s * beta M s ≤ totalRevenue p x) := by
  cases s with
  | rivalrous =>
    refine ⟨?_, ?_, ?_⟩
    · intro j
      unfold revenue
      have := RAREPricing.Dev.Basic.stock_le_one M p x hx j
      have h := hp j
      simp only [nu]
      nlinarith [(show (0:ℝ) ≤ p j from hp j)]
    · intro hle
      have hfull := RAREPricing.Dev.Basic.R_full M p hp x hx hle
      refine ⟨fun j => hfull j, fun j => ?_⟩
      unfold revenue; simp [hfull j, nu]
    · intro hle
      have := RAREPricing.Dev.Basic.R_total M p hp x hx
      simp only [nu, beta] at *
      rw [this, min_eq_left hle]; simp
  | nonrivalrous =>
    refine ⟨?_, ?_, ?_⟩
    · intro j
      unfold revenue
      have hs : ∑ i, x i j ≤ n := by
        calc ∑ i, x i j ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => (hx i).1.1.2 j
          _ = n := by simp
      simp only [nu]
      nlinarith [(show (0:ℝ) ≤ p j from hp j)]
    · intro hle
      have hone := RAREPricing.Dev.Basic.nr_full M p hp x hx hle
      refine ⟨fun j => ?_, fun j => ?_⟩
      · simp [hone, nu]
      · unfold revenue; simp [hone, nu, mul_comm]
    · intro hle
      rw [RAREPricing.Dev.Basic.totalRevenue_eq]
      simp only [nu, beta] at *
      calc (n : ℝ) * M.bmin = ∑ _i : Fin n, M.bmin := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          rw [RAREPricing.Dev.Basic.nr_cost M p hp i (x i) (hx i)]
          exact le_min (Finset.inf'_le _ (Finset.mem_univ i)) hle

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_observation_4 := @RAREPricing.Existence.chk_observation_4
