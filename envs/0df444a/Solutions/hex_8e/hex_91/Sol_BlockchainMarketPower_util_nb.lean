-- Prove2me | solution 1 for BlockchainMarketPower.util_nb
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:51:21.209967+00:00
-- url     : https://prove2.me/submissions/802a5721-17d7-43ed-ba6b-94b56ddc69fb

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

namespace BMPUtilAux
open BlockchainMarketPower

lemma expect_all {N : ℕ} (θ : ℝ) (S : Finset (Fin N)) :
    bernoulliExpect θ (fun b => if ∀ i ∈ S, b i = true then (1:ℝ) else 0) = θ ^ S.card := by
  unfold bernoulliExpect bernoulliWeight
  have h : ∀ b : Fin N → Bool,
      (∏ j, if b j then θ else 1 - θ) * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0)
        = ∏ j, ((if b j then θ else 1 - θ) * (if j ∈ S then (if b j then 1 else 0) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
    congr 1; split_ifs <;> rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (j : Fin N) (v : Bool) =>
    (if v then θ else 1 - θ) * (if j ∈ S then (if v then (1:ℝ) else 0) else 1))]
  have h2 : ∀ j : Fin N, (∑ v : Bool, (if v then θ else 1 - θ) *
      (if j ∈ S then (if v then (1:ℝ) else 0) else 1)) = if j ∈ S then θ else 1 := by
    intro j; split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma expect_smul {N : ℕ} (θ c : ℝ) (X : (Fin N → Bool) → ℝ) :
    bernoulliExpect θ (fun b => c * X b) = c * bernoulliExpect θ X := by
  unfold bernoulliExpect; rw [Finset.mul_sum]; congr 1; ext b; ring

lemma expect_zero {N : ℕ} (θ : ℝ) : bernoulliExpect θ (fun _ : Fin N → Bool => (0:ℝ)) = 0 := by
  simp [bernoulliExpect]

lemma mv_zero {N : ℕ} (γ θ : ℝ) : meanVariance γ θ (fun _ : Fin N → Bool => (0:ℝ)) = 0 := by
  simp [meanVariance, bernoulliVar, bernoulliExpect]

/-- Mean-variance of `c` times the indicator that all of `S` are good. -/
lemma mv_all {N : ℕ} (γ θ c : ℝ) (S : Finset (Fin N)) :
    meanVariance γ θ (fun b => c * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0)) =
      c * θ ^ S.card - γ / 2 * (c ^ 2 * θ ^ S.card - (c * θ ^ S.card) ^ 2) := by
  unfold meanVariance bernoulliVar
  have hsq : (fun b : Fin N → Bool => (c * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0)) ^ 2) =
      fun b => c ^ 2 * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0) := by
    ext b; split_ifs <;> ring
  rw [hsq, expect_smul, expect_smul, expect_all]

lemma sqrt_sq_of {s : ℝ} (hs : 0 ≤ s) : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs

/-- At a symmetric effort with best-response slope `A ∈ [0, 1]`, `√e = A`. -/
lemma theta_eq (r : Regime) (n : ℕ) (Ψ e A : ℝ) (h : IsSymEffort r n Ψ e)
    (hA : ∀ e', supplierProfit r n Ψ e' e = Real.sqrt e' * A - e' / 2)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) : Real.sqrt e = A := by
  obtain ⟨⟨he0, he1⟩, hmax⟩ := h
  have := hmax (A ^ 2) ⟨by positivity, by nlinarith⟩
  rw [hA, hA, sqrt_sq_of hA0] at this
  have hs : Real.sqrt e ^ 2 = e := Real.sq_sqrt he0
  nlinarith [sq_nonneg (Real.sqrt e - A)]

lemma profit_nb (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .NB n Ψ e' e = Real.sqrt e' * (Real.sqrt e ^ (n - 1) * Ψ) - e' / 2 := by
  simp [supplierProfit, noRecallProb, rho]; ring

lemma profit_b (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .B n Ψ e' e = Real.sqrt e' * Ψ - e' / 2 := by
  simp [supplierProfit, noRecallProb, rho]

/-- Demand is `1/2` up to the price `2a - 1` and `0` above it. -/
lemma demandAt_eq (v₀ a P : ℝ) (q : Bool) (ha : 1 / 2 < a) (hP : 0 ≤ P) :
    demandAt v₀ a q P = 1 / 2 * (if P ≤ 2 * a - 1 then 1 else 0) := by
  have hce : ∀ t sig : Bool, condExpectedValue v₀ a t sig =
      if sig = t then v₀ + (2 * a - 1) else v₀ + (1 - 2 * a) := by
    intro t sig
    unfold condExpectedValue jointWeight signalLaw consumerValue
    cases t <;> cases sig <;> simp <;> ring
  unfold demandAt
  simp only [hce]
  cases q <;> simp [signalLaw] <;> split_ifs <;> linarith

lemma theta_mem (e : ℝ) (he : e ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ Real.sqrt e ∧ Real.sqrt e ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr he.2⟩

lemma one_sub_rho (e : ℝ) : 1 - rho e = Real.sqrt e := by simp [rho]

lemma util_of_not_accepts {N : ℕ} (p : Params N) (σ : Strategy N) (r : Regime) (q : Bool)
    (x : Order N) (h : ¬ Accepts r x.Ξ.card x.Ψ (σ.effortAt r x)) : p.util σ r q x = 0 := by
  unfold Params.util Strategy.accepted
  simp only [h, if_false]
  have : p.profit r q x ∅ = fun _ => 0 := by ext b; simp [Params.profit]
  rw [this, mv_zero]

lemma util_of_empty {N : ℕ} (p : Params N) (σ : Strategy N) (r : Regime) (q : Bool)
    (x : Order N) (h : x.Ξ = ∅) : p.util σ r q x = 0 := by
  unfold Params.util Strategy.accepted
  have : ∀ Γ, Γ ⊆ x.Ξ → p.profit r q x Γ = fun _ => 0 := by
    intro Γ hΓ; rw [h, Finset.subset_empty] at hΓ; subst hΓ; ext b; simp [Params.profit]
  split_ifs
  · rw [this _ subset_rfl, mv_zero]
  · rw [this _ (Finset.empty_subset _), mv_zero]

/-- Utility without blockchain when the order is accepted. -/
lemma util_nb_acc {N : ℕ} (p : Params N) (σ : Strategy N) (q : Bool) (x : Order N)
    (h : Accepts .NB x.Ξ.card x.Ψ (σ.effortAt .NB x)) (hne : x.Ξ.Nonempty) :
    p.util σ .NB q x =
      (x.P - x.Ψ) * p.demand .NB q x.P * Real.sqrt (σ.effortAt .NB x) ^ x.Ξ.card
        - p.γ / 2 * (((x.P - x.Ψ) * p.demand .NB q x.P) ^ 2 *
            Real.sqrt (σ.effortAt .NB x) ^ x.Ξ.card
          - ((x.P - x.Ψ) * p.demand .NB q x.P * Real.sqrt (σ.effortAt .NB x) ^ x.Ξ.card) ^ 2) := by
  unfold Params.util Strategy.accepted
  rw [if_pos h, one_sub_rho]
  have hk : (x.Ξ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have : p.profit .NB q x x.Ξ = fun b => ((x.P - x.Ψ) * p.demand .NB q x.P) *
      (if ∀ i ∈ x.Ξ, b i = true then (1:ℝ) else 0) := by
    ext b
    simp only [Params.profit, noRecall, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [this, mv_all]

end BMPUtilAux

open BlockchainMarketPower BMPUtilAux

theorem solution {N : ℕ} (p : Params N) (σ : Strategy N) (hσ : σ.SuppliersRespond) (q : Bool)
    (x : Order N) (hx : x.Valid) :
    (x.Ξ.card = 1 ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * p.α - 1 →
        p.util σ .NB q x = f x.P x.Ψ p.γ) ∧
      (¬ (x.Ξ.card = 1 ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * p.α - 1) →
        p.util σ .NB q x ≤ 0) := by
  have hdem : p.demand .NB q x.P = 1 / 2 * (if x.P ≤ 2 * p.α - 1 then 1 else 0) :=
    demandAt_eq _ _ _ _ p.half_lt_α hx.1
  have hα1 := p.α_lt_one
  have hγ := p.γ_pos
  set e := σ.effortAt .NB x with he_def
  have hsym : x.Ξ.Nonempty → IsSymEffort .NB x.Ξ.card x.Ψ e := fun hne =>
    hσ .NB x.P x.Ψ x.Ξ hx.1 hx.2 hne
  constructor
  · rintro ⟨hk, hΨ0, hΨP, hP⟩
    have hne : x.Ξ.Nonempty := Finset.card_pos.mp (by omega)
    have hs := hsym hne
    have hθ := theta_eq .NB _ x.Ψ e (Real.sqrt e ^ (x.Ξ.card - 1) * x.Ψ) hs
      (fun e' => profit_nb _ _ _ _) (by rw [hk]; simp; linarith) (by rw [hk]; simp; linarith)
    rw [hk] at hθ; simp at hθ
    have he : e = x.Ψ ^ 2 := by rw [← hθ, Real.sq_sqrt hs.1.1]
    have hacc : Accepts .NB x.Ξ.card x.Ψ e := by
      unfold Accepts; rw [profit_nb, hk, hθ, he]; simp; nlinarith
    rw [util_nb_acc p σ q x hacc hne, hdem, if_pos hP, ← he_def, hθ, hk]
    unfold f; ring
  · intro hnot
    by_cases hne : x.Ξ.Nonempty
    swap
    · rw [util_of_empty p σ .NB q x (Finset.not_nonempty_iff_eq_empty.mp hne)]
    by_cases hacc : Accepts .NB x.Ξ.card x.Ψ e
    swap
    · rw [util_of_not_accepts p σ .NB q x hacc]
    have hs := hsym hne
    obtain ⟨hθ0, hθ1⟩ := theta_mem e hs.1
    have hc : (x.P - x.Ψ) * p.demand .NB q x.P ≤ 0 := by
      rw [hdem]
      by_cases hP : x.P ≤ 2 * p.α - 1
      swap
      · simp [hP]
      rw [if_pos hP]
      by_cases hΨP : x.Ψ < x.P
      swap
      · nlinarith
      exfalso
      have hΨ1 : x.Ψ < 1 := by linarith
      rcases eq_or_lt_of_le hx.2 with hΨ0 | hΨ0
      · unfold Accepts at hacc; rw [profit_nb, ← hΨ0] at hacc
        nlinarith [hs.1.1]
      have hk1 : x.Ξ.card ≠ 1 := fun hk => hnot ⟨hk, hΨ0, hΨP, hP⟩
      have hk2 : 2 ≤ x.Ξ.card := by have := hne.card_pos; omega
      have hpow : Real.sqrt e ^ (x.Ξ.card - 1) = Real.sqrt e * Real.sqrt e ^ (x.Ξ.card - 2) := by
        rw [← pow_succ']; congr 1; omega
      have hp2 : Real.sqrt e ^ (x.Ξ.card - 2) ≤ 1 := pow_le_one₀ hθ0 hθ1
      have hp2' : 0 ≤ Real.sqrt e ^ (x.Ξ.card - 2) := pow_nonneg hθ0 _
      have hA1 : Real.sqrt e ^ (x.Ξ.card - 1) * x.Ψ ≤ 1 := by
        rw [hpow]; nlinarith [mul_le_one₀ hθ1 hp2' hp2]
      have hθ := theta_eq .NB _ x.Ψ e (Real.sqrt e ^ (x.Ξ.card - 1) * x.Ψ) hs
        (fun e' => profit_nb _ _ _ _) (by positivity) hA1
      unfold Accepts at hacc; rw [profit_nb, ← hθ] at hacc
      have hee := Real.mul_self_sqrt hs.1.1
      rw [hpow] at hθ
      have hpos : 0 < Real.sqrt e := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp2 hpos.le]
    rw [util_nb_acc p σ q x hacc hne, ← he_def]
    have hπ0 : 0 ≤ Real.sqrt e ^ x.Ξ.card := pow_nonneg hθ0 _
    have hπ1 : Real.sqrt e ^ x.Ξ.card ≤ 1 := pow_le_one₀ hθ0 hθ1
    set c := (x.P - x.Ψ) * p.demand .NB q x.P
    set π := Real.sqrt e ^ x.Ξ.card
    have : 0 ≤ c ^ 2 * π - (c * π) ^ 2 := by
      have : c ^ 2 * π - (c * π) ^ 2 = c ^ 2 * (π * (1 - π)) := by ring
      rw [this]; apply mul_nonneg (sq_nonneg _); nlinarith
    nlinarith [mul_nonneg (le_of_lt hγ) this]
