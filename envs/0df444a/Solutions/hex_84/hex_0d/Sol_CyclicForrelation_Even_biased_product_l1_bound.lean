-- Prove2me | solution 1 for CyclicForrelation.Even.biased_product_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:29.751134+00:00
-- url     : https://prove2.me/submissions/a8186102-919c-41c9-ae59-9f15c2944d49

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

open CyclicForrelation.Even

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε : 0 ≤ ε)
    (hε4 : 4 * ε ≤ 1) :
    ∑ b : ι → Bool, |(∏ i, (1 + 4 * ε * signValue (b i)) / 2) -
        ∏ i, (1 - 4 * ε * signValue (b i)) / 2| ≤
      8 * ε * Real.sqrt (Fintype.card ι : ℝ) := by
  classical
  set M : ℕ := Fintype.card ι with hM
  set P : Bool → ℝ := fun x => (1 + 4 * ε * signValue x) / 2 with hP
  set Q : Bool → ℝ := fun x => (1 - 4 * ε * signValue x) / 2 with hQ
  have hPnn : ∀ x, 0 ≤ P x := by
    intro x; cases x <;> simp [hP, signValue] <;> linarith
  have hQnn : ∀ x, 0 ≤ Q x := by
    intro x; cases x <;> simp [hQ, signValue] <;> linarith
  set α : Bool → ℝ := fun x => Real.sqrt (P x) with hα
  set β : Bool → ℝ := fun x => Real.sqrt (Q x) with hβ
  have hαnn : ∀ x, 0 ≤ α x := fun x => Real.sqrt_nonneg _
  have hβnn : ∀ x, 0 ≤ β x := fun x => Real.sqrt_nonneg _
  have hα2 : ∀ x, α x ^ 2 = P x := fun x => Real.sq_sqrt (hPnn x)
  have hβ2 : ∀ x, β x ^ 2 = Q x := fun x => Real.sq_sqrt (hQnn x)
  set c : ℝ := Real.sqrt (1 - 16 * ε ^ 2) with hc
  have h16 : 0 ≤ 1 - 16 * ε ^ 2 := by nlinarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - 16 * ε ^ 2 := Real.sq_sqrt h16
  have hαβ : ∀ x, α x * β x = c / 2 := by
    intro x
    rw [hα, hβ, ← Real.sqrt_mul (hPnn x)]
    have : P x * Q x = (1 - 16 * ε ^ 2) / 4 := by
      cases x <;> simp [hP, hQ, signValue] <;> ring
    rw [this, Real.sqrt_div h16, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  set u : (ι → Bool) → ℝ := fun b => ∏ i, α (b i) with hu
  set v : (ι → Bool) → ℝ := fun b => ∏ i, β (b i) with hv
  have hunn : ∀ b, 0 ≤ u b := fun b => Finset.prod_nonneg (fun i _ => hαnn _)
  have hvnn : ∀ b, 0 ≤ v b := fun b => Finset.prod_nonneg (fun i _ => hβnn _)
  have hu2 : ∀ b, u b ^ 2 = ∏ i, P (b i) := by
    intro b; rw [hu]; simp only; rw [← Finset.prod_pow]; simp [hα2]
  have hv2 : ∀ b, v b ^ 2 = ∏ i, Q (b i) := by
    intro b; rw [hv]; simp only; rw [← Finset.prod_pow]; simp [hβ2]
  -- the three Gram sums
  have sumP : ∑ b : ι → Bool, ∏ i, P (b i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ι) x => P x)]
    have : ∑ x, P x = 1 := by simp [hP, signValue]; ring
    rw [Finset.prod_const, this, one_pow]
  have sumQ : ∑ b : ι → Bool, ∏ i, Q (b i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ι) x => Q x)]
    have : ∑ x, Q x = 1 := by simp [hQ, signValue]; ring
    rw [Finset.prod_const, this, one_pow]
  have sumUV : ∑ b : ι → Bool, u b * v b = c ^ M := by
    have : ∀ b : ι → Bool, u b * v b = ∏ i, (α (b i) * β (b i)) := by
      intro b; rw [hu, hv]; simp only; rw [Finset.prod_mul_distrib]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (_ : ι) x => α x * β x)]
    have : ∑ x, α x * β x = c := by simp [hαβ]; ring
    rw [Finset.prod_const, this, Finset.card_univ]
  -- Cauchy–Schwarz
  have hpt : ∀ b, |(∏ i, (1 + 4 * ε * signValue (b i)) / 2) -
        ∏ i, (1 - 4 * ε * signValue (b i)) / 2| = |u b - v b| * (u b + v b) := by
    intro b
    have e1 : (∏ i, (1 + 4 * ε * signValue (b i)) / 2) = u b ^ 2 := (hu2 b).symm
    have e2 : (∏ i, (1 - 4 * ε * signValue (b i)) / 2) = v b ^ 2 := (hv2 b).symm
    rw [e1, e2, show u b ^ 2 - v b ^ 2 = (u b - v b) * (u b + v b) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hunn b) (hvnn b))]
  simp_rw [hpt]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => |u b - v b|) (fun b => u b + v b)
  have hA : ∑ b : ι → Bool, |u b - v b| ^ 2 = 2 - 2 * c ^ M := by
    have : ∀ b, |u b - v b| ^ 2 = u b ^ 2 + v b ^ 2 - 2 * (u b * v b) := by
      intro b; rw [sq_abs]; ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu2, hv2,
      sumP, sumQ, sumUV]
    ring
  have hB : ∑ b : ι → Bool, (u b + v b) ^ 2 = 2 + 2 * c ^ M := by
    have : ∀ b, (u b + v b) ^ 2 = u b ^ 2 + v b ^ 2 + 2 * (u b * v b) := by
      intro b; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hu2, hv2, sumP, sumQ, sumUV]
    ring
  rw [hA, hB] at hCS
  have hcM0 : 0 ≤ c ^ M := pow_nonneg hc0 M
  have hcM1 : c ^ M ≤ 1 := by
    apply pow_le_one₀ hc0
    rw [hc, Real.sqrt_le_one]; nlinarith
  have hbern : 1 - 16 * ε ^ 2 * M ≤ (c ^ M) ^ 2 := by
    have hcc : (c ^ M) ^ 2 = (1 - 16 * ε ^ 2) ^ M := by
      rw [← pow_mul, mul_comm, pow_mul, hc2]
    rw [hcc]
    have := one_add_mul_le_pow (a := -(16 * ε ^ 2)) (by nlinarith) M
    rw [← sub_eq_add_neg] at this
    linarith
  have hprod : Real.sqrt (2 - 2 * c ^ M) * Real.sqrt (2 + 2 * c ^ M) ≤
      8 * ε * Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_mul (by linarith)]
    have h8 : 8 * ε * Real.sqrt (M : ℝ) = Real.sqrt ((8 * ε) ^ 2 * M) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h8]
    apply Real.sqrt_le_sqrt
    nlinarith
  linarith
