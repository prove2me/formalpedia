-- Prove2me | solution 1 for SublinearPauli.Fidelity.biased_norm_graph_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:11:52.556545+00:00
-- url     : https://prove2.me/submissions/47c1f2ff-6de4-4b92-9ea4-21734e24dc38

import Mathlib
import Theorems.hex_05.hex_82.Thm_SublinearPauli_Fidelity_biased_norm_expansion

open ClassicalShadow.Linear
open SublinearPauli.Fidelity

theorem solution {N : ℕ} (ρ σ : Op N)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    biasedNorm σ ρ ≤
      Real.sqrt (energyE γ ρ ^ (1 + γ) * energyW γ σ ^ (1 - γ) / (2 : ℝ) ^ N) := by
  rw [biased_norm_expansion σ ρ]
  set r : ℝ := 2 / (1 + γ) with hr
  set s : ℝ := 2 / (1 - γ) with hs
  have h1γ : 0 < 1 + γ := by linarith
  have h1γ' : 0 < 1 - γ := by linarith
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ h1γ]; linarith
  have hrpos : 0 < r := by linarith
  have hspos : 0 < s := by rw [hs]; positivity
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr1, hr, hs]
    have hne : 2 / (1 + γ) - 1 ≠ 0 := by
      have : 2 / (1 + γ) - 1 = (1 - γ) / (1 + γ) := by field_simp; ring
      rw [this]; positivity
    rw [eq_div_iff hne]
    field_simp
    ring
  -- weights
  let wt : PauliString N × PauliString N → ℝ := fun i =>
    if Compatible i.1 i.2 then 1 / (3 : ℝ) ^ (N - weight (inter i.1 i.2)) else 0
  have hwt : ∀ i, 0 ≤ wt i := by
    intro i; simp only [wt]; split_ifs <;> positivity
  let f : PauliString N × PauliString N → ℝ := fun i =>
    wt i ^ r⁻¹ * (|coeff ρ i.1| * |coeff ρ i.2|)
  let g : PauliString N × PauliString N → ℝ := fun i =>
    wt i ^ s⁻¹ * |coeff σ (SublinearPauli.Fidelity.symmDiff i.1 i.2)|
  have hf : ∀ i, 0 ≤ f i := fun i => by simp only [f]; have := hwt i; positivity
  have hg : ∀ i, 0 ≤ g i := fun i => by simp only [g]; have := hwt i; positivity
  have hfg : ∀ i, wt i * (|coeff ρ i.1| * |coeff ρ i.2| *
      |coeff σ (SublinearPauli.Fidelity.symmDiff i.1 i.2)|) = f i * g i := by
    intro i
    simp only [f, g]
    have hw := hwt i
    have : wt i = wt i ^ r⁻¹ * wt i ^ s⁻¹ := by
      rw [← Real.rpow_add' hw]
      · rw [hrs.inv_add_inv_eq_one, Real.rpow_one]
      · rw [hrs.inv_add_inv_eq_one]; norm_num
    conv_lhs => rw [this]
    ring
  have hfr : ∀ i, |f i| ^ r = wt i * (|coeff ρ i.1| ^ r * |coeff ρ i.2| ^ r) := by
    intro i
    rw [abs_of_nonneg (hf i)]
    simp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (hwt i) _) (by positivity),
      Real.rpow_inv_rpow (hwt i) hrpos.ne', Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hgs : ∀ i, |g i| ^ s = wt i * |coeff σ (SublinearPauli.Fidelity.symmDiff i.1 i.2)| ^ s := by
    intro i
    rw [abs_of_nonneg (hg i)]
    simp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hwt i) _) (abs_nonneg _),
      Real.rpow_inv_rpow (hwt i) hspos.ne']
  have hE : ∑ i : PauliString N × PauliString N, |f i| ^ r = energyE γ ρ := by
    simp_rw [hfr]
    rw [Fintype.sum_prod_type]
    unfold energyE
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun Q' _ => ?_
    simp only [wt]
    split_ifs <;> simp [hr]; ring
  have hW : ∑ i : PauliString N × PauliString N, |g i| ^ s = energyW γ σ := by
    simp_rw [hgs]
    rw [Fintype.sum_prod_type]
    unfold energyW
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun Q' _ => ?_
    simp only [wt]
    split_ifs <;> simp [hs]; ring
  have hEnn : 0 ≤ energyE γ ρ := by rw [← hE]; positivity
  have hWnn : 0 ≤ energyW γ σ := by rw [← hW]; positivity
  -- termwise bound
  have hsum : (∑ Q : PauliString N, ∑ Q' : PauliString N,
        if Compatible Q Q' then
          coeff ρ Q * coeff ρ Q' * coeff σ (SublinearPauli.Fidelity.symmDiff Q Q') /
            (3 : ℝ) ^ (N - weight (inter Q Q'))
        else 0) ≤ ∑ i : PauliString N × PauliString N, f i * g i := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hfg i]
    simp only [wt]
    split_ifs with hc
    · rw [div_eq_mul_one_div, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← abs_mul, ← abs_mul]
      exact le_abs_self _
    · simp
  have hhold := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (PauliString N × PauliString N)) f g hrs
  rw [hE, hW] at hhold
  -- final arithmetic
  have hinvr : 1 / r = (1 + γ) / 2 := by rw [hr]; field_simp
  have hinvs : 1 / s = (1 - γ) / 2 := by rw [hs]; field_simp
  rw [hinvr, hinvs] at hhold
  have hsq : Real.sqrt (energyE γ ρ ^ (1 + γ) * energyW γ σ ^ (1 - γ) / (2 : ℝ) ^ N) =
      (1 / Real.sqrt ((2 : ℝ) ^ N)) *
        (energyE γ ρ ^ ((1 + γ) / 2) * energyW γ σ ^ ((1 - γ) / 2)) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (Real.rpow_nonneg hEnn _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hEnn, ← Real.rpow_mul hWnn]
    field_simp
  rw [hsq]
  apply mul_le_mul_of_nonneg_left (hsum.trans hhold) (by positivity)
