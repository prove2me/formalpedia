-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.norm_constantCoeff_eq_one_of_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:06.630808+00:00
-- url     : https://prove2.me/submissions/71ee3139-34bd-49cf-9575-023a5edd4b12

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_7e.hex_9b.Thm_GlobalTheory_BK_Cycle_DomTerm_unique
import Theorems.hex_b8.hex_1b.Thm_GlobalTheory_BK_Cycle_DomTerm_mul
import Theorems.hex_1f.hex_45.Thm_GlobalTheory_BK_Cycle_DomTerm_pow
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_BK_Cycle_exists_domTerm_one
import Theorems.hex_4b.hex_c7.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_mul
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_BK_Cycle_coeff_E
import Theorems.hex_f0.hex_e3.Thm_GlobalTheory_BK_Cycle_domTerm_E_one
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_BK_Cycle_norm_constantCoeff_of_dvd
import Theorems.hex_42.hex_1d.Thm_GlobalTheory_BK_Cycle_order_frob
import Theorems.hex_56.hex_41.Thm_GlobalTheory_BK_Cycle_order_eq_zero_of_ne
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_BK_Cycle_sum_sub_one
import Theorems.hex_a9.hex_d9.Thm_GlobalTheory_BK_Cycle_eq_zero_of_sum_eq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution (K : Type) [NormedField K] [IsUltrametricDist K]
    (l e a M N : ℕ) [Fact l.Prime] [NeZero a] (he : 0 < e) (hl0 : (l : K) ≠ 0)
    (hl : ‖(l : K)‖ < 1) (Δ k k' : ZMod a → K⟦X⟧) (hΔ : ∀ τ n, ‖coeff n (Δ τ)‖ ≤ 1)
    (hΔ1 : ∀ τ, ∃ n, ‖coeff n (Δ τ)‖ = 1) (hk : ∀ τ n, ‖coeff n (k τ)‖ ≤ 1)
    (hk' : ∀ τ n, ‖coeff n (k' τ)‖ ≤ 1) (hkk : ∀ τ, k τ * k' τ = E K l e ^ N)
    (hcyc : ∀ τ, Δ τ * k τ = E K l e ^ M * frob K l (Δ (τ - 1))) (τ : ZMod a) :
    ‖constantCoeff (Δ τ)‖ = 1 := by
  classical
  have hlpos : 0 < ‖(l : K)‖ := norm_pos_iff.mpr hl0
  obtain ⟨r, hr, hr1, hre⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ e = ‖(l : K)‖ :=
    ⟨‖(l : K)‖ ^ ((e : ℝ)⁻¹), Real.rpow_pos_of_pos hlpos _,
      Real.rpow_lt_one (norm_nonneg _) hl (inv_pos.mpr (Nat.cast_pos.mpr he)),
      Real.rpow_inv_natCast_pow (norm_nonneg _) he.ne'⟩

  have hEpow : ∀ n, DomTerm 1 (E K l e ^ n) (e * n) 1 := fun n => by
    have hx := (domTerm_E_one (K := K) he hl).pow one_pos n
    rwa [one_pow] at hx
  choose δ hδ using fun σ => exists_domTerm_one (hΔ σ) (hΔ1 σ)
  choose κ hκ using fun σ =>
    exists_domTerm_of_mul (j := e * N) (hk σ) (hk' σ) (by rw [hkk σ]; exact hEpow N)
  have hdeg : ∀ σ, δ σ + κ σ = e * M + l * δ (σ - 1) := fun σ => by
    have h1 := (hδ σ).mul one_pos (hκ σ)
    have h2 := (hEpow M).mul one_pos ((hδ (σ - 1)).frob l)
    rw [hcyc σ] at h1
    exact (h1.unique h2).1

  have hE0 : constantCoeff (E K l e) = (l : K) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_E l e 0 he, if_neg he.ne, if_pos rfl]
  have hEord : ∀ n, (E K l e ^ n).order = (0 : ℕ) := fun n => by
    apply order_eq_zero_of_ne
    rw [map_pow, hE0]
    exact pow_ne_zero _ hl0
  have hkord : ∀ σ, (k σ).order = (0 : ℕ) := fun σ => by
    have h := order_mul (k σ) (k' σ)
    rw [hkk σ, hEord N, Nat.cast_zero] at h
    rw [Nat.cast_zero]
    exact (add_eq_zero.mp h.symm).1
  have hΔne : ∀ σ, Δ σ ≠ 0 := fun σ h0 => by
    obtain ⟨n, hn⟩ := hΔ1 σ
    rw [h0, map_zero, norm_zero] at hn
    exact zero_ne_one hn
  choose o ho using fun σ => ENat.ne_top_iff_exists.mp (mt order_eq_top.mp (hΔne σ))
  have hord : ∀ σ, o σ = l * o (σ - 1) := fun σ => by
    have h := congrArg order (hcyc σ)
    rw [order_mul, order_mul, hkord σ, hEord M, ← ho σ, order_frob l (ho (σ - 1)).symm] at h
    simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_inj] at h
    exact h
  have hsum_o : ∑ σ, o σ = l * ∑ σ, o σ :=
    calc ∑ σ, o σ = ∑ σ, l * o (σ - 1) := Finset.sum_congr rfl fun σ _ => hord σ
      _ = ∑ σ, l * o σ := sum_sub_one (fun σ => l * o σ)
      _ = l * ∑ σ, o σ := (Finset.mul_sum _ _ _).symm
  have hc0 : ∀ σ, constantCoeff (Δ σ) ≠ 0 := fun σ => by
    have hx := ho σ
    rw [eq_zero_of_sum_eq_mul (Fact.out : l.Prime).one_lt o hsum_o σ] at hx
    have h2 := (order_eq_nat.mp hx.symm).1
    rwa [coeff_zero_eq_constantCoeff_apply] at h2

  have hF0 : ∀ F : K⟦X⟧, constantCoeff (frob K l F) = constantCoeff F := fun F => by
    rw [frob, constantCoeff_expand]
  have hkn : ∀ σ, ‖constantCoeff (k σ)‖ = r ^ κ σ := fun σ =>
    norm_constantCoeff_of_dvd he hr hr1 hre (hk σ) (hk' σ) (hkk σ) (hκ σ)
  have hcc : ∀ σ, ‖constantCoeff (Δ σ)‖ * r ^ κ σ =
      (r ^ e) ^ M * ‖constantCoeff (Δ (σ - 1))‖ := fun σ => by
    have h := congrArg (fun F => ‖constantCoeff F‖) (hcyc σ)
    simp only [map_mul, map_pow, norm_mul, norm_pow, hE0, hF0] at h
    rw [← hkn σ, hre]
    exact h
  have hP : 0 < ∏ σ, ‖constantCoeff (Δ σ)‖ :=
    Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hc0 σ)
  have hprod : (∏ σ, ‖constantCoeff (Δ σ)‖) * r ^ (∑ σ, κ σ) =
      (∏ σ, ‖constantCoeff (Δ σ)‖) * r ^ (e * M * a) :=
    calc (∏ σ, ‖constantCoeff (Δ σ)‖) * r ^ (∑ σ, κ σ)
        = ∏ σ, (‖constantCoeff (Δ σ)‖ * r ^ κ σ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ = ∏ σ, ((r ^ e) ^ M * ‖constantCoeff (Δ (σ - 1))‖) :=
          Finset.prod_congr rfl fun σ _ => hcc σ
      _ = ((r ^ e) ^ M) ^ a * ∏ σ, ‖constantCoeff (Δ (σ - 1))‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
      _ = ((r ^ e) ^ M) ^ a * ∏ σ, ‖constantCoeff (Δ σ)‖ := by
          rw [Fintype.prod_equiv (Equiv.subRight (1 : ZMod a))
            (fun σ => ‖constantCoeff (Δ (σ - 1))‖) (fun σ => ‖constantCoeff (Δ σ)‖) (fun _ => rfl)]
      _ = (∏ σ, ‖constantCoeff (Δ σ)‖) * r ^ (e * M * a) := by ring
  have hsumκ : ∑ σ, κ σ = e * M * a :=
    pow_right_injective₀ hr hr1.ne (mul_left_cancel₀ hP.ne' hprod)

  have hsumδ : ∑ σ, δ σ = l * ∑ σ, δ σ := by
    have h : ∑ σ, (δ σ + κ σ) = ∑ σ, (e * M + l * δ (σ - 1)) :=
      Finset.sum_congr rfl fun σ _ => hdeg σ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul, ← Finset.mul_sum, sum_sub_one δ, hsumκ, mul_comm (e * M) a,
      add_comm (a * (e * M))] at h
    exact Nat.add_right_cancel h
  have hδ0 := eq_zero_of_sum_eq_mul (Fact.out : l.Prime).one_lt δ hsumδ τ
  have hx := (hδ τ).2.1
  rwa [hδ0, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] at hx
end GlobalTheory.BK.Cycle
