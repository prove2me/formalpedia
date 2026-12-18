-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_factor_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:03:42.628885+00:00
-- url     : https://prove2.me/submissions/ada2b333-76da-4c1a-809e-e33a6a961547

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_c6.hex_a0.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_factor
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth
import Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1

open CarbonPricingTraffic in
theorem solution (d : ℝ) (hd : 0 < d) :
    let C : FunctionClass := fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)
    priceOfStability C = ENNReal.ofReal (1 / (1 - betaFn d)) ∧
      implementabilityFactor C = ENNReal.ofReal (1 / (1 - betaFn d)) ∧
      smoothnessBound C = ENNReal.ofReal (1 / (1 - betaFn d)) := by
  intro C
  obtain ⟨hσ, hR⟩ := corollary_4_3_polynomial_factor d hd.le
  have hC : IsContinuousClass C := by
    rintro N c ⟨E, hE, δ, K, a, hδ, hK, ha, rfl⟩
    have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd.le hK a ha
    refine ⟨Continuous.continuousOn (continuous_pi fun k => ?_), hsm.2.2.2.1⟩
    refine continuous_finsetSum _ fun κ hκ => continuous_finsetSum _ fun e _ => ?_
    refine continuous_const.mul (continuous_const.mul ?_)
    exact (Real.continuous_rpow_const (hK κ hκ).1).comp
      (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l))
  have hP := proposition_3_1 C hC
  -- real-analytic facts about the optimum of Pigou's network with cost `x^d`
  have hd0 : d ≠ 0 := hd.ne'
  have hd1 : (1 : ℝ) ≤ d + 1 := by linarith
  have hd1p : (0 : ℝ) < d + 1 := by linarith
  set xs : ℝ := (d + 1) ^ (-1 / d) with hxs
  have hxs0 : 0 < xs := Real.rpow_pos_of_pos hd1p _
  have hxs1 : xs ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by
    have : 0 < 1 / d := by positivity
    rw [neg_div]; linarith)
  have hxsd : xs ^ d = (d + 1)⁻¹ := by
    rw [hxs, ← Real.rpow_mul hd1p.le, div_mul_cancel₀ _ hd0, Real.rpow_neg_one]
  have hβ : betaFn d = d * xs / (d + 1) := by
    unfold betaFn
    rw [if_neg hd0]
    have e1 : (d + 1) ^ ((d + 1) / d) = (d + 1) * (d + 1) ^ (1 / d) := by
      rw [add_div, div_self hd0, Real.rpow_add hd1p, Real.rpow_one]
    have e2 : xs = ((d + 1) ^ (1 / d))⁻¹ := by
      rw [hxs, neg_div, Real.rpow_neg hd1p.le]
    rw [e1, e2]
    have : 0 < (d + 1) ^ (1 / d) := Real.rpow_pos_of_pos hd1p _
    field_simp
  have hβ1 : 0 < 1 - betaFn d := by
    rw [hβ]
    have : d * xs / (d + 1) < 1 := by
      rw [div_lt_one hd1p]; nlinarith
    linarith
  -- the Pigou instance
  have hPoS : ENNReal.ofReal (1 / (1 - betaFn d)) ≤ priceOfStability C := by
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let δ : Fin 2 → N.Path → ℝ := fun e k => if e = k.2 then 1 else 0
    let a : ℝ → Fin 2 → ℝ := fun κ e => if e = 0 then (if κ = d then 1 else 0) else
      (if κ = 0 then 1 else 0)
    let K : Finset ℝ := {0, d}
    let c : N.Flow → N.Flow := fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)
    have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
      intro f
      rw [Fintype.sum_sigma, Fintype.sum_unique]
      exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
    have f10 : ((1 : Fin 2) ≠ 0) := by decide
    have f01 : ((0 : Fin 2) ≠ 1) := by decide
    have hK2 : ∀ f : ℝ → ℝ, ∑ κ ∈ K, f κ = f 0 + f d := fun f =>
      Finset.sum_pair (Ne.symm hd0)
    have hl0 : ∀ x : N.Flow, ∑ l, δ 0 l * x l = x ⟨(), 0⟩ := by
      intro x; rw [hsum]; simp [δ, f01]
    have hl1 : ∀ x : N.Flow, ∑ l, δ 1 l * x l = x ⟨(), 1⟩ := by
      intro x; rw [hsum]; simp [δ, f10]
    have hc0 : ∀ x : N.Flow, c x ⟨(), 0⟩ = x ⟨(), 0⟩ ^ d := by
      intro x
      simp only [c, hK2, Fin.sum_univ_two, hl0, hl1]
      simp [δ, a, f10, f01, hd0, Ne.symm hd0]
    have hc1 : ∀ x : N.Flow, c x ⟨(), 1⟩ = 1 := by
      intro x
      simp only [c, hK2, Fin.sum_univ_two, hl0, hl1]
      simp [δ, a, f10, f01, hd0, Ne.symm hd0]
    have hmem : C N c := by
      refine ⟨Fin 2, inferInstance, δ, K, a, fun e k => ?_, fun κ hκ => ?_, fun κ e => ?_, rfl⟩
      · simp only [δ]; split_ifs <;> norm_num
      · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hκ
        rcases hκ with h | h <;> subst h <;> constructor <;> linarith
      · simp only [a]; split_ifs <;> norm_num
    have htt : ∀ x : N.Flow, totalTravel c x = x ⟨(), 0⟩ ^ d * x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
      intro x; unfold totalTravel; rw [hsum, hc0, hc1, one_mul]
    have hfe : ∀ x ∈ N.feasible, x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
      intro x hx; have := hx.2 (); rw [Fin.sum_univ_two] at this; exact this
    have hnum : ENNReal.ofReal 1 ≤ ⨅ (x : N.Flow) (_ : N.IsWardrop c x),
        ENNReal.ofReal (totalTravel c x) := by
      refine le_iInf₂ fun x hx => ?_
      have hf := hfe x hx.1
      have h1 : x ⟨(), 1⟩ = 0 := by
        by_contra hne
        have hpos : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne (hx.1.1 ⟨(), 1⟩) (Ne.symm hne)
        have := hx.2 () 1 0 hpos
        rw [hc0, hc1] at this
        have hlt : x ⟨(), 0⟩ ^ d < 1 :=
          Real.rpow_lt_one (hx.1.1 ⟨(), 0⟩) (by linarith) hd
        linarith
      rw [htt, h1]
      have h0 : x ⟨(), 0⟩ = 1 := by linarith
      rw [h0, Real.one_rpow]; norm_num
    let xo : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then xs else 1 - xs
    have hxo : xo ∈ N.feasible := by
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · simp only [xo]; split_ifs <;> linarith
      · rw [Fin.sum_univ_two]; simp [xo, f10]; rfl
    have hden : (⨅ (x : N.Flow) (_ : x ∈ N.feasible), ENNReal.ofReal (totalTravel c x)) ≤
        ENNReal.ofReal (1 - betaFn d) := by
      refine (iInf₂_le xo hxo).trans (le_of_eq ?_)
      congr 1
      rw [htt]
      simp only [xo, f10, if_true, if_false]
      rw [hxsd, hβ]
      field_simp
      ring
    unfold priceOfStability
    refine le_iSup_of_le N (le_iSup_of_le c (le_iSup_of_le hmem ?_))
    calc ENNReal.ofReal (1 / (1 - betaFn d)) = ENNReal.ofReal 1 / ENNReal.ofReal (1 - betaFn d) := by
          rw [← ENNReal.ofReal_div_of_pos hβ1]
      _ ≤ _ := ENNReal.div_le_div hnum hden
  refine ⟨le_antisymm (hP.trans (hσ.trans hR)) hPoS,
    le_antisymm (hσ.trans hR) (hPoS.trans hP), le_antisymm hR (hPoS.trans (hP.trans hσ))⟩
