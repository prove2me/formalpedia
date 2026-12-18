-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_1_bpr_carbon_poa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:31:25.090506+00:00
-- url     : https://prove2.me/submissions/04707e9f-0ba1-4b2a-9a2d-aa4a205d9dc8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_30.hex_a0.Thm_CarbonPricingTraffic_section_3_2_carbon_inclusive_poa

namespace CarbonPricingTraffic.BPRAux

lemma young45 (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 4 * v ≤ v ^ 5 + 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * u ^ 5 := by
  set s : ℝ := (5 : ℝ) ^ (-(1 / 4 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 4 / 5) (w₂ := 1 / 5)
    (p₁ := s * u ^ 5) (p₂ := 5 * v ^ 5) (by norm_num) (by norm_num)
    (mul_nonneg hs0.le (pow_nonneg hu 5)) (mul_nonneg (by norm_num) (pow_nonneg hv 5)) (by norm_num)
  have e1 : (s * u ^ 5) ^ (4 / 5 : ℝ) = s ^ (4 / 5 : ℝ) * u ^ 4 := by
    rw [Real.mul_rpow hs0.le (pow_nonneg hu 5)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num
  have e2 : (5 * v ^ 5) ^ (1 / 5 : ℝ) = (5 : ℝ) ^ (1 / 5 : ℝ) * v := by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hv 5)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num
  have e3 : s ^ (4 / 5 : ℝ) * (5 : ℝ) ^ (1 / 5 : ℝ) = 1 := by
    rw [hs, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  rw [e1, e2] at h
  have : u ^ 4 * v = s ^ (4 / 5 : ℝ) * u ^ 4 * ((5 : ℝ) ^ (1 / 5 : ℝ) * v) := by
    calc u ^ 4 * v = (s ^ (4 / 5 : ℝ) * (5 : ℝ) ^ (1 / 5 : ℝ)) * (u ^ 4 * v) := by rw [e3, one_mul]
      _ = _ := by ring
  rw [this]
  linarith

end CarbonPricingTraffic.BPRAux

open CarbonPricingTraffic CarbonPricingTraffic.BPRAux in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (A B C ge : E → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) (hC : ∀ e, 0 < C e) (hge : ∀ e, 0 ≤ ge e)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip =>
      ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * (load x e / C e) ^ 4)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let β : ℝ := 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))
    IsSmooth N τ 1 β ∧ ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤ 1 / (1 - β) * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by
  intro load τ g0 β
  let c : E → ℝ → ℝ := fun e z => A e * (1 + B e * (z / C e) ^ 4)
  have hexch : ∀ x y : N.Flow, ∑ ip, τ x ip * y ip = ∑ e, c e (load x e) * load y e := by
    intro x y
    show ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), c e (load x e)) * y ip = _
    simp only [Finset.sum_mul, Finset.sum_filter, load]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hβ0 : 0 ≤ β := by positivity
  have hs1 : (5 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hβ1 : β < 1 := by
    show 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) < 1
    linarith
  have hedge : ∀ e, ∀ z w : ℝ, 0 ≤ z → 0 ≤ w →
      c e z * w ≤ c e w * w + β * (c e z * z) := by
    intro e z w hz hw
    have hCe := hC e
    have hy := young45 (z / C e) (w / C e) (div_nonneg hz hCe.le) (div_nonneg hw hCe.le)
    have k1 : (z / C e) ^ 4 * w = C e * ((z / C e) ^ 4 * (w / C e)) := by
      field_simp
    have k2 : (w / C e) ^ 4 * w = C e * (w / C e) ^ 5 := by
      field_simp
    have k3 : (z / C e) ^ 4 * z = C e * (z / C e) ^ 5 := by
      field_simp
    have hm : (z / C e) ^ 4 * w ≤ (w / C e) ^ 4 * w + β * ((z / C e) ^ 4 * z) := by
      rw [k1, k2, k3]
      have := mul_le_mul_of_nonneg_left hy hCe.le
      show C e * ((z / C e) ^ 4 * (w / C e)) ≤
        C e * (w / C e) ^ 5 + 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * (C e * (z / C e) ^ 5)
      nlinarith
    have hAB : 0 ≤ A e * B e := mul_nonneg (hA e) (hB e)
    have h1 := mul_le_mul_of_nonneg_left hm hAB
    have h2 : 0 ≤ β * (A e * z) := mul_nonneg hβ0 (mul_nonneg (hA e) hz)
    show A e * (1 + B e * (z / C e) ^ 4) * w ≤
      A e * (1 + B e * (w / C e) ^ 4) * w + β * (A e * (1 + B e * (z / C e) ^ 4) * z)
    nlinarith
  have hload : ∀ x ∈ N.feasible, ∀ e, 0 ≤ load x e := fun x hx e =>
    Finset.sum_nonneg fun ip _ => hx.1 ip
  have hcnn : ∀ e z, 0 ≤ z → 0 ≤ c e z := fun e z hz =>
    mul_nonneg (hA e) (add_nonneg zero_le_one (mul_nonneg (hB e) (by positivity)))
  have hs : IsSmooth N τ 1 β := by
    refine ⟨one_pos, hβ0, hβ1, fun x hx ip => ?_, fun x hx y hy => ?_⟩
    · exact Finset.sum_nonneg fun e _ => hcnn e _ (hload x hx e)
    · rw [hexch, hexch, hexch, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e _ => hedge e _ _ (hload x hx e) (hload y hy e)
  have hg0 : ∀ ip, 0 ≤ g0 ip := fun ip => Finset.sum_nonneg fun e _ => hge e
  exact ⟨hs, fun x hx y hy =>
    (section_3_2_carbon_inclusive_poa N τ 1 β hs le_rfl g0 hg0 σ hσ).2 x hx y hy⟩
