-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_explicit_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:18:19.082289+00:00
-- url     : https://prove2.me/submissions/09a675db-0036-404c-8c61-a16c1421ff21

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_6e.hex_d1.Thm_CarbonPricingTraffic_theorem_4_2
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth
import Theorems.hex_ea.hex_7a.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_sandwich

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (B : ℝ) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : Inst.totalExt (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y < B) :
    0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        (B - Inst.totalExt (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y) ∧
    (N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ))
      (fun _ => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        (B - Inst.totalExt (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y))).Nonempty ∧
    (∀ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ))
      (fun _ => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        (B - Inst.totalExt (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y)),
      Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤ B / (1 - betaFn d)) ∧
    N.StrictlyImplementable τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B / (1 - betaFn d)) := by
  set g : Unit → N.Flow → N.Flow := fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ) with hgdef
  set D := sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) with hD
  have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
  obtain ⟨⟨⟨hdiff, hgrad⟩, hconv⟩, -⟩ := corollary_4_3_polynomial_sandwich δ hδ K d hK a ha
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) :=
    fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
  have hpot : IsConvexPotential N.feasible
      (fun x : N.Flow => ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
      (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) :=
    ⟨⟨hdiff, fun x hx => hgrad x (hsub hx)⟩, hconv⟩
  have hG0 : 0 ≤ Inst.totalExt g () y := by
    unfold Inst.totalExt
    exact Finset.sum_nonneg fun ip _ => mul_nonneg (hsm.2.2.2.1 y hy ip) (hy.1 ip)
  have hBpos : 0 < B := lt_of_le_of_lt hG0 hyB
  have hρ : ∑ j : Unit, Inst.totalExt g j y / B < 1 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [div_lt_one hBpos]; exact hyB
  have hresp : N.StrictlyRespects g (fun _ => B) y := fun _ => hyB
  have h := theorem_4_2 N τ g Φ (fun _ => fun x : N.Flow =>
      ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1)) hΦ (fun _ => hpot)
    (fun _ => 1) (fun _ => betaFn d) (fun _ => hsm) (fun _ => B) (fun _ => hBpos.le) y hy hresp 1 hρ
  have hprice : (fun (j : Unit) => (D + 1) /
      ((1 - ∑ k : Unit, Inst.totalExt g k y / B) * (1 : ℝ) * B)) =
      fun _ => (D + 1) / (B - Inst.totalExt g () y) := by
    funext j
    simp only [Finset.univ_unique, Finset.sum_singleton]
    congr 1
    field_simp
  rw [← hD, hprice] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  have hB' : (fun (_ : Unit) => (1 : ℝ) * (1 / (1 - betaFn d)) * B) = fun _ => B / (1 - betaFn d) := by
    funext _; ring
  rw [hB'] at h3
  have hβ : betaFn d < 1 := hsm.2.2.1
  have hBnn : 0 ≤ B / (1 - betaFn d) := div_nonneg hBpos.le (by linarith)
  have h1' : ∀ j : Unit, 0 ≤ (D + 1) / (B - Inst.totalExt g () y) := fun j => by
    have := h1 j; rwa [congrFun hprice j] at this
  refine ⟨h1' (), h2, fun x hx => h3 x hx (), ⟨fun _ => hBnn, fun _ => (D + 1) / (B - Inst.totalExt g () y), h1', ?_, h3⟩⟩
  obtain ⟨x, hx⟩ := h2
  exact ⟨x, hx, h3 x hx⟩
