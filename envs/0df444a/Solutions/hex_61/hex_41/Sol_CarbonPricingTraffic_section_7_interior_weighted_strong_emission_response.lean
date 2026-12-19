-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_interior_weighted_strong_emission_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:33:12.410932+00:00
-- url     : https://prove2.me/submissions/189a366e-4da8-44f3-a1a3-25fd5d18d4ef

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (γ : ℝ) (hγ : 0 ≤ γ)
    (hid : ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2 / w j) ≤ Real.sqrt (∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2))
    (l ls : J → ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) l) (hy : y ∈ N.WE τ (Inst.constExt g0) ls)
    (hxpos : ∀ ip, 0 < x ip) (hypos : ∀ ip, 0 < y ip) :
    Lτ ^ 2 * ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g0) j x -
        Inst.totalExt (Inst.constExt g0) j y) ≤
      -(μ * γ ^ 2 * ∑ j, (l j - ls j) ^ 2 / w j) := by
  have hxF : x ∈ N.feasible := hx.1
  have hyF : y ∈ N.feasible := hy.1
  -- priced costs
  set cx : N.Path → ℝ := fun ip => τ x ip + ∑ j, l j * g0 j ip with hcx
  set cy : N.Path → ℝ := fun ip => τ y ip + ∑ j, ls j * g0 j ip with hcy
  have hcxe : ∀ ip, Inst.pricedCost τ (Inst.constExt g0) l x ip = cx ip := fun ip => rfl
  have hcye : ∀ ip, Inst.pricedCost τ (Inst.constExt g0) ls y ip = cy ip := fun ip => rfl
  -- interior Wardrop equilibria have constant cost per commodity
  have hconstx : ∀ (i : N.I) (p q : N.P i), cx ⟨i, p⟩ = cx ⟨i, q⟩ := by
    intro i p q
    have h1 := hx.2 i p q (hxpos _)
    have h2 := hx.2 i q p (hxpos _)
    rw [hcxe, hcxe] at h1 h2
    exact le_antisymm h1 h2
  have hconsty : ∀ (i : N.I) (p q : N.P i), cy ⟨i, p⟩ = cy ⟨i, q⟩ := by
    intro i p q
    have h1 := hy.2 i p q (hypos _)
    have h2 := hy.2 i q p (hypos _)
    rw [hcye, hcye] at h1 h2
    exact le_antisymm h1 h2
  set θx : N.I → ℝ := fun i => cx ⟨i, Classical.arbitrary _⟩ with hθx
  set θy : N.I → ℝ := fun i => cy ⟨i, Classical.arbitrary _⟩ with hθy
  have hθxe : ∀ ip : N.Path, cx ip = θx ip.1 := by
    rintro ⟨i, p⟩; exact hconstx i p _
  have hθye : ∀ ip : N.Path, cy ip = θy ip.1 := by
    rintro ⟨i, p⟩; exact hconsty i p _
  -- a function of the commodity integrates to zero against x - y
  have hzero : ∀ θ : N.I → ℝ, ∑ ip : N.Path, θ ip.1 * (x ip - y ip) = 0 := by
    intro θ
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    show ∑ p : N.P i, θ i * (x ⟨i, p⟩ - y ⟨i, p⟩) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxF.2 i, hyF.2 i, sub_self, mul_zero]
  set v : J → ℝ := fun j => l j - ls j with hv
  have hG : ∀ (j : J) (z : N.Flow), Inst.totalExt (Inst.constExt g0) j z = ∑ ip, g0 j ip * z ip :=
    fun j z => rfl
  -- the key identity
  have hswap : ∑ j, v j * (Inst.totalExt (Inst.constExt g0) j x -
      Inst.totalExt (Inst.constExt g0) j y) =
      ∑ ip, (∑ j, v j * g0 j ip) * (x ip - y ip) := by
    simp only [hG, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdiff : ∀ ip, ∑ j, v j * g0 j ip = (θx ip.1 - θy ip.1) - (τ x ip - τ y ip) := by
    intro ip
    rw [← hθxe, ← hθye, hcx, hcy]
    simp only [hv, sub_mul, Finset.sum_sub_distrib]
    ring
  have hkey : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) +
      ∑ j, v j * (Inst.totalExt (Inst.constExt g0) j x -
        Inst.totalExt (Inst.constExt g0) j y) = 0 := by
    rw [hswap, ← Finset.sum_add_distrib]
    have := hzero (fun i => θx i - θy i)
    rw [← this]
    refine Finset.sum_congr rfl fun ip _ => ?_
    rw [hdiff ip]
    ring
  -- identifiability
  have hid' := hid v (fun i => θx i - θy i)
  have hres : ∑ ip, (∑ j, v j * g0 j ip - (fun i => θx i - θy i) ip.1) ^ 2 =
      ∑ ip, (τ x ip - τ y ip) ^ 2 := by
    refine Finset.sum_congr rfl fun ip _ => ?_
    rw [hdiff ip]
    ring
  rw [hres] at hid'
  have hγL : γ * Real.sqrt (∑ j, v j ^ 2 / w j) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2) :=
    hid'.trans (hLτ x hxF y hyF)
  have hV0 : 0 ≤ ∑ j, v j ^ 2 / w j := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hD0 : 0 ≤ ∑ ip, (x ip - y ip) ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hsq : γ ^ 2 * ∑ j, v j ^ 2 / w j ≤ Lτ ^ 2 * ∑ ip, (x ip - y ip) ^ 2 := by
    have h0 : 0 ≤ γ * Real.sqrt (∑ j, v j ^ 2 / w j) := mul_nonneg hγ (Real.sqrt_nonneg _)
    have h2 := mul_le_mul hγL hγL h0 (h0.trans hγL)
    have e1 : γ * Real.sqrt (∑ j, v j ^ 2 / w j) * (γ * Real.sqrt (∑ j, v j ^ 2 / w j)) =
        γ ^ 2 * ∑ j, v j ^ 2 / w j := by
      rw [show γ * Real.sqrt (∑ j, v j ^ 2 / w j) * (γ * Real.sqrt (∑ j, v j ^ 2 / w j)) =
        γ ^ 2 * (Real.sqrt (∑ j, v j ^ 2 / w j) * Real.sqrt (∑ j, v j ^ 2 / w j)) by ring,
        Real.mul_self_sqrt hV0]
    have e2 : Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2) * (Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2)) =
        Lτ ^ 2 * ∑ ip, (x ip - y ip) ^ 2 := by
      rw [show Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2) * (Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2)) =
        Lτ ^ 2 * (Real.sqrt (∑ ip, (x ip - y ip) ^ 2) * Real.sqrt (∑ ip, (x ip - y ip) ^ 2)) by ring,
        Real.mul_self_sqrt hD0]
    linarith
  have hmono := hsm x hxF y hyF
  have h1 : Lτ ^ 2 * (μ * ∑ ip, (x ip - y ip) ^ 2) ≤
      Lτ ^ 2 * ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) :=
    mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
  have h2 : μ * (γ ^ 2 * ∑ j, v j ^ 2 / w j) ≤ μ * (Lτ ^ 2 * ∑ ip, (x ip - y ip) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq hμ.le
  change Lτ ^ 2 * ∑ j, v j * (Inst.totalExt (Inst.constExt g0) j x -
      Inst.totalExt (Inst.constExt g0) j y) ≤ -(μ * γ ^ 2 * ∑ j, v j ^ 2 / w j)
  nlinarith
