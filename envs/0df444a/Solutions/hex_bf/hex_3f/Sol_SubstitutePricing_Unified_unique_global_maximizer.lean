-- Prove2me | solution 1 for SubstitutePricing.Unified.unique_global_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:08:40.32053+00:00
-- url     : https://prove2.me/submissions/18454231-9088-4eee-8077-1533c93681a0

import Definitions.hex_69.hex_5e.Def_SubstitutePricing_Unified_Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
set_option autoImplicit false
noncomputable section
namespace Round2Unified
open SubstitutePricing.Unified
variable (M : Model)

lemma E_split (r : ℝ) (i : Fin M.n) :
    Real.exp ((M.a i - r) / M.μ) = Real.exp (M.a i / M.μ) * Real.exp (-r / M.μ) := by
  rw [← Real.exp_add]; congr 1; ring

lemma sumE (x : Fin M.n → ℕ) (r : ℝ) :
    ∑ i ∈ M.S x, Real.exp ((M.a i - r) / M.μ) = Real.exp (-r / M.μ) * M.wsum x := by
  simp_rw [E_split]
  rw [← Finset.sum_mul, Model.wsum]; ring

lemma sumEδ (x : Fin M.n → ℕ) (hW : M.wsum x ≠ 0) (r : ℝ) (δ : Fin M.n → ℝ) :
    ∑ i ∈ M.S x, Real.exp ((M.a i - r) / M.μ) * (r - δ i)
      = Real.exp (-r / M.μ) * M.wsum x * (r - M.wavg x δ) := by
  simp_rw [E_split]
  have e : ∑ i ∈ M.S x, Real.exp (M.a i / M.μ) * Real.exp (-r / M.μ) * (r - δ i)
      = Real.exp (-r / M.μ) * (r * M.wsum x - ∑ i ∈ M.S x, Real.exp (M.a i / M.μ) * δ i) := by
    rw [Model.wsum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, Model.wavg]
  field_simp

lemma den_const (x : Fin M.n → ℕ) (r : ℝ) :
    M.den x (M.const r) = Real.exp (-r / M.μ) * M.wsum x + Real.exp (M.u0 / M.μ) := by
  show (∑ j ∈ M.S x, Real.exp ((M.a j - r) / M.μ)) + Real.exp (M.u0 / M.μ) = _
  rw [sumE]

lemma conv (hM : M.Assumptions) (x : Fin M.n → ℕ) (hW : 0 < M.wsum x) (d m : ℝ)
    (hm : M.marginLHS m = Real.exp ((M.aW x - d) / M.μ)) :
    (m - M.μ) * Real.exp (M.u0 / M.μ) = M.μ * M.wsum x * Real.exp (-(d + m) / M.μ) := by
  have hμ := hM.mu_pos
  have h1 : Real.exp ((m + M.u0) / M.μ) = Real.exp (m / M.μ) * Real.exp (M.u0 / M.μ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp ((M.aW x - d) / M.μ) = M.wsum x * Real.exp (-d / M.μ) := by
    rw [show (M.aW x - d) / M.μ = Real.log (M.wsum x) + -d / M.μ by
      rw [Model.aW]; field_simp; ring, Real.exp_add, Real.exp_log hW]
  have h3 : Real.exp (-(d + m) / M.μ) = Real.exp (-d / M.μ) * Real.exp (-m / M.μ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (m / M.μ) * Real.exp (-m / M.μ) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  unfold Model.marginLHS at hm
  rw [h1, h2] at hm
  rw [h3]
  calc (m - M.μ) * Real.exp (M.u0 / M.μ)
      = M.μ * (m / M.μ - 1) * Real.exp (M.u0 / M.μ) * (Real.exp (m / M.μ) * Real.exp (-m / M.μ)) := by
        rw [h4]; field_simp
    _ = M.μ * ((m / M.μ - 1) * (Real.exp (m / M.μ) * Real.exp (M.u0 / M.μ))) * Real.exp (-m / M.μ) := by
        ring
    _ = M.μ * M.wsum x * (Real.exp (-d / M.μ) * Real.exp (-m / M.μ)) := by rw [hm]; ring

lemma key_scalar {μ W U d m : ℝ} (hμ : 0 < μ) (hW : 0 < W) (hU : 0 < U)
    (hrel : (m - μ) * U = μ * W * Real.exp (-(d + m) / μ)) (r : ℝ) :
    Real.exp (-r / μ) * W * (r - d) / (Real.exp (-r / μ) * W + U) ≤ m - μ := by
  have he := Real.exp_pos (-r / μ)
  have heW : 0 < Real.exp (-r / μ) * W := mul_pos he hW
  have hz : Real.exp (-(d + m) / μ) = Real.exp (-r / μ) * Real.exp ((r - d - m) / μ) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hz1 := Real.add_one_le_exp ((r - d - m) / μ)
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-r / μ) * W * (r - d)
      = (m - μ) * (Real.exp (-r / μ) * W) + μ * (Real.exp (-r / μ) * W) * ((r - d - m) / μ + 1) := by
        field_simp; ring
    _ ≤ (m - μ) * (Real.exp (-r / μ) * W) + μ * (Real.exp (-r / μ) * W) * Real.exp ((r - d - m) / μ) := by
        gcongr
    _ = (m - μ) * (Real.exp (-r / μ) * W + U) := by
        rw [mul_add (m - μ), hrel, hz]; ring

lemma key_scalar_eq {μ W U d m : ℝ} (hμ : 0 < μ) (hW : 0 < W) (hU : 0 < U)
    (hrel : (m - μ) * U = μ * W * Real.exp (-(d + m) / μ)) :
    Real.exp (-(d + m) / μ) * W * ((d + m) - d) / (Real.exp (-(d + m) / μ) * W + U) = m - μ ∧
    m * (U / (Real.exp (-(d + m) / μ) * W + U)) = μ := by
  have he := Real.exp_pos (-(d + m) / μ)
  have hD : 0 < Real.exp (-(d + m) / μ) * W + U := by positivity
  constructor
  · rw [div_eq_iff hD.ne']; linear_combination (-1 : ℝ) * hrel
  · rw [mul_div_assoc', div_eq_iff hD.ne']; linear_combination hrel
end Round2Unified

set_option autoImplicit false
open SubstitutePricing.Unified

private theorem mnl_unified_price_derivatives (M : Model) (hM : M.Assumptions) (x : Fin M.n → ℕ)
    (δ : Fin M.n → ℝ) (r : ℝ) :
    (∀ i ∈ M.S x, HasDerivAt (fun s : ℝ => M.P x (M.const s) i)
        (-(1 / M.μ) * M.P x (M.const r) i * M.P0 x (M.const r)) r) ∧
    HasDerivAt (fun s : ℝ => M.P0 x (M.const s))
        ((1 / M.μ) * M.P0 x (M.const r) * (1 - M.P0 x (M.const r))) r ∧
    HasDerivAt (M.xiS x δ)
        (M.lam * ∑ i ∈ M.S x, (M.P x (M.const r) i -
          (1 / M.μ) * M.P x (M.const r) i * M.P0 x (M.const r) * (r - δ i))) r ∧
    M.lam * ∑ i ∈ M.S x, (M.P x (M.const r) i -
          (1 / M.μ) * M.P x (M.const r) i * M.P0 x (M.const r) * (r - δ i)) =
      M.lam * (1 - M.P0 x (M.const r)) - (1 / M.μ) * M.P0 x (M.const r) * M.xiS x δ r := by
  have hμ := hM.mu_pos
  obtain ⟨S, hS⟩ : ∃ S, M.S x = S := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = Real.exp (M.u0 / M.μ) := ⟨_, rfl⟩
  obtain ⟨Ej, hEj⟩ : ∃ Ej : Fin M.n → ℝ → ℝ, Ej = fun j s => Real.exp ((M.a j - s) / M.μ) :=
    ⟨_, rfl⟩
  obtain ⟨Den, hDen⟩ : ∃ Den : ℝ → ℝ, Den = fun s => (∑ j ∈ S, Ej j s) + E0 := ⟨_, rfl⟩
  rw [hS]
  have hE0pos : 0 < E0 := by rw [hE0]; exact Real.exp_pos _
  have hEpos : ∀ j s, 0 < Ej j s := fun j s => by rw [hEj]; exact Real.exp_pos _
  have hDenpos : ∀ s, 0 < Den s := by
    intro s
    have : 0 ≤ ∑ j ∈ S, Ej j s := Finset.sum_nonneg (fun j _ => (hEpos j s).le)
    rw [hDen]; show 0 < (∑ j ∈ S, Ej j s) + E0
    linarith
  have hDens : ∀ s, Den s = (∑ j ∈ S, Ej j s) + E0 := fun s => by rw [hDen]
  have hP : ∀ i ∈ S, ∀ s, M.P x (M.const s) i = Ej i s / Den s := by
    intro i hi s
    have hi' : i ∈ M.S x := by rw [hS]; exact hi
    simp only [Model.P, Model.den, Model.const, if_pos hi', hS, if_pos hi, hDens, hEj, hE0]
  have hP0 : ∀ s, M.P0 x (M.const s) = E0 / Den s := by
    intro s
    simp only [Model.P0, Model.den, Model.const, hS, hDens, hEj, hE0]
  have hEd : ∀ j s, HasDerivAt (Ej j) (-(1 / M.μ) * Ej j s) s := by
    intro j s
    have h := (((hasDerivAt_id s).const_sub (M.a j)).div_const M.μ).exp
    have hfun : Ej j = fun t => Real.exp ((M.a j - id t) / M.μ) := by rw [hEj]; rfl
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hDd : ∀ s, HasDerivAt Den (-(1 / M.μ) * ∑ j ∈ S, Ej j s) s := by
    intro s
    have h := (HasDerivAt.fun_sum (u := S) (fun j _ => hEd j s)).add_const E0
    have hfun : Den = fun t => (∑ j ∈ S, Ej j t) + E0 := hDen
    rw [hfun]
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
  have hsumP : ∀ s, ∑ i ∈ S, M.P x (M.const s) i = 1 - M.P0 x (M.const s) := by
    intro s
    rw [Finset.sum_congr rfl (fun i hi => hP i hi s), hP0, ← Finset.sum_div]
    have := (hDenpos s).ne'
    field_simp
    rw [hDens]
    ring
  have hPd : ∀ i ∈ S, HasDerivAt (fun s : ℝ => M.P x (M.const s) i)
      (-(1 / M.μ) * M.P x (M.const r) i * M.P0 x (M.const r)) r := by
    intro i hi
    have hfun : (fun s : ℝ => M.P x (M.const s) i) = fun s => Ej i s / Den s := by
      funext s; exact hP i hi s
    rw [hfun]
    have h := (hEd i r).div (hDd r) (hDenpos r).ne'
    refine h.congr_deriv ?_
    rw [hP i hi, hP0]
    have := (hDenpos r).ne'
    have hsplit := hDens r
    field_simp
    rw [hsplit]
    ring
  have hP0d : HasDerivAt (fun s : ℝ => M.P0 x (M.const s))
      ((1 / M.μ) * M.P0 x (M.const r) * (1 - M.P0 x (M.const r))) r := by
    have hfun : (fun s : ℝ => M.P0 x (M.const s)) = fun s => E0 / Den s := by
      funext s; exact hP0 s
    rw [hfun]
    have h := (hasDerivAt_const r E0).div (hDd r) (hDenpos r).ne'
    refine h.congr_deriv ?_
    rw [hP0]
    have := (hDenpos r).ne'
    have hsplit := hDens r
    field_simp
    rw [hsplit]
    ring
  have hxi : HasDerivAt (M.xiS x δ)
      (M.lam * ∑ i ∈ S, (M.P x (M.const r) i -
          (1 / M.μ) * M.P x (M.const r) i * M.P0 x (M.const r) * (r - δ i))) r := by
    have hfun : M.xiS x δ = fun s => ∑ i ∈ S, M.lam * M.P x (M.const s) i * (s - δ i) := by
      funext s; rw [← hS]; rfl
    rw [hfun]
    have h := HasDerivAt.fun_sum (u := S)
      (A := fun i s => M.lam * M.P x (M.const s) i * (s - δ i))
      (A' := fun i => M.lam * (-(1 / M.μ) * M.P x (M.const r) i * M.P0 x (M.const r)) * (r - δ i)
          + M.lam * M.P x (M.const r) i * 1)
      (fun i hi => ((hPd i hi).const_mul M.lam).mul ((hasDerivAt_id r).sub_const (δ i)))
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨hPd, hP0d, hxi, ?_⟩
  have hxir : M.xiS x δ r = ∑ i ∈ S, M.lam * M.P x (M.const r) i * (r - δ i) := by
    rw [← hS]; rfl
  rw [hxir, ← hsumP r]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mnl_unified_optimal_price_formula (M : Model) (hM : M.Assumptions) (x : Fin M.n → ℕ)
    (hx : (M.S x).Nonempty) (δ : Fin M.n → ℝ) (r : ℝ) (hr : HasDerivAt (M.xiS x δ) 0 r) :
    r = M.wavg x δ + M.μ / M.P0 x (M.const r) ∧
    M.marginLHS (M.μ / M.P0 x (M.const r)) =
      Real.exp ((M.aW x - M.wavg x δ) / M.μ) := by
  have hμ := hM.mu_pos
  have hlam := hM.lam_pos
  obtain ⟨-, -, hd, hid⟩ := mnl_unified_price_derivatives M hM x δ r
  have h0 := hr.unique hd
  -- notation
  obtain ⟨S, hS⟩ : ∃ S, M.S x = S := ⟨_, rfl⟩
  have hSne : S.Nonempty := by rw [← hS]; exact hx
  obtain ⟨Den, hDen⟩ : ∃ Den : ℝ, Den = (∑ j ∈ S, Real.exp ((M.a j - r) / M.μ)) + Real.exp (M.u0 / M.μ) :=
    ⟨_, rfl⟩
  have hDenpos : 0 < Den := by
    rw [hDen]
    have : 0 ≤ ∑ j ∈ S, Real.exp ((M.a j - r) / M.μ) :=
      Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
    have := Real.exp_pos (M.u0 / M.μ)
    linarith
  have hP0 : M.P0 x (M.const r) = Real.exp (M.u0 / M.μ) / Den := by
    simp only [Model.P0, Model.den, Model.const, hS, hDen]
  have hP : ∀ i ∈ S, M.P x (M.const r) i = Real.exp (-r / M.μ) / Den * Real.exp (M.a i / M.μ) := by
    intro i hi
    have hi' : i ∈ M.S x := by rw [hS]; exact hi
    have : Real.exp ((M.a i - r) / M.μ) = Real.exp (-r / M.μ) * Real.exp (M.a i / M.μ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Model.P, if_pos hi']
    simp only [Model.den, Model.const, hS]
    rw [this, ← hDen]
    ring
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ i ∈ S, Real.exp (M.a i / M.μ) := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hW]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) hSne
  have hwsum : M.wsum x = W := by rw [hW, ← hS]; rfl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.exp (-r / M.μ) / Den := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hsum1 : ∑ i ∈ S, M.P x (M.const r) i = κ * W := by
    rw [Finset.sum_congr rfl (fun i hi => hP i hi), ← hκ, hW, Finset.mul_sum]
  have hexp : ∑ j ∈ S, Real.exp ((M.a j - r) / M.μ) = Real.exp (-r / M.μ) * W := by
    rw [hW, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Real.exp_add]; congr 1; ring
  have hD : Den = Real.exp (-r / M.μ) * W + Real.exp (M.u0 / M.μ) := by rw [hDen, hexp]
  have hκW : κ * W = 1 - M.P0 x (M.const r) := by
    rw [hP0, hκ, div_mul_eq_mul_div, one_sub_div hDenpos.ne']
    congr 1
    linarith
  have hP0pos : 0 < M.P0 x (M.const r) := by rw [hP0]; positivity
  have h1P0 : 0 < 1 - M.P0 x (M.const r) := by rw [← hκW]; positivity
  -- the weighted average
  have hwavg : M.wavg x δ = (∑ i ∈ S, Real.exp (M.a i / M.μ) * δ i) / W := by
    unfold Model.wavg; rw [hwsum, hS]
  have hxi : M.xiS x δ r = M.lam * ((1 - M.P0 x (M.const r)) * (r - M.wavg x δ)) := by
    have e : M.xiS x δ r = ∑ i ∈ S, M.lam * M.P x (M.const r) i * (r - δ i) := by
      rw [← hS]; rfl
    rw [e, Finset.sum_congr rfl (fun i hi => by rw [hP i hi]), ← hκ, hwavg, ← hκW]
    have h2 : ∑ i ∈ S, M.lam * (κ * Real.exp (M.a i / M.μ)) * (r - δ i) =
        M.lam * κ * (W * r - ∑ i ∈ S, Real.exp (M.a i / M.μ) * δ i) := by
      calc ∑ i ∈ S, M.lam * (κ * Real.exp (M.a i / M.μ)) * (r - δ i)
          = ∑ i ∈ S, (M.lam * κ) * (Real.exp (M.a i / M.μ) * r - Real.exp (M.a i / M.μ) * δ i) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = M.lam * κ * (∑ i ∈ S, Real.exp (M.a i / M.μ) * r - ∑ i ∈ S, Real.exp (M.a i / M.μ) * δ i) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = M.lam * κ * (W * r - ∑ i ∈ S, Real.exp (M.a i / M.μ) * δ i) := by
            rw [← Finset.sum_mul, ← hW]
    rw [h2]
    have := hWpos.ne'
    field_simp
  have this1 := h0.trans hid
  rw [hxi] at this1
  have key0 : M.lam * (1 - M.P0 x (M.const r)) *
      (1 - (1 / M.μ) * M.P0 x (M.const r) * (r - M.wavg x δ)) = 0 := by
    linear_combination (-1 : ℝ) * this1
  have key : 1 = (1 / M.μ) * M.P0 x (M.const r) * (r - M.wavg x δ) := by
    rcases mul_eq_zero.1 key0 with h | h
    · exfalso; have := mul_pos hlam h1P0; linarith
    · linarith
  have hr_eq : r = M.wavg x δ + M.μ / M.P0 x (M.const r) := by
    have hne := hP0pos.ne'
    have : r - M.wavg x δ = M.μ / M.P0 x (M.const r) := by
      rw [eq_div_iff hne]
      field_simp at key
      linarith
    linarith
  refine ⟨hr_eq, ?_⟩
  unfold Model.marginLHS Model.aW
  rw [hwsum]
  set m := M.μ / M.P0 x (M.const r) with hm
  have e1 : m / M.μ - 1 = κ * W / M.P0 x (M.const r) := by
    rw [hκW, hm]
    have := hP0pos.ne'
    field_simp
  have e2 : Real.exp ((m + M.u0) / M.μ) = Real.exp (m / M.μ) * Real.exp (M.u0 / M.μ) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-r / M.μ) * Real.exp (m / M.μ) = Real.exp (-M.wavg x δ / M.μ) := by
    rw [← Real.exp_add]; congr 1; rw [hr_eq]; ring
  have e4 : Real.exp ((M.μ * Real.log W - M.wavg x δ) / M.μ) = W * Real.exp (-M.wavg x δ / M.μ) := by
    have : (M.μ * Real.log W - M.wavg x δ) / M.μ = Real.log W + (-M.wavg x δ / M.μ) := by
      field_simp
      ring
    rw [this, Real.exp_add, Real.exp_log hWpos]
  rw [e1, e2, e4, ← e3, hκ, hP0]
  have hE := (Real.exp_pos (M.u0 / M.μ)).ne'
  have := hDenpos.ne'
  field_simp

set_option autoImplicit false
open SubstitutePricing.Unified

private theorem mnl_unified_margin_root_unique (M : Model) (hM : M.Assumptions) (σ : ℝ) (hσ : 0 < σ) :
    (∃! m : ℝ, M.marginLHS m = σ) ∧ ∀ m : ℝ, M.marginLHS m = σ → M.μ < m := by
  have hμ := hM.mu_pos
  have hgt : ∀ m : ℝ, M.marginLHS m = σ → M.μ < m := by
    intro m hm
    by_contra hle
    push_neg at hle
    have h1 : m / M.μ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hμ]; exact hle
    have h2 : M.marginLHS m ≤ 0 := by
      unfold Model.marginLHS
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
    linarith
  refine ⟨?_, hgt⟩
  have hcont : Continuous (fun m : ℝ => M.marginLHS m) := by
    unfold Model.marginLHS
    fun_prop
  set K := σ + |M.u0| / M.μ with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨m, -, hm⟩ : σ ∈ (fun m : ℝ => M.marginLHS m) '' Set.Icc M.μ (M.μ * (1 + K)) := by
    have hle : M.μ ≤ M.μ * (1 + K) := by nlinarith
    apply intermediate_value_Icc hle hcont.continuousOn
    constructor
    · have : M.marginLHS M.μ = 0 := by
        unfold Model.marginLHS
        rw [div_self hμ.ne']; simp
      rw [this]; exact hσ.le
    · have e1 : M.μ * (1 + K) / M.μ - 1 = K := by field_simp; ring
      have hu : 0 ≤ 1 + K + M.u0 / M.μ := by
        have : -( |M.u0| / M.μ) ≤ M.u0 / M.μ := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (neg_abs_le _) hμ.le
        rw [hK]; linarith
      have e2 : (M.μ * (1 + K) + M.u0) / M.μ = 1 + K + M.u0 / M.μ := by field_simp
      have h3 : 1 ≤ Real.exp ((M.μ * (1 + K) + M.u0) / M.μ) := by
        rw [e2]; exact Real.one_le_exp hu
      unfold Model.marginLHS
      rw [e1]
      have hKσ : σ ≤ K := by rw [hK]; have : 0 ≤ |M.u0| / M.μ := by positivity
                             linarith
      nlinarith
  refine ⟨m, hm, ?_⟩
  intro y hy
  have hmy := hgt y hy
  have hmm := hgt m hm
  -- strict monotonicity on (μ, ∞)
  have mono : ∀ a b : ℝ, M.μ < a → a < b → M.marginLHS a < M.marginLHS b := by
    intro a b ha hab
    unfold Model.marginLHS
    have h1 : 0 < a / M.μ - 1 := by
      rw [sub_pos, one_lt_div hμ]; exact ha
    have h2 : a / M.μ - 1 < b / M.μ - 1 := by
      have : a / M.μ < b / M.μ := div_lt_div_of_pos_right hab hμ
      linarith
    have h3 : Real.exp ((a + M.u0) / M.μ) ≤ Real.exp ((b + M.u0) / M.μ) := by
      apply Real.exp_le_exp.2
      exact div_le_div_of_nonneg_right (by linarith) hμ.le
    have h4 := Real.exp_pos ((a + M.u0) / M.μ)
    calc (a / M.μ - 1) * Real.exp ((a + M.u0) / M.μ)
        < (b / M.μ - 1) * Real.exp ((a + M.u0) / M.μ) := mul_lt_mul_of_pos_right h2 h4
      _ ≤ (b / M.μ - 1) * Real.exp ((b + M.u0) / M.μ) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
  rcases lt_trichotomy y m with h | h | h
  · have := mono y m hmy h; linarith
  · exact h
  · have := mono m y hmm h; linarith

open SubstitutePricing.Unified

set_option maxHeartbeats 1500000 in
theorem solution (M : Model) (hM : M.Assumptions) (x : Fin M.n → ℕ)
    (hx : (M.S x).Nonempty) (δ : Fin M.n → ℝ) :
    (∃! r : ℝ, HasDerivAt (M.xiS x δ) 0 r) ∧
    ∀ r : ℝ, HasDerivAt (M.xiS x δ) 0 r →
      HasDerivAt (deriv (M.xiS x δ)) (-(M.lam / M.μ) * (1 - M.P0 x (M.const r))) r ∧
      IsMaxOn (M.xiS x δ) Set.univ r := by
  have hmu : M.μ ≠ 0 := ne_of_gt hM.mu_pos
  have hW : 0 < M.wsum x := Finset.sum_pos (fun i _ => Real.exp_pos _) hx
  let d : ℝ := M.wavg x δ
  let σ : ℝ := Real.exp ((M.aW x - d) / M.μ)
  obtain ⟨m, hm, hmunique⟩ := (mnl_unified_margin_root_unique M hM σ (Real.exp_pos _)).1
  let rstar : ℝ := d + m
  have hclosed : ∀ s, M.xiS x δ s = M.lam *
      (Real.exp (-s / M.μ) * M.wsum x * (s - d) /
        (Real.exp (-s / M.μ) * M.wsum x + Real.exp (M.u0 / M.μ))) := by
    intro s
    calc
      M.xiS x δ s = M.lam *
          ((∑ i ∈ M.S x, Real.exp ((M.a i - s) / M.μ) * (s - δ i)) / M.den x (M.const s)) := by
        unfold Model.xiS
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Model.P, if_pos hi, Model.const]
        ring
      _ = _ := by rw [Round2Unified.sumEδ M x hW.ne', Round2Unified.den_const]
  have hrel := Round2Unified.conv M hM x hW d m hm
  have hstar : M.xiS x δ rstar = M.lam * (m - M.μ) := by
    rw [hclosed]
    exact congrArg (fun z : ℝ => M.lam * z)
      (Round2Unified.key_scalar_eq hM.mu_pos hW (Real.exp_pos _) hrel).1
  have hmax : IsMaxOn (M.xiS x δ) Set.univ rstar := by
    intro s _
    change M.xiS x δ s ≤ M.xiS x δ rstar
    rw [hclosed s, hstar]
    exact mul_le_mul_of_nonneg_left
      (Round2Unified.key_scalar hM.mu_pos hW (Real.exp_pos _) hrel s) hM.lam_pos.le
  have hlocal : IsLocalMax (M.xiS x δ) rstar :=
    Filter.Eventually.of_forall (fun s => hmax (Set.mem_univ s))
  have hderivstar := (mnl_unified_price_derivatives M hM x δ rstar).2.2.1
  have hstation : HasDerivAt (M.xiS x δ) 0 rstar :=
    hderivstar.congr_deriv (hlocal.hasDerivAt_eq_zero hderivstar)
  have huniq : ∀ r, HasDerivAt (M.xiS x δ) 0 r → r = rstar := by
    intro r hr
    obtain ⟨heq, hroot⟩ := mnl_unified_optimal_price_formula M hM x hx δ r hr
    have hmarg : M.μ / M.P0 x (M.const r) = m := hmunique _ hroot
    rw [heq, hmarg]
  refine ⟨⟨rstar, hstation, huniq⟩, ?_⟩
  intro r hr
  refine ⟨?_, ?_⟩
  · have hfun : deriv (M.xiS x δ) = fun s =>
        M.lam * (1 - M.P0 x (M.const s)) -
          (1 / M.μ) * (M.P0 x (M.const s) * M.xiS x δ s) := by
      funext s
      have hs := mnl_unified_price_derivatives M hM x δ s
      simpa only [mul_assoc] using hs.2.2.1.deriv.trans hs.2.2.2
    have hs := mnl_unified_price_derivatives M hM x δ r
    have hstat : M.lam * (1 - M.P0 x (M.const r)) -
        (1 / M.μ) * M.P0 x (M.const r) * M.xiS x δ r = 0 := by
      have hz := hr.unique hs.2.2.1
      linarith [hs.2.2.2]
    let p : ℝ := M.P0 x (M.const r)
    have hp : p * (M.lam * M.μ + M.xiS x δ r) = M.lam * M.μ := by
      change M.lam * (1 - p) - (1 / M.μ) * p * M.xiS x δ r = 0 at hstat
      field_simp [hmu] at hstat
      nlinarith only [hstat]
    have hg := ((hs.2.1.const_sub 1).const_mul M.lam).sub
      ((hs.2.1.mul hr).const_mul (1 / M.μ))
    rw [hfun]
    apply hg.congr_deriv
    have hp' := congrArg (fun z : ℝ => (1 - p) * z) hp
    change M.lam * (-((1 / M.μ) * p * (1 - p))) -
      (1 / M.μ) * (((1 / M.μ) * p * (1 - p)) * M.xiS x δ r + p * 0) =
        -(M.lam / M.μ) * (1 - p)
    field_simp [hmu]
    nlinarith only [hp']
  · simpa only [huniq r hr] using hmax
