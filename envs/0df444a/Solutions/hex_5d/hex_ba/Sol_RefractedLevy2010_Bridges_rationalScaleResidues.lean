-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rationalScaleResidues
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:47:59.916069+00:00
-- url     : https://prove2.me/submissions/b773d862-353c-40be-a994-cac748e2dde1

import Mathlib
import Theorems.hex_4a.hex_4f.Thm_RefractedLevy2010_Bridges_simplePolynomialPartialFractions

open Set Filter Polynomial
open scoped Polynomial BigOperators Topology
noncomputable section

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (θ : ι → ℝ) (hθ : Function.Injective θ) (a : κ → ℝ) (c q : ℝ) (hc : c ≠ 0)
    (P Q : ℝ[X]) (ψ : ℝ → ℝ)
    (hP : P.degree < (Fintype.card ι : WithBot ℕ))
    (hQ : Q = C c * Lagrange.nodal Finset.univ θ)
    (hOff : ∀ t, (∀ j,t ≠ a j) → Q.eval t=P.eval t*(ψ t-q))
    (hN : ∀ t, (∀ j,t ≠ a j) → P.eval t ≠ 0)
    (hRoot : ∀ i, (∀ j,θ i ≠ a j) ∧ ψ (θ i)=q ∧ DifferentiableAt ℝ ψ (θ i))
    (t : ℝ) (ht : ∀ j,t ≠ a j) (ht' : ∀ i,t ≠ θ i) :
    (ψ t-q)⁻¹ = ∑ i,(deriv ψ (θ i))⁻¹/(t-θ i) := by
  have hResidue (i : ι) : Q.derivative.eval (θ i) = P.eval (θ i)*deriv ψ (θ i) := by
    obtain ⟨hNi,hRi,hDi⟩ := hRoot i
    have hE : (fun s => Q.eval s) =ᶠ[𝓝 (θ i)] fun s => P.eval s*(ψ s-q) := by
      have hV : ∀ᶠ s in 𝓝 (θ i), ∀ j,s≠a j :=
        eventually_all.mpr (fun j => eventually_ne_nhds (hNi j))
      exact hV.mono hOff
    have H := (P.hasDerivAt (x := θ i)).mul (hDi.hasDerivAt.sub_const q)
    have h := (H.congr_of_eventuallyEq hE).deriv
    rw [(Q.hasDerivAt (x := θ i)).deriv,hRi,sub_self,mul_zero,zero_add] at h
    exact h
  have hPF := RefractedLevy2010.Bridges.simplePolynomialPartialFractions θ hθ P hP c hc t ht'
  change P.eval t/(C c*Lagrange.nodal Finset.univ θ).eval t =
     ∑ i,(P.eval (θ i)/(C c*Lagrange.nodal Finset.univ θ).derivative.eval (θ i))/(t-θ i) at hPF
  rw [← hQ,hOff t ht] at hPF
  simp_rw [hResidue] at hPF
  have hL : P.eval t/(P.eval t*(ψ t-q)) = (ψ t-q)⁻¹ := by
    rw [div_eq_mul_inv,mul_inv_rev]
    have H := hN t ht
    field_simp [H]
  rw [hL] at hPF
  rw [hPF]
  apply Finset.sum_congr rfl
  intro i hi
  have hi₀ := hN (θ i) (hRoot i).1
  congr 1
  by_cases h : deriv ψ (θ i) = 0
  · simp [h]
  · field_simp [hi₀,h]
