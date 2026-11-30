-- Prove2me | solution 1 for DirichletBridge.weakTestFunctional_coreJet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:27.799321+00:00
-- url     : https://prove2.me/submissions/66bdc42a-a203-41d7-b7b3-d6b72d03eb3e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_de.hex_34.Thm_DirichletBridge_inner_coreValue_coreDeriv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (i : Fin 2)
    (φ : SmoothCore Set.univ) (u : SmoothCore Ω) :
    weakTestFunctional i φ (coreJet Ω u) = 0 := by
  have hgrad : (coreJet Ω u) i.succ = coreDeriv Ω (direction i) u := by
    fin_cases i <;> rfl
  change ⟪coreValue Set.univ φ, (coreJet Ω u) i.succ⟫_ℝ +
    ⟪coreDeriv Set.univ (direction i) φ, (coreJet Ω u) 0⟫_ℝ = 0
  rw [hgrad, show (coreJet Ω u) 0 = coreValue Ω u from rfl,
    real_inner_comm (coreValue Ω u) (coreDeriv Set.univ (direction i) φ),
    inner_coreValue_coreDeriv, inner_coreValue_coreDeriv]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := (φ : ℂ → ℝ)) (g := (u : ℂ → ℝ)) (v := direction i)
    (((core_deriv_continuous Set.univ φ (direction i)).mul u.property.1.continuous).integrable_of_hasCompactSupport
      u.property.2.1.mul_left)
    ((φ.property.1.continuous.mul (core_deriv_continuous Ω u (direction i))).integrable_of_hasCompactSupport
      φ.property.2.1.mul_right)
    ((φ.property.1.continuous.mul u.property.1.continuous).integrable_of_hasCompactSupport
      φ.property.2.1.mul_right)
    (fun x _ => (φ.property.1.differentiable (by simp)).differentiableAt)
    (fun x _ => (u.property.1.differentiable (by simp)).differentiableAt)
  rw [hibp]
  have hcomm : (∫ z, (u : ℂ → ℝ) z * fderiv ℝ (φ : ℂ → ℝ) z (direction i)) =
      ∫ z, fderiv ℝ (φ : ℂ → ℝ) z (direction i) * (u : ℂ → ℝ) z := by
    congr 1
    funext z
    exact mul_comm _ _
  rw [hcomm]
  exact neg_add_cancel _
end DirichletBridge
