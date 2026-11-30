-- Prove2me | solution 1 for hasFDerivAt_logReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:03.5424+00:00
-- url     : https://prove2.me/submissions/1ec78f42-2a71-4e41-b83b-3cac90732e18

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_6a.hex_60.Thm_IsHelmholtzOn_const_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ε : ℝ} (hε : ε ≠ 0) (y : ℂ) :
    HasFDerivAt (logReg ε) (gradReg ε y) y := by
  have hpos : 0 < ‖y‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const _
  have h2 := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt y h1
  have h3 := h2.const_smul (1 / 2 : ℝ)
  have e : logReg ε = fun y => (1 / 2 : ℝ) • (Real.log ∘ fun y : ℂ => ‖y‖ ^ 2 + ε ^ 2) y := by
    funext y; simp only [logReg, Function.comp, smul_eq_mul]; ring
  rw [e]
  refine (fun {f d₁ d₂ x} (ed : d₁ = d₂) (h : HasFDerivAt f d₂ x) =>
    (by subst ed; exact h : HasFDerivAt f d₁ x)) ?_ h3
  ext v
  simp only [gradReg, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring
