-- Prove2me | solution 1 for massW_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:34.827496+00:00
-- url     : https://prove2.me/submissions/3e796f65-eb11-4c32-b1dd-f7ec70a9a1ab

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_45.hex_2e.Thm_massW_weight
public import Theorems.hex_68.hex_f5.Thm_norm_weightLp_sq


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    massW (fun η => a η ^ 2) ψ = ENNReal.ofReal (∫ x in ball (0 : ℂ) 1, (a x ^ 2 * ψ x) * ψ x) := by
  rw [massW_weight hw hψ, norm_weightLp_sq]
