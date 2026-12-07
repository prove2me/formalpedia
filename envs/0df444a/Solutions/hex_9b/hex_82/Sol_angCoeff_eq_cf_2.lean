-- Prove2me | solution 2 for angCoeff_eq_cf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:20:54.1646+00:00
-- url     : https://prove2.me/submissions/85b17fc1-8ee3-4e99-b383-8031d8ae91ab

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution (g : ℂ → ℂ) (n : ℤ) (ρ : ℝ) :
    angCoeff g n ρ = cf (fun θ => g (ρ * cexp (θ * I))) n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
