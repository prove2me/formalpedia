-- Prove2me | solution 1 for angCoeff_eq_cf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:50:10.173374+00:00
-- url     : https://prove2.me/submissions/bf6033ff-5b51-4bf1-9c11-f2419426bcac

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (g : ℂ → ℂ) (n : ℤ) (ρ : ℝ) :
    angCoeff g n ρ = cf (fun θ => g (ρ * cexp (θ * I))) n := rfl
