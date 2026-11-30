-- Prove2me | solution 1 for periodic_polar_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:54.928943+00:00
-- url     : https://prove2.me/submissions/0ab68efa-4458-41b1-a215-657b75ec9d8d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {E : Type*} (g : ℂ → E) (ρ : ℝ) :
    Function.Periodic (fun θ : ℝ => g (ρ * cexp (θ * I))) (2 * π) := fun θ => by
  simp only
  congr 2
  have := Complex.exp_mul_I_periodic (θ : ℂ)
  push_cast
  exact this
