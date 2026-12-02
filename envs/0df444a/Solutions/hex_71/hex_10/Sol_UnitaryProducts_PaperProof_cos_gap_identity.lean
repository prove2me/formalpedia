-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cos_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:11.18916+00:00
-- url     : https://prove2.me/submissions/ea2546db-ac6f-49fd-adc6-ed4c209b0837

module
public import Mathlib
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (θ : ℝ) :
    Real.cos ((2 * π - θ) / 4) = Real.sin (θ / 4) := by
  rw [show (2 * π - θ) / 4 = π / 2 - θ / 4 by ring, Real.cos_pi_div_two_sub]
end UnitaryProducts.PaperProof
