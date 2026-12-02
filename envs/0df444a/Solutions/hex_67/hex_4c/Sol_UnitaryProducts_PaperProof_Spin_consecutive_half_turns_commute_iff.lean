-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.consecutive_half_turns_commute_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:55.937198+00:00
-- url     : https://prove2.me/submissions/66e1d5fa-a9f4-4eb8-9cd5-015bfe1d901c

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_dd.hex_4f.Def_UnitaryProducts_PaperProof_SpinProse
public import Theorems.hex_47.hex_f9.Thm_UnitaryProducts_PaperProof_Spin_half_turn_commute_iff
public import Theorems.hex_90.hex_9f.Thm_UnitaryProducts_PaperProof_Spin_half_turn_factor

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Real Matrix
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (θ : ℝ) (T j : ℕ) :
    Commute (evol (family π θ (j / T)) 1)
      (evol (family π θ ((j + 1) / T)) 1) ↔ Real.sin (θ / T) = 0 := by
  rw [half_turn_factor, half_turn_factor, half_turn_commute_iff]
  rw [show θ * (((j : ℝ) + 1) / (T : ℝ)) - θ * ((j : ℝ) / (T : ℝ)) =
    θ / (T : ℝ) by ring]
end UnitaryProducts.PaperProof.Spin
