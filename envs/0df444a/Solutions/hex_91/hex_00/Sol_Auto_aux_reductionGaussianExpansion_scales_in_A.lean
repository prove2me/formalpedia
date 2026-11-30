-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_scales_in_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:18.876199+00:00
-- url     : https://prove2.me/submissions/a41fddab-8e45-40c5-843c-e3f9e71c5ae2

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (D : ReductionData) (h : ℕ)
    (w : aux_ReductionBracketDominationWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (gaussianExpansionPair (w.scales b) m r) := by
  change SpacedSequence (fun j => (2 : ℝ) ^ (m r) * w.scales b r j)
  exact smul_mem_A (w.scales_in_A b hb r) (pow_pos (by norm_num) _)
end Auto
