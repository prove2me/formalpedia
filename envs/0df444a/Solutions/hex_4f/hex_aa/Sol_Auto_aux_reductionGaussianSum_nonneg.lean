-- Prove2me | solution 1 for Auto.aux_reductionGaussianSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:56.053892+00:00
-- url     : https://prove2.me/submissions/73a66d9d-b517-49e2-a4e8-94c4b4845331

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_82.hex_dc.Thm_Auto_aux_twoDimensionalGaussian_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (m : Fin 2 → ℕ) (j : ℤ) (x : RealVector 1 × RealVector 1) :
    0 ≤ aux_reductionGaussianSum D h w m j x := by
  apply Finset.sum_nonneg
  intro b hb
  apply aux_twoDimensionalGaussian_nonneg
  intro r
  exact aux_spacedSequence_pos (w.scales_in_A b hb m r) j
end Auto
