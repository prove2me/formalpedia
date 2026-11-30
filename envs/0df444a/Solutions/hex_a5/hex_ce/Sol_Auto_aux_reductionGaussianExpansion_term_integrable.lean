-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_term_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:52:14.306409+00:00
-- url     : https://prove2.me/submissions/7b8bffcb-ef74-4193-b8d0-c777d87de1cd

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_35.hex_1e.Thm_Auto_aux_twoDimensionalGaussian_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Integrable (fun v : RealPlane => gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v) := by
  apply (Auto.aux_memW0_integrable_of_addHaar
    (aux_twoDimensionalGaussian_memW0
      (fun r => gaussianExpansionPair p m r j) u ?_)).const_mul
  intro r
  simp only [gaussianExpansionPair]
  exact mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos (hp r) j)
end Auto
