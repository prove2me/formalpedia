-- Prove2me | solution 1 for Auto.aux_dyadic_gaussian_term_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:30.914571+00:00
-- url     : https://prove2.me/submissions/72b620ce-ac6b-4240-bb22-a1ef89411d85

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_35.hex_1e.Thm_Auto_aux_twoDimensionalGaussian_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Measurable (fun v : RealPlane =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) := by
  have hq (r : Fin 2) : 0 < (2 : ℝ) ^ (m r) * p r j :=
    mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos (hp r) j)
  have hmem := aux_twoDimensionalGaussian_memW0
    (fun r => (2 : ℝ) ^ (m r) * p r j) u hq
  simpa [aux_dominatingGaussianTerm] using
    (hmem.aux_continuous.const_mul (aux_gaussianDominationWeight m)).measurable
end Auto
