-- Prove2me | solution 1 for Auto.aux_integral_dyadic_gaussian_term
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:41.88626+00:00
-- url     : https://prove2.me/submissions/4d3ef279-413d-4eff-aadb-c2235a7e9d6c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_77.hex_e9.Thm_Auto_aux_integral_twoDimensionalGaussian
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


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
    (∫ v : RealPlane,
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) =
      aux_gaussianDominationWeight m := by
  have hq (r : Fin 2) : 0 < (2 : ℝ) ^ (m r) * p r j :=
    mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos (hp r) j)
  rw [integral_const_mul]
  simpa [aux_dominatingGaussianTerm] using
    congrArg (fun z : ℝ => aux_gaussianDominationWeight m * z)
      (aux_integral_twoDimensionalGaussian
        (fun r => (2 : ℝ) ^ (m r) * p r j) u hq)
end Auto
