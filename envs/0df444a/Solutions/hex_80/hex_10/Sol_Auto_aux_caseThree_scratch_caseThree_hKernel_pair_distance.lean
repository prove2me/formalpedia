-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_hKernel_pair_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:51.92952+00:00
-- url     : https://prove2.me/submissions/58475c61-50a8-4e76-8654-9f2e7c60ea7c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) :
    SequenceDistance (q.1 0) (q.1 1) ≤
      ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
  let a : ℤ → ℝ := γ.scales i 1
  let d : ℕ := geometricDelta γ
  have hvalid := aux_hKernelGaussianMultiset_valid γ i q hq
  have hq₀a : SequenceDistance (q.1 0) a ≤ (d : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    simpa [a, d] using hvalid.1.2
  have haq₁ : SequenceDistance a (q.1 1) ≤ (d : WithTop ℕ) := by
    simpa [a, d] using hvalid.2.2
  calc
    SequenceDistance (q.1 0) (q.1 1) ≤
        SequenceDistance (q.1 0) a + SequenceDistance a (q.1 1) :=
      sequenceDistance_triangle _ _ _
    _ ≤ (d : WithTop ℕ) + (d : WithTop ℕ) := add_le_add hq₀a haq₁
    _ = ((2 * d : ℕ) : WithTop ℕ) := by
      norm_cast
      omega
end Auto.aux_caseThree
