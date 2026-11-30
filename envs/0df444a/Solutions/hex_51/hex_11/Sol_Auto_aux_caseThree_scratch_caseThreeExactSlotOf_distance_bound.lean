-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeExactSlotOf_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:21.239521+00:00
-- url     : https://prove2.me/submissions/d215a197-b8ea-499e-8042-753f1f6ae983

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
public import Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
public import Theorems.hex_8b.hex_2f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernel_coordinate_distance
public import Theorems.hex_9a.hex_f1.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_distance_of_bounds
public import Theorems.hex_80.hex_10.Thm_Auto_aux_caseThree_scratch_caseThree_hKernel_pair_distance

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
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) (e : Fin 2)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (r : Fin 3) :
    sequencePairDistance
      (scratch_caseThreeExactSlotOf
        (scratch_caseThreeLambda (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) e) q r).1 ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
  let lam : ℤ → ℝ := scratch_caseThreeLambda
    (scratch_caseThreeLambdaMinus γ ι i) (scratch_caseThreeLambdaPlus γ ι i) e
  have hlam : SpacedSequence lam := by
    fin_cases e
    · simpa [lam, scratch_caseThreeLambda] using scratch_caseThreeLambdaMinus_spaced γ ι i
    · simpa [lam, scratch_caseThreeLambda] using scratch_caseThreeLambdaPlus_spaced γ ι i
  have hlamq : ∀ s : Fin 2, SequenceDistance lam (q.1 s) ≤
      ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
    intro s
    fin_cases e
    · change SequenceDistance (scratch_caseThreeLambdaMinus γ ι i) (q.1 s) ≤ _
      convert scratch_caseThree_centralLambda_hKernel_coordinate_distance
        γ i ι.1.2 hcentral 0 q hq s using 1
      congr 1
      funext j
      simp [scratch_caseThreeLambdaMinus]
    · change SequenceDistance (scratch_caseThreeLambdaPlus γ ι i) (q.1 s) ≤ _
      convert scratch_caseThree_centralLambda_hKernel_coordinate_distance
        γ i ι.1.2 hcentral 1 q hq s using 1
      congr 1
      funext j
      simp [scratch_caseThreeLambdaPlus]
  have hqq := scratch_caseThree_hKernel_pair_distance γ i q hq
  simpa [lam] using scratch_caseThreeExactSlotOf_distance_of_bounds lam hlam q (by
    intro s
    have hvalid := aux_hKernelGaussianMultiset_valid γ i q hq
    fin_cases s
    · exact hvalid.1.1
    · exact hvalid.2.1) (2 * geometricDelta γ) hlamq hqq r
end Auto.aux_caseThree
