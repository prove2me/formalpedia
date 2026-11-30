-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_to_slots_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:27.265521+00:00
-- url     : https://prove2.me/submissions/56349339-a168-4129-83a6-acfb6d9607b4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_e7.hex_47.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_occurrence_to_slots

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (v : RealPlane) :
    (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤
      (27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑ r : Fin 5, scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j v r := by
  let w0 : ℝ := (v.1 + v.2) / 2
  let w1 : ℝ := (v.2 - v.1) / 2
  have hv : (w0 - w1, w0 + w1) = v := by
    ext <;> dsimp [w0, w1] <;> ring
  have hv0 : w0 - w1 = v.1 := congrArg Prod.fst hv
  have hv1 : w0 + w1 = v.2 := congrArg Prod.snd hv
  have hraw := scratch_caseTwo_occurrence_to_slots γ hkn ι i j hnegative P hP q hqmem w0 w1
  simpa [hv0, hv1] using hraw
end Auto.aux_caseTwo.ScratchCase2Cohesive
