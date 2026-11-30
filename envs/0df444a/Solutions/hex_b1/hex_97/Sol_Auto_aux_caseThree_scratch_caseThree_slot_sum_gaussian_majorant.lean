-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_slot_sum_gaussian_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:09.69636+00:00
-- url     : https://prove2.me/submissions/bf35f330-fa83-45f5-8054-fd84b513654a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_5f.hex_98.Thm_Auto_aux_dyadic_gaussian_pair_summable
public import Theorems.hex_69.hex_1f.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_spaced
public import Theorems.hex_a8.hex_0a.Thm_Auto_aux_caseThree_scratch_caseThree_slot_gaussian_majorant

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
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (hminus : SpacedSequence lamMinus) (hplus : SpacedSequence lamPlus)
    (j : ℤ) (v : RealPlane) :
    ∑ b ∈ scratch_caseThreeB,
      aux_kernelBracketProduct
        (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ scratch_caseThreeB,
            aux_dominatingGaussianTerm
              (scratch_caseThreeScales γ i lamMinus lamPlus b m)
              (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v := by
  classical
  let T : ℕ → (Fin 2 → ℕ) → ℝ := fun b m =>
    aux_gaussianDominationWeight m *
      aux_dominatingGaussianTerm
        (scratch_caseThreeScales γ i lamMinus lamPlus b m)
        (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v
  have hslot (b : ℕ) (hb : b ∈ scratch_caseThreeB) :
      aux_kernelBracketProduct
        (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v ≤
        (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, T b m := by
    have hbase := scratch_caseThree_slot_gaussian_majorant
      (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1
      (scratch_caseThreeSlotNat_spaced γ i lamMinus lamPlus hminus hplus b)
      (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).2 j v
    change aux_kernelBracketProduct
        (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v ≤
      (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ,
        aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm
            (scratch_caseThreeScales γ i lamMinus lamPlus b m)
            (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v
    unfold scratch_caseThreeScales scratch_caseThreeOrientation
    exact hbase
  have hsum (b : ℕ) (hb : b ∈ scratch_caseThreeB) : Summable (T b) := by
    have hbase := aux_dyadic_gaussian_pair_summable
      (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1
      (scratch_caseThreeSlotNat_spaced γ i lamMinus lamPlus hminus hplus b)
      (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).2 j v
    change Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (scratch_caseThreeScales γ i lamMinus lamPlus b m)
          (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v)
    unfold scratch_caseThreeScales scratch_caseThreeOrientation
    exact hbase
  calc
    ∑ b ∈ scratch_caseThreeB,
        aux_kernelBracketProduct
          (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v ≤
        ∑ b ∈ scratch_caseThreeB,
          (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, T b m :=
      Finset.sum_le_sum fun b hb => hslot b hb
    _ = (8 * Real.exp (2 * Real.pi)) *
        ∑ b ∈ scratch_caseThreeB, ∑' m : Fin 2 → ℕ, T b m := by
      rw [Finset.mul_sum]
    _ = (8 * Real.exp (2 * Real.pi)) *
        ∑' m : Fin 2 → ℕ, ∑ b ∈ scratch_caseThreeB, T b m := by
      rw [Summable.tsum_finsetSum hsum]
    _ = _ := by
      congr 2
      funext m
      dsimp [T]
      rw [Finset.mul_sum]
end Auto.aux_caseThree
