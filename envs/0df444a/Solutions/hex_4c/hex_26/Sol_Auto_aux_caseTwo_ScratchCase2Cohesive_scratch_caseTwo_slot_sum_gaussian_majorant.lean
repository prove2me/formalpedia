-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_slot_sum_gaussian_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:42.677131+00:00
-- url     : https://prove2.me/submissions/c0d5ff65-e135-4520-a054-8a73b030ca9d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_5f.hex_98.Thm_Auto_aux_dyadic_gaussian_pair_summable
public import Theorems.hex_90.hex_8f.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotNat_spaced
public import Theorems.hex_cf.hex_f8.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoLambda_spaced
public import Theorems.hex_96.hex_e4.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_slot_gaussian_majorant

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
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (j : ℤ) (v : RealPlane) :
    ∑ b ∈ ScratchCase2Witness.caseTwoB,
      aux_kernelBracketProduct
        (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ ScratchCase2Witness.caseTwoB,
            aux_dominatingGaussianTerm
              (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
              (ScratchCase2Witness.caseTwoOrientation γ i
                (scratch_caseTwoLambda γ ι i) b) j v := by
  classical
  let T : ℕ → (Fin 2 → ℕ) → ℝ := fun b m =>
    aux_gaussianDominationWeight m *
      aux_dominatingGaussianTerm
        (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
        (ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i) b) j v
  have hslot (b : ℕ) (hb : b ∈ ScratchCase2Witness.caseTwoB) :
      aux_kernelBracketProduct
        (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v ≤
        (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, T b m := by
    have hbase := scratch_caseTwo_slot_gaussian_majorant
      (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b).1
      (ScratchCase2Witness.caseTwoSlotNat_spaced γ i (scratch_caseTwoLambda γ ι i)
        (scratch_caseTwoLambda_spaced γ ι i) b)
      (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b).2 j v
    change aux_kernelBracketProduct
        (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v ≤
      (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ,
        aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm
            (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
            (ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i) b) j v
    unfold ScratchCase2Witness.caseTwoScales ScratchCase2Witness.caseTwoOrientation
    exact hbase
  have hsum (b : ℕ) (hb : b ∈ ScratchCase2Witness.caseTwoB) : Summable (T b) := by
    have hbase := aux_dyadic_gaussian_pair_summable
      (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b).1
      (ScratchCase2Witness.caseTwoSlotNat_spaced γ i (scratch_caseTwoLambda γ ι i)
        (scratch_caseTwoLambda_spaced γ ι i) b)
      (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b).2 j v
    change Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
          (ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i) b) j v)
    unfold ScratchCase2Witness.caseTwoScales ScratchCase2Witness.caseTwoOrientation
    exact hbase
  calc
    ∑ b ∈ ScratchCase2Witness.caseTwoB,
        aux_kernelBracketProduct
          (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v ≤
        ∑ b ∈ ScratchCase2Witness.caseTwoB,
          (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, T b m :=
      Finset.sum_le_sum fun b hb => hslot b hb
    _ = (8 * Real.exp (2 * Real.pi)) *
        ∑ b ∈ ScratchCase2Witness.caseTwoB, ∑' m : Fin 2 → ℕ, T b m := by
      rw [Finset.mul_sum]
    _ = (8 * Real.exp (2 * Real.pi)) *
        ∑' m : Fin 2 → ℕ, ∑ b ∈ ScratchCase2Witness.caseTwoB, T b m := by
      rw [Summable.tsum_finsetSum hsum]
    _ = _ := by
      congr 2
      funext m
      dsimp [T]
      rw [Finset.mul_sum]
end Auto.aux_caseTwo.ScratchCase2Cohesive
