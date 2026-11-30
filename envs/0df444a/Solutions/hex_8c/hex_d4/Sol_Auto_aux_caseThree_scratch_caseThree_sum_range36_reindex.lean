-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_sum_range36_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:58.709976+00:00
-- url     : https://prove2.me/submissions/1b99e9bf-1920-4606-95aa-8dba31380e8a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_67.hex_4c.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_encode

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
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ) {R : Type*} [AddCommMonoid R]
    (F : SequencePair × Fin 2 → R) :
    ∑ b ∈ scratch_caseThreeB, F (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) =
      ∑ k : Fin 6, ∑ e : Fin 2, ∑ r : Fin 3,
        F (scratch_caseThreeExactSlotOf (scratch_caseThreeLambda lamMinus lamPlus e)
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by
  classical
  calc
    ∑ b ∈ scratch_caseThreeB, F (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) =
        ∑ b : Fin 36, F (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) := by
      simpa [scratch_caseThreeB] using
        (Finset.sum_range (fun b : ℕ => F (scratch_caseThreeSlotNat γ i lamMinus lamPlus b)))
    _ = ∑ ker : (Fin 6 × Fin 2) × Fin 3,
        F (scratch_caseThreeExactSlotOf (scratch_caseThreeLambda lamMinus lamPlus ker.1.2)
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm ker.1.1)) ker.2) := by
      let e12 : Fin 6 × Fin 2 ≃ Fin 12 := finProdFinEquiv
      let E : (Fin 6 × Fin 2) × Fin 3 ≃ Fin 36 :=
        (Equiv.prodCongr e12 (Equiv.refl (Fin 3))).trans finProdFinEquiv
      symm
      refine Fintype.sum_equiv E
        (fun ker => F (scratch_caseThreeExactSlotOf
          (scratch_caseThreeLambda lamMinus lamPlus ker.1.2)
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm ker.1.1)) ker.2))
        (fun b => F (scratch_caseThreeSlotNat γ i lamMinus lamPlus b)) ?_
      intro ker
      apply congrArg F
      dsimp [E, e12, Equiv.prodCongr, finProdFinEquiv]
      convert
        (scratch_caseThreeSlotNat_encode γ i lamMinus lamPlus ker.1.1 ker.1.2 ker.2).symm using 1
      congr 1
      change ker.2.1 + 3 * (ker.1.2.1 + 2 * ker.1.1.1) =
        (ker.1.1.1 * 2 + ker.1.2.1) * 3 + ker.2.1
      omega
    _ = ∑ k : Fin 6, ∑ e : Fin 2, ∑ r : Fin 3,
        F (scratch_caseThreeExactSlotOf (scratch_caseThreeLambda lamMinus lamPlus e)
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by
      simp only [Fintype.sum_prod_type]
end Auto.aux_caseThree
