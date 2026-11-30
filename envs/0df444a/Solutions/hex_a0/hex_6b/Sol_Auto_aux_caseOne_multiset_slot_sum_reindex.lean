-- Prove2me | solution 1 for Auto.aux_caseOne_multiset_slot_sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:34.620274+00:00
-- url     : https://prove2.me/submissions/41c5b276-30a1-4c23-8a82-09679872dabf

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0f.hex_6b.Thm_Auto_caseOne_sum_range30_reindex
public import Theorems.hex_bb.hex_92.Thm_Auto_aux_caseOneExactSlotTerm_eq_caseOneSlotProduct
public import Theorems.hex_23.hex_c8.Thm_Auto_aux_caseOne_multiset_sum_eq_occurrence_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    ((aux_hKernelGaussianMultiset γ i).map
      (fun q => ∑ r : Fin 5,
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i) q j v r)).sum =
      ∑ b ∈ caseOneB,
        aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) := by
  classical
  rw [aux_caseOne_multiset_sum_eq_occurrence_sum]
  have hsum :
      (∑ k : Fin 6, ∑ r : Fin 5,
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) j v r) =
      ∑ k : Fin (aux_hKernelGaussianMultiset γ i).card, ∑ r : Fin 5,
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i) k) j v r := by
    let e : Fin 6 ≃ Fin (aux_hKernelGaussianMultiset γ i).card :=
      finCongr (aux_hKernelGaussianMultiset_card γ i).symm
    refine Fintype.sum_equiv e
      (fun k => ∑ r : Fin 5,
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) j v r)
      (fun k => ∑ r : Fin 5,
        aux_caseOneExactSlotTerm (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i) k) j v r) ?_
    intro k
    simp [e]
  rw [← hsum]
  rw [caseOne_sum_range30_reindex γ ι i (aux_caseOneSlotProduct j v)]
  simp_rw [aux_caseOneExactSlotTerm_eq_caseOneSlotProduct]
end Auto
