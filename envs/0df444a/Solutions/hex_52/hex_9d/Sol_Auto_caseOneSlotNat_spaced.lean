-- Prove2me | solution 1 for Auto.caseOneSlotNat_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:36.220534+00:00
-- url     : https://prove2.me/submissions/7d1bb905-e5f6-4e3b-bbba-acf4af1411bc

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_84.hex_03.Thm_Auto_caseOneOccurrence_mem
public import Theorems.hex_6f.hex_c6.Thm_Auto_caseOneExactSlotOf_spaced
public import Theorems.hex_62.hex_f2.Thm_Auto_caseOneLambda_spaced

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) :
    ∀ r : Fin 2, SpacedSequence ((caseOneSlotNat γ ι i b).1 r) := by
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let k : Fin P.card := Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm
    (caseOneSlotIndex b).1
  let q : SequencePair × Fin 2 := caseOneOccurrence P k
  have hqmem : q ∈ P := by
    exact caseOneOccurrence_mem P k
  have hvalid := aux_hKernelGaussianMultiset_valid γ i q hqmem
  have hq : ∀ r : Fin 2, SpacedSequence (q.1 r) := by
    intro r
    fin_cases r
    · exact hvalid.1.1
    · exact hvalid.2.1
  have hslot := caseOneExactSlotOf_spaced (caseOneLambda γ ι i)
    (caseOneLambda_spaced γ ι i) q hq (caseOneSlotIndex b).2
  simpa [caseOneSlotNat, P, k, q] using hslot
end Auto
