-- Prove2me | solution 1 for Auto.telescopingTerms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:56.094517+00:00
-- url     : https://prove2.me/submissions/565af5ed-7f2d-47e6-a085-b1a1d38e5176

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_4d.hex_89.Thm_Auto_aux_gaussianDifference_mem
public import Theorems.hex_35.hex_95.Thm_Auto_aux_gammaBoundaryProduct_memW0
public import Theorems.hex_24.hex_bc.Thm_Auto_aux_eLpNorm_one_gammaBoundaryProduct
public import Theorems.hex_75.hex_0d.Thm_Auto_aux_double_telescope
public import Theorems.hex_f9.hex_ce.Thm_Auto_aux_kernelSequenceSeminorm_le_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (gaussianDifference γ) ∧
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (fun j => ∑ i, sandwichKernel γ (gaussianDifference γ) i j) ≤ 2 := by
  refine ⟨aux_gaussianDifference_mem γ, ?_⟩
  exact aux_kernelSequenceSeminorm_le_two γ.one_le_k γ.k_le_n
    (aux_gammaBoundaryProduct γ)
    (fun j => ∑ i, sandwichKernel γ (gaussianDifference γ) i j)
    (fun j => aux_gammaBoundaryProduct_memW0 γ j)
    (fun j => aux_eLpNorm_one_gammaBoundaryProduct γ j)
    (fun J y => by
      simpa only [Finset.sum_apply] using aux_double_telescope γ J y)
end Auto
