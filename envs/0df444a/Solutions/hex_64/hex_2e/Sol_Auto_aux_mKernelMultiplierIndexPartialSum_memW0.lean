-- Prove2me | solution 1 for Auto.aux_mKernelMultiplierIndexPartialSum_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:53:08.338924+00:00
-- url     : https://prove2.me/submissions/ae8f1366-fc0d-4a6b-9a50-a7770834e098

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hMι : ∀ ι, MemW0 (Mι ι)) (N : ℕ) :
    MemW0 (mKernelMultiplierIndexPartialSum γ Mι N) := by
  classical
  unfold mKernelMultiplierIndexPartialSum
  have hsum : MemW0 (fun x : Auto.RealVector γ.k ×
      Auto.RealVector γ.k =>
      ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
        (if hξ : ξ ∈ multiplierIndexSet γ then Mι ⟨ξ, hξ⟩ else 0) x) := by
    apply Auto.aux_memW0_finset_sum
    intro ξ hξ
    have hmem : ξ ∈ multiplierIndexSet γ := (Finset.mem_filter.mp hξ).2
    simpa [hmem] using hMι ⟨ξ, hmem⟩
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply]
end Auto
