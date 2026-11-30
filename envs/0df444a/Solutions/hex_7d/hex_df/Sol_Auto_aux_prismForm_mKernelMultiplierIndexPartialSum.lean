-- Prove2me | solution 1 for Auto.aux_prismForm_mKernelMultiplierIndexPartialSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:12.722143+00:00
-- url     : https://prove2.me/submissions/f556b5fa-da23-4fb6-949f-dc66667ba7a7

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4c.hex_09.Thm_Auto_aux_prismForm_finset_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hMι : ∀ ι, MemW0 (Mι ι))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) (N : ℕ) :
    Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
        (mKernelMultiplierIndexPartialSum γ Mι N) (fun i => F i) =
      prismMultiplierIndexPartialSum γ Mι F N := by
  classical
  unfold prismMultiplierIndexPartialSum
  unfold mKernelMultiplierIndexPartialSum
  have hfun :
      (∑ ξ ∈ aux_multiplierIndexTruncation γ N,
        if hξ : ξ ∈ multiplierIndexSet γ then Mι ⟨ξ, hξ⟩ else 0) =
      (fun y => ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
        (if hξ : ξ ∈ multiplierIndexSet γ then Mι ⟨ξ, hξ⟩ else 0) y) := by
    funext y
    simp only [Finset.sum_apply]
  rw [hfun]
  rw [aux_prismForm_finset_sum γ.one_le_k γ.k_le_n]
  · apply Finset.sum_congr rfl
    intro ξ hξ
    have hmem : ξ ∈ multiplierIndexSet γ := (Finset.mem_filter.mp hξ).2
    simp [hmem]
  · intro ξ hξ
    have hmem : ξ ∈ multiplierIndexSet γ := (Finset.mem_filter.mp hξ).2
    simpa [hmem] using hMι ⟨ξ, hmem⟩
end Auto
