-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_le_of_prefix_tendsto_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:40.036029+00:00
-- url     : https://prove2.me/submissions/cc384daf-5349-4233-8fe0-3566464714a7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_7b.hex_ab.Thm_Auto_aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : KernelSequence k) (P : ℕ → KernelSequence k) (A : ℝ≥0∞)
    (hM : MemKernelSequence k M) (hP : ∀ N, MemKernelSequence k (P N))
    (hbound : ∀ N, kernelSequenceSeminorm n k hk hkn (P N) ≤ A)
    (hconv : ∀ J : {J : ℕ // 0 < J}, Tendsto (fun N => eLpNorm
      (fun y => (∑ j ∈ Finset.range J.1, P N (j : ℤ) y) -
        ∑ j ∈ Finset.range J.1, M (j : ℤ) y) 1 volume) atTop (nhds 0)) :
    kernelSequenceSeminorm n k hk hkn M ≤ A :=
  aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
    hk hkn M P A hM hP hbound hconv
end Auto
