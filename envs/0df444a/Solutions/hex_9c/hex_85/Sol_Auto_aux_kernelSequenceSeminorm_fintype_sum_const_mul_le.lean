-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_fintype_sum_const_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:25:32.74676+00:00
-- url     : https://prove2.me/submissions/9c7dcafb-1851-4efc-9824-03276647591b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_c2.hex_2a.Thm_Auto_aux_inductPositiveTerms_kernelSequenceSeminorm_fintype_sum_const_mul_le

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
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {β : Type*} [Fintype β] (S : β → KernelSequence r)
    (hS : ∀ b, MemKernelSequence r (S b)) (c : ℝ) (hc : 0 ≤ c) :
    kernelSequenceSeminorm n r hr hrn (fun j y => ∑ b, c * S b j y) ≤
      ∑ b, ENNReal.ofReal c * kernelSequenceSeminorm n r hr hrn (S b) :=
  aux_inductPositiveTerms.kernelSequenceSeminorm_fintype_sum_const_mul_le
    hr hrn S hS c hc
end Auto
