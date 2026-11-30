-- Prove2me | solution 1 for ProbabilityTheory.Kernel.entropy_condKernel_le_entropy_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:53:55.238682+00:00
-- url     : https://prove2.me/submissions/377b3894-3f8f-4dba-bc46-db4cc96c0fed

module
public import Definitions.hex_81.hex_37.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Kernel_Composition_Comp
public import Definitions.hex_c5.hex_28.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_Basic
public import Definitions.hex_e1.hex_bd.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_MutualInfo
public import Theorems.hex_28.hex_e9.Thm_ProbabilityTheory_Kernel_mutualInfo_nonneg
public import Theorems.hex_17.hex_f7.Thm_ProbabilityTheory_Kernel_mutualInfo_eq_snd_sub
public import Theorems.hex_3c.hex_0d.Thm_ProbabilityTheory_Kernel_AEFiniteKernelSupport_snd


set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory Real
open scoped ENNReal NNReal Topology ProbabilityTheory
open ProbabilityTheory ProbabilityTheory.Kernel
variable {Ω S T U V : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  {κ : Kernel T S} {μ : Measure T} {X : Ω → S} {Y : Ω → U}
variable [MeasurableSingletonClass S] [MeasurableSingletonClass U]
variable [MeasurableSingletonClass T]
variable [Countable S] [Countable T]
variable [Countable U]
namespace ProbabilityTheory.Kernel
theorem _root_.solution [Nonempty U]
    {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    Hk[condKernel κ, μ ⊗ₘ (fst κ)] ≤ Hk[snd κ, μ] := by
  rw [← sub_nonneg, ← mutualInfo_eq_snd_sub hκ]
  exact mutualInfo_nonneg hκ
end ProbabilityTheory.Kernel
