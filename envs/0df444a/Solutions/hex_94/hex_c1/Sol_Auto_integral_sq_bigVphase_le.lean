-- Prove2me | solution 1 for Auto.integral_sq_bigVphase_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:20:49.134046+00:00
-- url     : https://prove2.me/submissions/a4828a77-6c82-46dc-8aae-4f9baad658f1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_8d.hex_d6.Thm_Auto_estimate_2_8
public import Theorems.hex_16.hex_5a.Thm_Auto_orderedSuperorthogonal_phaseFamily
public import Theorems.hex_9b.hex_b6.Thm_Auto_nrmS_phaseFamily
public import Theorems.hex_14.hex_c1.Thm_Auto_bestConst_phaseFamily

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (θ : ℝ) :
    ∫ x, bigVphase f θ x ^ 2 ∂μ
      ≤ 4 * (hilbertKernelL1 N ^ 2 * (bestConst μ f ^ 2 * nrmS μ f ^ 2)) := by
  have h := estimate_2_8 (orderedSuperorthogonal_phaseFamily hf θ)
  rwa [bestConst_phaseFamily, nrmS_phaseFamily] at h
end Auto
