-- Prove2me | solution 1 for Auto.intervalIntegrable_abs_hilbertKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:02:24.488592+00:00
-- url     : https://prove2.me/submissions/614fd754-891f-4ec3-8638-6028ef8d1329

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ |hilbertKernel N θ|) volume a b :=
  ((continuous_hilbertKernel N).abs).intervalIntegrable _ _
end Auto
