-- Prove2me | solution 1 for summable_picardTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:36.323617+00:00
-- url     : https://prove2.me/submissions/acfe90a9-c569-4806-b0eb-43dc89f3dffb

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_09.hex_b6.Thm_norm_picardTerm_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (t : ℝ) : Summable fun n => picardTerm C n t :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M * |t|)).mul_left ‖(1 : 𝔸)‖)
    fun n => by
      have := norm_picardTerm_le hM n t
      rwa [mul_div_assoc] at this
