-- Prove2me | solution 1 for norm_picardTerm_le_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:16.348822+00:00
-- url     : https://prove2.me/submissions/97b63e5d-c189-4c49-9ad7-b3d765da9dcc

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
theorem _root_.solution {C : ℝ → 𝔸} {M : ℝ}
    (hM : ∀ t, ‖C t‖ ≤ M) {T : ℝ} (n : ℕ) {t : ℝ} (ht : |t| ≤ T) :
    ‖picardTerm C n t‖ ≤ ‖(1 : 𝔸)‖ * ((M * T) ^ n / n.factorial) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  calc ‖picardTerm C n t‖ ≤ ‖(1 : 𝔸)‖ * (M * |t|) ^ n / n.factorial :=
        norm_picardTerm_le hM n t
    _ ≤ ‖(1 : 𝔸)‖ * (M * T) ^ n / n.factorial := by gcongr
    _ = _ := by ring
