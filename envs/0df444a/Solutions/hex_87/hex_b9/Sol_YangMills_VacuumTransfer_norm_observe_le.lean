-- Prove2me | solution 1 for YangMills.VacuumTransfer.norm_observe_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:57:10.779749+00:00
-- url     : https://prove2.me/submissions/05d6365a-db6e-4c03-b644-0909785217d8

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
import Theorems.hex_e9.hex_c0.Thm_YangMills_VacuumTransfer_norm_iterate
import Mathlib
open scoped ComplexConjugate BigOperators
open Filter Topology
open YangMills
open YangMills.VacuumTransfer


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : VacuumTransfer H) {r : ℝ} (hr0 : 0 ≤ r)
    (hgap : ∀ x, ‖V.T (V.Q x)‖ ≤ r * ‖V.Q x‖) (n : ℕ) (x : H) :
    ‖V.observe x n‖ ≤ r ^ n * (‖V.Q x‖ * ‖V.Q x‖) := by
  calc
    ‖V.observe x n‖ = ‖inner ℂ (V.Q x) (V.step n (V.Q x))‖ := rfl
    _ ≤ ‖V.Q x‖ * ‖V.step n (V.Q x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖V.Q x‖ * (r ^ n * ‖V.Q x‖) :=
      mul_le_mul_of_nonneg_left (V.norm_iterate hr0 hgap n x) (norm_nonneg _)
    _ = r ^ n * (‖V.Q x‖ * ‖V.Q x‖) := by ring
