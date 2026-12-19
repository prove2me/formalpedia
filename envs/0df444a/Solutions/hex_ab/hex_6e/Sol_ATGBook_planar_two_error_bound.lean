-- Prove2me | solution 1 for ATGBook.planar_two_error_bound
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:20:56.569477+00:00
-- url     : https://prove2.me/submissions/47f528b0-326d-4fb1-8a67-9a2981769f5d

import Mathlib
import Definitions.hex_2a.hex_48.Def_ATGBook_Setup

set_option autoImplicit false
open ATGBook
open Filter Topology

private noncomputable def model : Setup where
  Tensor := ℝ
  w := id
  P := id
  diamS := 0
  DeltaS := 0
  entryCount := fun _ => 1
  norm := abs
  pow := fun y n => n * y
  twoError := fun _ _ _ _ _ _ _ => True
  wireLength := id

theorem solution : ¬ (∀ (S : Setup) (Y Z G L : S.Tensor) (b q : ℕ) (ε : ℝ)
    (_h : S.twoError Y Z G L b q ε) (_hq : 1 ≤ q) (_hε : 0 ≤ ε)
    (α β θ : ℝ) (_hα : α = log2 (1 + 3 * ε)) (_hβ : β = (b : ℝ) / ((b : ℝ) + (q : ℝ)))
    (_hθ : θ = 1 - α - β) (_hθpos : 0 < θ),
    θ * S.w Y - S.P Z ≤ (α + β) * S.diamS * log2 (S.entryCount Y : ℝ) + S.DeltaS * log2 3) := by
  intro claim
  have h := claim model (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) 0 1 0 trivial le_rfl le_rfl
    0 0 1 (by simp [log2]) (by simp) (by norm_num) (by norm_num)
  simp [model] at h
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) h
