-- Prove2me | solution 1 for MindUploadingTheory.binary_private_reconstruction_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:22:32.448102+00:00
-- url     : https://prove2.me/submissions/83cbc6f9-bf7a-4fcc-b972-1a27a5e55935

import Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy

theorem solution
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : Bool → ℝ) (hp : MindUploadingTheory.validBinaryChannel p)
    (hpriv : MindUploadingTheory.binaryDifferentialPrivacy ε δ p) :
    (1 - δ) / (1 + Real.exp ε) ≤ MindUploadingTheory.binaryWorstError p := by
  have h := hpriv false true {false}
  simp [MindUploadingTheory.binaryEventProbability] at h
  have hpos : 0 < 1 + Real.exp ε := by positivity
  rw [div_le_iff₀ hpos]
  unfold MindUploadingTheory.binaryWorstError
  have he := Real.exp_pos ε
  by_contra hc
  rw [not_le] at hc
  have m1 := le_max_left (p false) (1 - p true)
  have m2 := le_max_right (p false) (1 - p true)
  set m := max (p false) (1 - p true)
  have hm : 0 ≤ m := le_trans (hp false).1 m1
  nlinarith [mul_le_mul_of_nonneg_left m2 he.le, mul_le_mul_of_nonneg_right m1 hpos.le]

