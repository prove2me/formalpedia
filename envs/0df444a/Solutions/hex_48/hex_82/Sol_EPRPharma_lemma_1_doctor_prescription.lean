-- Prove2me | solution 1 for EPRPharma.lemma_1_doctor_prescription
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:32.603224+00:00
-- url     : https://prove2.me/submissions/df5289cd-0923-42e1-8aac-282c73b81fb0

import Mathlib
import Definitions.hex_00.hex_6d.Def_EPRPharma_doctorQ

open EPRPharma

theorem solution (P : Params) (d : Decision) (θn : ℝ)
    (hθ : θn ∈ Set.Icc (0:ℝ) 1) :
    (d.etaD < d.p + P.od * (1 - d.etaP) → doctorQ P d θn = θn) ∧
      (d.p + P.od * (1 - d.etaP) ≤ d.etaD → doctorQ P d θn = 1) := by
  have diff (a b : ℝ) : Ud P d θn a - Ud P d θn b =
      (d.etaD - (d.p + P.od * (1 - d.etaP))) * (a - b) := by
    unfold Ud
    ring
  have left : θn ∈ Set.Icc θn (1 : ℝ) := ⟨le_rfl, hθ.2⟩
  unfold doctorQ
  constructor
  · intro hlt
    apply IsGreatest.csSup_eq
    refine ⟨⟨left, ?_⟩, ?_⟩
    · intro q hq
      rw [← sub_nonpos, diff]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hlt).le (sub_nonneg.mpr hq.1)
    · intro q hq
      apply le_of_not_gt
      intro hgt
      have hbad := sub_nonneg.mpr (hq.2 θn left)
      rw [diff] at hbad
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hgt)).not_ge hbad
  · intro hle
    apply IsGreatest.csSup_eq
    refine ⟨⟨⟨hθ.2, le_rfl⟩, ?_⟩, ?_⟩
    · intro q hq
      rw [← sub_nonpos, diff]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr hq.2)
    · intro q hq
      exact hq.1.2
