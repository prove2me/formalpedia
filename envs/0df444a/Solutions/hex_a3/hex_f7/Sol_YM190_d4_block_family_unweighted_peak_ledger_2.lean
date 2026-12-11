-- Prove2me | solution 2 for YM190.d4_block_family_unweighted_peak_ledger
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:55:52.830163+00:00
-- url     : https://prove2.me/submissions/da0c554e-30de-46ac-8f80-b886c4aca54d

theorem solution :
    (0 < 28) ∧
    (7 < 28) ∧
    (88 < 28 * 9) ∧
    (392 < 28 * 15) ∧
    (452 < 28 * 17) ∧
    (840 < 28 * 31) ∧
    (53 < 28 * 2) ∧
    (1190 < 28 * 46) ∧
    (25 < 28) ∧
    (160 < 28 * 7) ∧
    (40 < 28 * 3) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩
