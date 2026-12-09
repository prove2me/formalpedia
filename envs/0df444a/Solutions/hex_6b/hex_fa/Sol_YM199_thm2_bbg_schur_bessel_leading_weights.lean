-- Prove2me | solution 1 for YM199.thm2_bbg_schur_bessel_leading_weights
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:22:50.346721+00:00
-- url     : https://prove2.me/submissions/d07ae1ae-ff82-4876-b78b-6e9cc2c6f05b

theorem solution :
    (2 * (2 - 1) * (2 - 0) * (1 - 0) = 4) /\
    (4 = 1 * (2 * 1 * 1) * (2 * 1 * 1)) /\
    (2 * (3 - 1) * (3 - 0) * (1 - 0) = 12) /\
    (12 * 3 = (6 * 1 * 1) * (6 * 1 * 1)) /\
    (2 * (3 - 2) * (3 - 0) * (2 - 0) = 12) /\
    (12 * 12 = (6 * 2 * 1) * (6 * 2 * 1)) /\
    (2 * (4 - 1) * (4 - 0) * (1 - 0) = 24) /\
    (24 * 24 = (24 * 1 * 1) * (24 * 1 * 1)) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))
