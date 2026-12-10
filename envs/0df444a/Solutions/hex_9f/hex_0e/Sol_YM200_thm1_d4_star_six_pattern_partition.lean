-- Prove2me | solution 1 for YM200.thm1_d4_star_six_pattern_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:09:25.223935+00:00
-- url     : https://prove2.me/submissions/041fb2e5-9724-423e-a5ca-f27fb9a3c8e1

theorem solution :
    (160 + 384 + 48 + 24 + 16 + 32 = 664) /\
    (16 + 32 = 48) /\
    (48 + 24 = 72) /\
    (160 + 32 = 192) /\
    (384 + 24 + 32 = 440) /\
    (48 + 24 + 384 + 16 + 32 = 504) /\
    (32 * 3 = 12 * 8) /\
    (18 * 4 = 12 * 6) /\
    (48 * 4 = 12 * 16) /\
    (144 * 4 = 12 * 48) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro rfl rfl))))))))
