-- Prove2me | solution 1 for YM194Core.thm5_dk_shatter_pi_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:00:07.966604+00:00
-- url     : https://prove2.me/submissions/73153815-4f77-4163-ae62-83ac54dbb1c1

theorem solution :
    (20000 * (100000 * 100000) < 2027 * (314159 * 314159))
    ∧ (1000 * (20000 * (100000 * 100000)) < 2027 * (314159 * 314159) * 1000) :=
  ⟨by decide, by decide⟩
