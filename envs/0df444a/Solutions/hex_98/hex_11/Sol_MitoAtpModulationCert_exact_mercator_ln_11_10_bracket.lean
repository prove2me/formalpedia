-- Prove2me | solution 1 for MitoAtpModulationCert.exact_mercator_ln_11_10_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:58:34.426901+00:00
-- url     : https://prove2.me/submissions/98692b56-dc05-4317-a00a-718b9140a5fa

theorem solution :
    12000 - 600 + 40 - 3 = 11437 /\
    150 - 75 / 10 = 143 /\
    143 * 80 = 11440 /\
    11437 < 11440 /\
    953 * 120000 < 11437 * 10000 /\
    143 * 10000 < 954 * 1500 := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩
