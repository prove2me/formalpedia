-- Prove2me | solution 1 for MitoAtpModulationCert.arrhenius_delta_t_brackets_310k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:59:30.73639+00:00
-- url     : https://prove2.me/submissions/0a3e2904-fbe5-4472-bf5e-e91bd36901de

theorem solution :
    152 * (518200 - 2545) < 310 * 2545 * 100 /\
    310 * 2547 * 100 < 154 * (518200 - 2547) /\
    190 * (414560 - 2545) < 310 * 2545 * 100 /\
    126 * (621840 - 2545) < 310 * 2545 * 100 := by
  exact ⟨by decide, by decide, by decide, by decide⟩
