-- Prove2me | solution 1 for MitoUscDressedThermoCert.virtual_exceeds_thermal_5000x
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:36:20.95785+00:00
-- url     : https://prove2.me/submissions/31192244-074d-4466-b280-0ca1b577bf71

theorem solution :
    64 * 100 > 6177 /\
    64 * 500000 > 5180 * 6177 /\
    64 * 500000 < 5181 * 6177 := by
  exact ⟨by omega, by omega, by omega⟩
