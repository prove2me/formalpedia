-- Prove2me | solution 1 for MitoAtpModulationCert.bulk_vs_micro_thermal_length_amplification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:00:32.423594+00:00
-- url     : https://prove2.me/submissions/7c56ba88-25e9-4bc3-8ef9-74d28b36107e

theorem solution (L R : Int) (_hR : 0 < R) (hRatio : 2000 * R <= L) :
    2000 * R <= L /\
    1000 * 2 = 2000 := by
  exact ⟨hRatio, rfl⟩
