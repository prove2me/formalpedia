-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.cert_c14_10mbps_holevo_vs_het_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:16:28.169029+00:00
-- url     : https://prove2.me/submissions/3275c405-a345-42cf-9a82-340a92f17fef

theorem solution :
    358 * 2790 < 10 * 100000 /\
    10 * 100000 < 359 * 2790 /\
    10 * 1000 < 32609 := by
  decide
