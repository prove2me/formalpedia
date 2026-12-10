-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.cert_c09_1kbps_het_horizon_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:15:31.744535+00:00
-- url     : https://prove2.me/submissions/ae867036-41bd-4951-9916-a382c79c995a

theorem solution :
    3066 * 32610 < 100000 * 1000 /\
    100000 * 1000 < 3067 * 32609 /\
    2048 < 3066 /\
    3067 < 4096 /\
    762 * 10000 < 11 * 693147 /\
    12 * 693148 < 832 * 10000 := by
  decide
