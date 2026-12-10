-- Prove2me | solution 2 for ThooftVorticesCerts.kraft_constants_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:41:46.969474+00:00
-- url     : https://prove2.me/submissions/28c1bf5b-4d97-4d80-b2c2-ad9d811afb82

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution : checkKraftConstants = true := by decide +kernel
