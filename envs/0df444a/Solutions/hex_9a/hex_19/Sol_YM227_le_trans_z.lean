-- Prove2me | solution 1 for YM227.le_trans_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:22:04.53101+00:00
-- url     : https://prove2.me/submissions/efb877d2-ca4a-4462-b5ab-27cefa61c427

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c :=
  Nat.le_trans h1 h2
