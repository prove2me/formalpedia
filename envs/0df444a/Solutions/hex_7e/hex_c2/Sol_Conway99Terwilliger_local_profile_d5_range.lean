-- Prove2me | solution 1 for Conway99Terwilliger.local_profile_d5_range
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:20:24.415017+00:00
-- url     : https://prove2.me/submissions/bd58f65a-b0db-488c-a8a4-4a98f6c18fcc

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (List.range 2).all (fun d1a =>
      (List.range 2).all (fun d1b =>
        (List.range 2).all (fun d2 =>
          if localProfileValid d1a d1b d2 then
            let d5 := 8 + d1a + d1b + d2
            (8 <= d5) && (d5 <= 10)
          else true))) = true := by decide
