-- Prove2me | solution 1 for Conway99Terwilliger.involution_only_f1_or_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:23:33.179076+00:00
-- url     : https://prove2.me/submissions/2e0b1828-1fcd-4f8b-9f98-1d48a0ee79bb

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (List.range 50).all (fun k =>
      let f := 2 * k + 1
      if f == 1 || f == 99 then true else !(invFHasCandidate f)) = true := by decide
