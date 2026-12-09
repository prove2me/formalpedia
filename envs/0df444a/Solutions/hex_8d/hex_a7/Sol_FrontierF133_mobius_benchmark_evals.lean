-- Prove2me | solution 1 for FrontierF133.mobius_benchmark_evals
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:30:54.088435+00:00
-- url     : https://prove2.me/submissions/006967ff-355b-49f1-84b9-533f5822e060

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution :
    chebV4 2 = 11 ∧ chebT2 3 = 26 ∧ pellLucasH 2 = 3 := by
  refine ⟨by decide, by decide, by decide⟩
