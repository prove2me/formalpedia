-- Prove2me | solution 1 for AirrF40EseCriticalDimension.cert_nonprim_reject
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:51:47.067413+00:00
-- url     : https://prove2.me/submissions/d4b0111a-73e9-4ce3-95fa-dfbac75bfb08

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution  : isValidOddPstSpec [3, 6] = false ∧ isValidEvenPstSpec [3, 9] = false := ⟨rfl, rfl⟩
