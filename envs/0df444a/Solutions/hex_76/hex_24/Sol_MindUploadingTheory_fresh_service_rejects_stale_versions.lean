-- Prove2me | solution 1 for MindUploadingTheory.fresh_service_rejects_stale_versions
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:06:26.799244+00:00
-- url     : https://prove2.me/submissions/3c00496c-3ffe-4a4f-953f-2c30df4fd9ac

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators

open MindUploadingTheory

theorem solution {S I O : Type}
    (F : S → I → S × O) (epoch version : ℕ) (s : S) (input : I) :
    (mutFreshStep F (epoch, s) (version, input)).2 = none ↔ version ≠ epoch := by
  by_cases h : version = epoch <;> simp [mutFreshStep, h]
