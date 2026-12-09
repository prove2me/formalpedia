-- Prove2me | solution 1 for RecoverabilityGeometryV2.cert_wit4_traced_env_inversion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:51:34.322841+00:00
-- url     : https://prove2.me/submissions/6eda4e39-28a5-47aa-96ab-cfd15b62dba5

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution :
    wit4NonSepExactMarkov = true ∧ wit4SepViolatesMarkov = true := by
  decide
