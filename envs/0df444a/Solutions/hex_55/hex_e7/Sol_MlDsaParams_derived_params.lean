-- Prove2me | solution 1 for MlDsaParams.derived_params
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:21:50.167533+00:00
-- url     : https://prove2.me/submissions/2b984efd-2efc-46fa-8581-492d2257f4b8

import Mathlib
import Definitions.hex_84.hex_d9.Def_MlDsaParams

theorem solution :
    (MlDsaParams.mlDsa44.beta = 78 ∧
      2 * MlDsaParams.mlDsa44.gamma2 * 44 + 1 = MlDsaParams.mlDsa44.q) ∧
    (MlDsaParams.mlDsa65.beta = 196 ∧
      2 * MlDsaParams.mlDsa65.gamma2 * 16 + 1 = MlDsaParams.mlDsa65.q) ∧
    (MlDsaParams.mlDsa87.beta = 120 ∧
      2 * MlDsaParams.mlDsa87.gamma2 * 16 + 1 = MlDsaParams.mlDsa87.q) := by
  simp [MlDsaParams.ParamSet.beta, MlDsaParams.mlDsa44, MlDsaParams.mlDsa65,
    MlDsaParams.mlDsa87]
