-- Prove2me | solution 1 for ForestMassGapCerts.crossover_d3_forest_beats_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:48:32.135008+00:00
-- url     : https://prove2.me/submissions/82a97b79-e82d-4589-b710-37249b72315f

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution : ¬ starContracts 3 1 7 := by
  unfold starContracts
  decide
