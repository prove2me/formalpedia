-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm08_exact_oh48_pseudoscalar_a1m_and_schur_zero_mixing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:41:02.466871+00:00
-- url     : https://prove2.me/submissions/530b2960-19ab-435b-8207-d57890a1ae3b

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution : checkThm08 = true := by
  decide
