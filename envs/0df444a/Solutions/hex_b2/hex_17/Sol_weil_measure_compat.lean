-- Prove2me | solution 1 for weil_measure_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:50:17.39117+00:00
-- url     : https://prove2.me/submissions/b1936030-fea7-4c72-8376-fdac65348e3a

import Mathlib
import Definitions.hex_5a.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_HermitianMeasureSplitting
import Definitions.hex_ef.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MeasWCore
import Theorems.hex_db.hex_48.Thm_PI_UnitaryGroupMassFormula_MeasWCore_measWCore_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.L2.SG.Pf.MeasCore.MWCore :=
  PI.UnitaryGroupMassFormula.MeasWCore.measWCore_main
