-- Prove2me | solution 1 for count_not_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:56:37.425887+00:00
-- url     : https://prove2.me/submissions/0d5dfd7b-ea3d-4d54-839d-75d1b813c50b

import Mathlib
import Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NotIntAllOfLoc
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_c0.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NormGOfLocDiff
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Theorems.hex_05.hex_74.Thm_PI_CntNotIntW_dualApprox_of
import Theorems.hex_d8.hex_65.Thm_PI_CntNotIntW_dual_lattice_powers
import Theorems.hex_9d.hex_6d.Thm_PI_CntNotIntW_locDiff_of
import Theorems.hex_75.hex_4a.Thm_PI_CntNotIntW_locGen_of
import Theorems.hex_ef.hex_5a.Thm_PI_CntNotIntW_normG_of_locDiff
import Theorems.hex_10.hex_c9.Thm_PI_CntNotIntW_notIntAll_of_loc
import Theorems.hex_82.hex_2e.Thm_PI_CntNotIntW_small_powers_bound
import Theorems.hex_c0.hex_8d.Thm_PI_CntNotIntW_tensorLiftSurjective
import Theorems.hex_3a.hex_39.Thm_PI_CntNotIntW_trace_dual_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.CntLocalParts.NotIntAll :=
  have hD : PI.CntNotIntW.LocDiff :=
    PI.CntNotIntW.locDiff_of PI.CntNotIntW.trace_dual_lattice
      (PI.CntNotIntW.dualApprox_of PI.CntNotIntW.small_powers_bound PI.CntNotIntW.tensorLiftSurjective)
      PI.CntNotIntW.small_powers_bound
  PI.CntNotIntW.notIntAll_of_loc (PI.CntNotIntW.locGen_of hD PI.CntNotIntW.dual_lattice_powers)
    (PI.CntNotIntW.normG_of_locDiff hD)
