-- Prove2me | solution 1 for algebraic_weight_highest_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:29.668481+00:00
-- url     : https://prove2.me/submissions/417f5b4f-a482-4acd-803d-4b6ecdc8257d

import Definitions.hex_2b.hex_e4.Def_Formalism_PeriodIntegrals_AlgWtHwUnq
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction
import Definitions.hex_cc.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStepSubstitution
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
import Theorems.hex_61.hex_32.Thm_PI_UnitaryGroupMassFormula_HwConjInf_density_induction
import Theorems.hex_31.hex_8b.Thm_PI_UnitaryGroupMassFormula_HwConjInf_general_linear_reduction
import Theorems.hex_73.hex_7e.Thm_PI_UnitaryGroupMassFormula_HwConjInf_glue_holds_var


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (L : Type) [Field L] [NumberField L] [NumberField.IsCMField L] (n : ℕ) : PI.AlgWtHwUnq.Stmt L n :=
  fun a τ lam lam' h1 h2 =>
    PI.UnitaryGroupMassFormula.HwConjInf.glue_holds_var PI.UnitaryGroupMassFormula.HwConjInf.density_induction PI.UnitaryGroupMassFormula.HwConjInf.general_linear_reduction L n a τ lam lam' h1 h2
