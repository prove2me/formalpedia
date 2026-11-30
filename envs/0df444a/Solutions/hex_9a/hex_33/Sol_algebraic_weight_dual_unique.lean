-- Prove2me | solution 1 for algebraic_weight_dual_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:38:37.736521+00:00
-- url     : https://prove2.me/submissions/4b23779f-b3d2-474e-8f67-3fbf754773b1

import Mathlib
import Definitions.hex_d2.hex_a5.Def_Formalism_LocalToGlobal_AdelicCompactOpens_UniROfUniRT
import Definitions.hex_f6.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualUniqueness_Imports
import Definitions.hex_da.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtDualUniq
import Theorems.hex_e4.hex_1b.Thm_PI_UnitaryGroupMassFormula_AlgWtDualUniq_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (L : Type) [Field L] [NumberField L] [NumberField.IsCMField L] (n : ℕ) : Formalism.L2.Props.DualUnique L n :=
  PI.UnitaryGroupMassFormula.AlgWtDualUniq.main L n
