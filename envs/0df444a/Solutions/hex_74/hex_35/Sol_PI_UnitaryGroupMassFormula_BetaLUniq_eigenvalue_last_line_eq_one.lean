-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.eigenvalue_last_line_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:27.574998+00:00
-- url     : https://prove2.me/submissions/8c3b55e0-81f8-4c13-b430-ef5ca136c3ef

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Definitions.hex_b4.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_CMNorm
import Definitions.hex_1a.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EigenvalueLastLineOne
import Theorems.hex_fb.hex_85.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_eigenvalue_one_of_anisotropic
import Theorems.hex_bf.hex_b7.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_weight_space_anisotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA PI.UnitaryGroupMassFormula.BetaLUniq.EigB
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution : EigenvalueLastLineOne := eigenvalue_one_of_anisotropic weight_space_anisotropic
end PI.UnitaryGroupMassFormula.BetaLUniq
