-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.density_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:14:50.592295+00:00
-- url     : https://prove2.me/submissions/33e0e784-5970-4848-8392-52f2dc5bfa54

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
import Theorems.hex_25.hex_c6.Thm_PI_UnitaryGroupMassFormula_HwConjInf_density_first_bound
import Theorems.hex_76.hex_21.Thm_PI_UnitaryGroupMassFormula_HwConjInf_densStep_of
import Theorems.hex_35.hex_42.Thm_PI_UnitaryGroupMassFormula_HwConjInf_density_second_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
variable [IsCMField L]
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution : DensStep := densStep_of density_first_bound density_second_bound
end PI.UnitaryGroupMassFormula.HwConjInf
