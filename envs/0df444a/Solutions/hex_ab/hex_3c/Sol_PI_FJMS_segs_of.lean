-- Prove2me | solution 1 for PI.FJMS.segs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T11:44:25.364303+00:00
-- url     : https://prove2.me/submissions/db50112a-cbc5-4a24-aefb-00c5628bbff1

import Definitions.hex_9a.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_PosIffLtNP
import Definitions.hex_8f.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_IsBlockHighestWeight
import Theorems.hex_1b.hex_da.Thm_PI_FJMP_segJ_of
import Theorems.hex_ba.hex_af.Thm_PI_FJM_leftDiagonalActionFormula
import Theorems.hex_a4.hex_c4.Thm_PI_FJM_leftOffDiagonalActionFormula
import Theorems.hex_c0.hex_1e.Thm_PI_FJM_rightDiagonalActionFormula
import Theorems.hex_f7.hex_97.Thm_PI_FJM_rightOffDiagonalActionFormula
import Theorems.hex_b9.hex_ac.Thm_PI_WFJM_leftDiagonalActionFormula
import Theorems.hex_13.hex_19.Thm_PI_WFJM_leftOffDiagonalActionFormula
import Theorems.hex_23.hex_42.Thm_PI_WFJM_rightDiagonalActionFormula
import Theorems.hex_2d.hex_84.Thm_PI_WFJM_rightOffDiagonalActionFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FJMS
open PI.FJM PI.FJMP
namespace PI.FJMS
theorem _root_.solution {p q r s : ℕ} {μ : Ix p q → ℚ} {μ' : Ix r s → ℚ} {P : Pol p q r s}
    (hM : MinHyp p q r s μ μ' P) : SegFacts p q r s μ μ' :=
  segJ_of leftDiagonalActionFormula rightDiagonalActionFormula leftOffDiagonalActionFormula rightOffDiagonalActionFormula p q r s μ μ' P hM
end PI.FJMS
