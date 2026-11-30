-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.det_gram_flagDifference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:46:04.935206+00:00
-- url     : https://prove2.me/submissions/0cd1f1ba-f86f-48f9-b3a0-1ceb8fe42f81

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
import Theorems.hex_a5.hex_4a.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_gram_comb
import Theorems.hex_08.hex_c6.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_gram_pair
import Theorems.hex_71.hex_af.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_flagDifference_comb
import Theorems.hex_4e.hex_9e.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_det_flagDifference_matrix
import Theorems.hex_81.hex_1d.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_star_gS
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_29.hex_67.Thm_Formalism_L2_SG_CntLocal_gram_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (Z : MatZ D) (hZ : ZhatL (lf D F0) F' = Z) :
    (gram (VS D).hT (flagDifferenceVectors D F0 F')).det = ((gS D : D.host.E))⁻¹ ^ (2 * (D.R.rS + 1)) * (Ga T T' Z).det := by
  rw [gram_comb (VS D).hT _ (flagDifferenceMatrix D) _ (flagDifference_comb F0 F'), gram_pair F0 F' Z hZ, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_conjTranspose, det_flagDifference_matrix, star_pow, star_gS]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.R6
