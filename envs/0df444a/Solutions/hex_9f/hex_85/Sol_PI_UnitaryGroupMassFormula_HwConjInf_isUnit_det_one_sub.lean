-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.isUnit_det_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:45:58.758105+00:00
-- url     : https://prove2.me/submissions/4b0005dd-db66-4108-b99b-efbf1ec0e848

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Theorems.hex_8a.hex_95.Thm_PI_UnitaryGroupMassFormula_HwConjInf_isUnit_det_one_add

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
variable {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) : IsUnit (1 - X).det := by
  have h : (-X)ᴴ = -(-X) := by rw [Matrix.conjTranspose_neg, hX]
  rw [sub_eq_add_neg]
  exact isUnit_det_one_add h
end PI.UnitaryGroupMassFormula.HwConjInf
