-- Prove2me | solution 1 for GlobalTheory.IwConst.nrm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:12:27.796396+00:00
-- url     : https://prove2.me/submissions/ba6b0c67-344c-4f23-a105-e7e68a4b3bdf

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_IwConst_nrm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.IwConst
theorem _root_.solution (c : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : nrm (c • X) = |c| * nrm X := by rw [nrm_eq, nrm_eq, norm_smul, Real.norm_eq_abs]
end GlobalTheory.IwConst
