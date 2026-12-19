-- Prove2me | solution 1 for UpperTheory.Cb.Mark.toV_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:36:28.109005+00:00
-- url     : https://prove2.me/submissions/6c0ccd63-f6a8-4407-9266-e83045954837

import Mathlib
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_89.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSummandEqTermOfAOne
import Definitions.hex_d8.hex_45.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexCountRegularMarkedPoints
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_85.hex_14.Thm_Formalism_MainNotions_LocalOrbitGerms_grp
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.RootSumWeights GlobalTheory.CxUnfold
open scoped TensorProduct Classical
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Mark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F} {β : G.Cˣ}
namespace UpperTheory.Cb.Mark
theorem _root_.solution (η : grp G β) {z : Fin G.n → ℂ} (hz : z ≠ 0) :
    (toV G v β η : Matrix (Fin G.n) (Fin G.n) ℂ) *ᵥ z ≠ 0 := by
  intro h0
  apply hz
  apply toV_injective G v β η
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h0, Matrix.mulVec_zero]
end UpperTheory.Cb.Mark
