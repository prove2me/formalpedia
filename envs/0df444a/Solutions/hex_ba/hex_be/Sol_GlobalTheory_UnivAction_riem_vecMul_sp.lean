-- Prove2me | solution 1 for GlobalTheory.UnivAction.riem_vecMul_sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:38:03.609254+00:00
-- url     : https://prove2.me/submissions/c0ab0385-2632-4af1-ab62-af148446b0fc

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackFormStatement
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalyticStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Theorems.hex_e9.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_riem_eq_J


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UnivAction
namespace GlobalTheory.UnivAction
theorem _root_.solution {g : ℕ} (A : Sp g) (x y : Fl g) :
    riem (x ᵥ* A.mat) (y ᵥ* A.mat) = riem x y := by
  have hA : A.mat * J (Fin g) ℝ * A.matᵀ = J (Fin g) ℝ := SymplecticGroup.mem_iff.1 A.2
  rw [riem_eq_J, riem_eq_J, ← Matrix.mulVec_transpose A.mat y, Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA]
end GlobalTheory.UnivAction
