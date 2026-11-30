-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.cT_proj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:12:00.77968+00:00
-- url     : https://prove2.me/submissions/c120470b-f030-4f2b-bc2f-e39406d3cb23

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
import Theorems.hex_c5.hex_8f.Thm_GlobalTheory_RegSS_UComm_cT_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {J : Matrix n n A} (hH : IsHerm σ J)
    (v : n → A) : cT σ (proj σ J v) * J = J * proj σ J v := by
  rw [cT_proj σ hσ hH, vecMulVec_mul, proj, mul_vecMulVec]; rfl
end GlobalTheory.RegSS.UComm
