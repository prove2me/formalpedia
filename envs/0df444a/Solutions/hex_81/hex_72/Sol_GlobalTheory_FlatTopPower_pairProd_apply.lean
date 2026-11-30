-- Prove2me | solution 1 for GlobalTheory.FlatTopPower.pairProd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:54.699156+00:00
-- url     : https://prove2.me/submissions/eaffe73f-9a4a-49ba-8464-ebeb4d4ba2fa

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes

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
open GlobalTheory GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
namespace GlobalTheory.FlatTopPower
theorem _root_.solution (α : T [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (v : Fin k × Fin 2 → T) :
    pairProd α k v = ∏ i, α ![v (i, 0), v (i, 1)] := by
  show ∏ i, α (fun c => v (i, c)) = _
  refine Finset.prod_congr rfl fun i _ => congrArg α ?_
  ext c; fin_cases c <;> rfl
end GlobalTheory.FlatTopPower
