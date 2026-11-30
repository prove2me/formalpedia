-- Prove2me | solution 1 for GlobalTheory.FlatTopPower.wedgePow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:06.636931+00:00
-- url     : https://prove2.me/submissions/57af479c-bbc0-4e1f-b24b-2ecca6186aa7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
import Theorems.hex_81.hex_72.Thm_GlobalTheory_FlatTopPower_pairProd_apply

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
    wedgePow α k v = (1 / 2 ^ k) * MultilinearMap.alternatization (pairProd α k) v := by
  rw [wedgePow, MultilinearMap.alternatization_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, pairProd_apply,
    Units.smul_def, zsmul_eq_mul]
end GlobalTheory.FlatTopPower
