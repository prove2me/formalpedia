-- Prove2me | solution 1 for GlobalTheory.FlatTopPower.wedgePow_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:56.383505+00:00
-- url     : https://prove2.me/submissions/489f53dc-b690-4395-85bf-c1d2b968ae59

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
theorem _root_.solution {T' : Type*} [NormedAddCommGroup T'] [NormedSpace ℝ T']
    (α : T' [⋀^Fin 2]→L[ℝ] ℝ) (L : T →L[ℝ] T') (k : ℕ) (v : Fin k × Fin 2 → T) :
    wedgePow (α.compContinuousLinearMap L) k v = wedgePow α k (L ∘ v) := by
  unfold wedgePow
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext c; fin_cases c <;> rfl
end GlobalTheory.FlatTopPower
