-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.lowering_mapsInto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:27:35.305058+00:00
-- url     : https://prove2.me/submissions/e07a70c9-bd04-4d2d-bb24-71b415676114

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi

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
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
variable {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
variable {ε W} {j : Fin a → ℕ}
namespace GlobalTheory.RadicalAlg
theorem _root_.solution (h : IsIsoFlag ε j W) {X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (hX : ∀ i : Fin a, X ∈ mapsInto (W i.succ) (W i.castSucc)) (k : Fin (a + 1)) :
    X ∈ mapsInto (W k) (W k) := by
  intro y hy
  induction k using Fin.cases with
  | zero =>
    rw [h.1, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  | succ i => exact h.2.1 i.castSucc_lt_succ.le (hX i y hy)
end GlobalTheory.RadicalAlg
