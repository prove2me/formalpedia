-- Prove2me | solution 3 for GlobalTheory.RadicalAlg.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:28.279711+00:00
-- url     : https://prove2.me/submissions/188d6947-b6b3-4ad4-bdc9-1d3db855d1fd

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
theorem solution {U : Submodule ℂ (Fin n → ℂ)} {y : Fin n → ℂ} :
    y ∈ perp ε U ↔ ∀ x ∈ U, star x ⬝ᵥ (Jm ε *ᵥ y) = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
