-- Prove2me | solution 1 for GlobalTheory.LeftMulRep.toEuclideanCLM_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:25.131165+00:00
-- url     : https://prove2.me/submissions/c3eafbcb-077c-4d69-b9af-1757d4011362

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LeftMulRep
open Matrix
namespace GlobalTheory.LeftMulRep
theorem _root_.solution (n : ℕ) :
    Continuous (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) := by
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun M => toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M
      map_add' := fun M N => map_add _ M N
      map_smul' := fun c M => by simp }
  exact f.continuous_of_finiteDimensional
end GlobalTheory.LeftMulRep
