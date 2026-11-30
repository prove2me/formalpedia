-- Prove2me | solution 1 for GlobalTheory.HermNbr.unit_mul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:07.33855+00:00
-- url     : https://prove2.me/submissions/977a3b3d-82b1-43bb-8ecc-cb8d91d1a05b

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution (u : Oˣ) (y : K) :
    algebraMap O K u * y ∈ (algebraMap O K).range ↔ y ∈ (algebraMap O K).range := by
  constructor
  · intro h
    have e1 : algebraMap O K ((u⁻¹ : Oˣ) : O) * algebraMap O K (u : O) = 1 := by
      rw [← map_mul]; simp
    have : y = algebraMap O K ((u⁻¹ : Oˣ) : O) * (algebraMap O K u * y) := by
      rw [← mul_assoc, e1, one_mul]
    rw [this]; exact mul_mem ⟨_, rfl⟩ h
  · intro h; exact mul_mem ⟨_, rfl⟩ h
end GlobalTheory.HermNbr
