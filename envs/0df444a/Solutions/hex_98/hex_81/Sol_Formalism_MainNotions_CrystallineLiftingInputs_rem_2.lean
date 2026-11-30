-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.rem_2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:16.110938+00:00
-- url     : https://prove2.me/submissions/0ea2e4f5-f23e-4752-9284-161819f76427

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_20.hex_1d.Thm_Formalism_KernelCokernelLengths_length_theorems_all_hold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (l : ℕ) (hl : 1 ≤ l) (π₀ q u ε : R) (y X c : ℕ) (hy : 1 ≤ y)
    (hc : c + (X - 1) / l ≤ (l - 1) * y) :
    (π₀ * q ^ (l - 1) * (u * q ^ l + (l : R) * ε) ^ (l - 1)) ^ y ∈
      Ideal.span {(l : R) ^ c, π₀ * q ^ X} := by
  have hP := Formalism.KernelCokernelLengths.length_theorems_all_hold.2.2.2.2.2.2.2.2.1
  have e1 : π₀ ^ y = π₀ * π₀ ^ (y - 1) := by rw [← pow_succ']; congr 1; omega
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, e1]
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · exact Ideal.mem_span_pair.2 ⟨0, π₀ ^ (y - 1) * q ^ ((l - 1) * y) *
      (u * q ^ l + (l : R) * ε) ^ ((l - 1) * y), by ring⟩
  · obtain ⟨α, β, hab, -⟩ := hP R l u ε q ((l - 1) * y) X hl hX
    obtain ⟨j, hj⟩ : ∃ j, (l - 1) * y - (X - 1) / l = c + j :=
      ⟨(l - 1) * y - (X - 1) / l - c, by omega⟩
    rw [hab, hj, pow_add]
    exact Ideal.mem_span_pair.2 ⟨π₀ * π₀ ^ (y - 1) * q ^ ((l - 1) * y) * (l : R) ^ j * α,
      π₀ ^ (y - 1) * q ^ ((l - 1) * y) * β, by ring⟩
end Formalism.MainNotions.CrystallineLiftingInputs
