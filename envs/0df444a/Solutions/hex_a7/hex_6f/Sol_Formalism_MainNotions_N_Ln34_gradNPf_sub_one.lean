-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:47:42.538944+00:00
-- url     : https://prove2.me/submissions/b7b087ed-d69c-4a28-8541-e207180d159f

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
import Theorems.hex_62.hex_e7.Thm_Formalism_MainNotions_N_Ln34_gradNPf_isUnit_of_v

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hι hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (lO x : O) (hl : v (ι lO) = 1) (hx : v (ι x - 1) = 1) :
    ∃ t : O, IsUnit t ∧ x - 1 = lO * t := by
  have hne : ι lO ≠ 0 := by
    intro h0
    rw [h0, v.map_zero] at hl
    first
      | simp at hl
      | exact WithTop.top_ne_one hl
      | exact absurd hl (by decide)
  have hinv : 1 + v (ι lO)⁻¹ = 0 := by
    have h1 : v (ι lO * (ι lO)⁻¹) = 0 := by rw [mul_inv_cancel₀ hne, v.map_one]
    rwa [v.map_mul, hl] at h1
  have hq : v ((ι x - 1) * (ι lO)⁻¹) = 0 := by
    rw [v.map_mul, hx, hinv]
  obtain ⟨t, ht⟩ := (hR _).1 (le_of_eq hq.symm)
  refine ⟨t, gradNPf_isUnit_of_v v ι hι hR t (by rw [ht, hq]), hι ?_⟩
  rw [_root_.map_sub, _root_.map_one, _root_.map_mul, ht, mul_comm (ι lO), mul_assoc,
    inv_mul_cancel₀ hne, mul_one]
end Formalism.MainNotions.N.Ln34
