-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_isUnit_of_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:56.553302+00:00
-- url     : https://prove2.me/submissions/a9b3caa4-74fd-409b-8e5b-d5d042a346b1

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC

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
theorem _root_.solution (a : O) (ha : v (ι a) = 0) : IsUnit a := by
  have hne : ι a ≠ 0 := by
    intro h0
    rw [h0, v.map_zero] at ha
    first
      | simp at ha
      | exact WithTop.top_ne_zero ha
      | exact absurd ha (by decide)
  have hinv : v (ι a)⁻¹ = 0 := by
    have h1 : v (ι a * (ι a)⁻¹) = 0 := by rw [mul_inv_cancel₀ hne, v.map_one]
    rwa [v.map_mul, ha, zero_add] at h1
  obtain ⟨b, hb⟩ := (hR _).1 (le_of_eq hinv.symm)
  have hab : a * b = 1 := hι (by rw [_root_.map_mul, _root_.map_one, hb, mul_inv_cancel₀ hne])
  first
    | exact isUnit_iff_exists_inv.2 ⟨b, hab⟩
    | exact IsUnit.of_mul_eq_one b hab
    | exact isUnit_of_mul_eq_one_right hab
end Formalism.MainNotions.N.Ln34
