-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:43.687108+00:00
-- url     : https://prove2.me/submissions/12a8b49a-a2c3-47b2-bc2e-d72ba2dfaaa9

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution {x : C} (h : IsIntegral (ball M) x) : ‖x‖ ≤ 1 := by
  let V := (NormedField.valuation (K := C)).integer
  let _ : Algebra (ball M) V := (Subring.inclusion (S := ball M) (T := V) fun y hy => by
    show ‖y‖₊ ≤ 1
    exact_mod_cast hy.2).toAlgebra
  have : IsScalarTower (ball M) V C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 := (Valuation.integer.integers (NormedField.valuation (K := C))).isIntegral_iff_v_le_one.mp
    (h.tower_top (A := V))
  exact_mod_cast (show ‖x‖₊ ≤ 1 from h2)
end Formalism.BasicNotions.Examples₂.Ur
