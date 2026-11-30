-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.of_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:11:42.203462+00:00
-- url     : https://prove2.me/submissions/573fe8ad-df81-4646-9d93-72b163408676

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.Scheme GroundTheory.Arith.SchemeCoh.Scheme.Modules GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
namespace GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
theorem _root_.solution {F G : X.Modules} (m : F ⟶ G) [Mono m] {T : Set X}
    (h : Scheme.Modules.SupportedIn G T) : Scheme.Modules.SupportedIn F T := by
  intro U hU s
  have h1 : Mono ((Scheme.Modules.toPresheaf X).map m) := Functor.map_mono _ m
  have h2 : Mono (((Scheme.Modules.toPresheaf X).map m).app (op U)) := inferInstance
  have hinj : Function.Injective (m.app U) := (AddCommGrpCat.mono_iff_injective _).1 h2
  apply hinj
  rw [map_zero]
  exact h U hU _
end GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
