-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.finiteH_of_isProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:18:04.534023+00:00
-- url     : https://prove2.me/submissions/e6081bff-ca25-48d5-b375-c787af1bce54

import Mathlib
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_c4.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_finiteH_of_supportedIn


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
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {X : Scheme.{u}} [X.Over (Spec (.of A))]
    [IsProper (X ↘ Spec (.of A))] (F : X.Modules) (hF : IsCoherent F) : FiniteH.{u} A F :=
  finiteH_of_supportedIn X ⊤ F hF (by
    rw [Closeds.coe_top]
    exact Scheme.Modules.SupportedIn.univ F)
end GroundTheory.Arith.SchemeCoh
