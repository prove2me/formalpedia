-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.finite_H_of_isProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:19:23.466925+00:00
-- url     : https://prove2.me/submissions/a9d9190c-bdcb-4183-964e-634bc3c8bf07

import Mathlib
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Theorems.hex_b2.hex_25.Thm_GroundTheory_Arith_SchemeCoh_finiteH_of_isProper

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
    [IsProper (X ↘ Spec (.of A))] (F : X.Modules) (hF : IsCoherent F) (p : ℕ) :
    Module.Finite A (Sheaf.H.{u} (modulesAb F) p) :=
  finiteH_of_isProper F hF p
end GroundTheory.Arith.SchemeCoh
