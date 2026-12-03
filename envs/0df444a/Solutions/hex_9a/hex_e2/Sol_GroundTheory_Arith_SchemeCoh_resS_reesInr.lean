-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.resS_reesInr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:39:21.945675+00:00
-- url     : https://prove2.me/submissions/29c2744a-ecdd-4116-bd47-f66899364b86

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural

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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (r : reesAlgebra I) : resS I hle (reesInr I V r) = reesInr I V' r := by
  have := Scheme.Hom.appLE_map (reesSnd I X) (U := ⊤) (le_top : reesPr I X ⁻¹ᵁ V ≤ _)
    (homOfLE (Scheme.Hom.preimage_mono _ hle)).op
  exact congrArg (fun f : Γ(Spec (.of (reesAlgebra I)), ⊤) ⟶ Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V') =>
    f.hom ((Scheme.ΓSpecIso (.of (reesAlgebra I))).inv r)) this
end GroundTheory.Arith.SchemeCoh
