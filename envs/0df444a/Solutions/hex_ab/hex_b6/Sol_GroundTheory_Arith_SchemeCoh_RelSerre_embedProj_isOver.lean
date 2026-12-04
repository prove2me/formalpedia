-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.RelSerre.embedProj_isOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:54:32.591579+00:00
-- url     : https://prove2.me/submissions/c9d22e4d-c198-48dc-8878-d30fcabd0970

import Mathlib
import Definitions.hex_b2.hex_1f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreLocal
import Definitions.hex_2d.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreAffine
import Theorems.hex_f6.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_toBaseChange_toSpecBase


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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.RelSerre
variable {A : Type u} [CommRing A] {X X' : Scheme.{u}} [X.Over (Spec (.of A))] {N : ℕ}
  (i : X' ⟶ projectiveSpace A N) (ψ : X' ⟶ X)
  (h : i ≫ ProjSpace.toSpecBase A N = ψ ≫ (X ↘ Spec (.of A)))
namespace GroundTheory.Arith.SchemeCoh.RelSerre
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) :
    letI := overBase i ψ h hV
    (embedProj i ψ h hV).IsOver (Spec (.of Γ(X, V))) := by
  letI := baseAlgebra A hV
  letI := overBase i ψ h hV
  exact ⟨ProjSpace.toBaseChange_toSpecBase _⟩
end GroundTheory.Arith.SchemeCoh.RelSerre
