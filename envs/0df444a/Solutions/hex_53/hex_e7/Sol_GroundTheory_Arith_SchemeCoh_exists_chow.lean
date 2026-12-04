-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_chow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:46.404264+00:00
-- url     : https://prove2.me/submissions/0224a91f-f985-41c7-b5a9-436448d42807

import Mathlib
import Definitions.hex_38.hex_68.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowMulti
import Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
import Definitions.hex_55.hex_4c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ExistsChow
import Theorems.hex_90.hex_41.Thm_P2M_GroundTheory_Arith_SchemeCoh_exists_chow__ebd8f0046c72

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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {A : Type u} [CommRing A] [IsNoetherianRing A] (X : Scheme.{u})
    [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] [IrreducibleSpace X] :
    ∃ (N : ℕ) (X' : Scheme.{u}) (i : X' ⟶ projectiveSpace A N) (π : X' ⟶ X) (U : X.Opens),
      IsClosedImmersion i ∧ i ≫ ProjSpace.toSpecBase A N = π ≫ (X ↘ Spec (.of A)) ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) := by
  obtain ⟨N, X', i, π, U, hi, hiπ, hU, hπ⟩ := exists_chow' (A := A) X
  exact ⟨N, X', i, π, U, hi, hiπ, ⟨_, hU⟩, hπ⟩
end GroundTheory.Arith.SchemeCoh
