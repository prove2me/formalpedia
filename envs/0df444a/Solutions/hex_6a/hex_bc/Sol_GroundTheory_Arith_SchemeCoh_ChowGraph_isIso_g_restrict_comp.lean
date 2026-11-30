-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ChowGraph.isIso_g_restrict_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:15:51.46029+00:00
-- url     : https://prove2.me/submissions/b1e2abec-90a7-4ca0-9a72-b408f82f6034

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph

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
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
omit [IsProper (ProjSpace.mpStr A k n)]
namespace GroundTheory.Arith.SchemeCoh.ChowGraph
theorem _root_.solution : IsIso ((g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ W U)) ≫
      (pullback.fst s (ProjSpace.mpStr A k n) ∣_ W U)) := by
  rw [← morphismRestrict_comp]
  exact isIso_morphismRestrict_of_eq_ι _ _ (g_fst s n U c hc)
end GroundTheory.Arith.SchemeCoh.ChowGraph
