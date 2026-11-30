-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_ChowGraph__U__U_over_6b9e07985b51
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:41:50.054532+00:00
-- url     : https://prove2.me/submissions/b678e1fb-85ee-4aff-b95a-3b45cbf68851

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
import Theorems.hex_7e.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_toSpecBase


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
variable [QuasiCompact (g s n U c hc)]
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)]
include hc
namespace GroundTheory.Arith.SchemeCoh.ChowGraph
theorem _root_.solution (i : Fin (k + 1)) :
    αU s n U i ≫ ProjSpace.toSpecBase A (n i) = βU s n U c i ≫ ProjSpace.toSpecBase A (n i) := by
  rw [αU, βU, Category.assoc, Category.assoc, ProjSpace.pr_toSpecBase, Category.assoc,
    Category.assoc, hc i, morphismRestrict_ι_assoc, ← pullback.condition]
end GroundTheory.Arith.SchemeCoh.ChowGraph
