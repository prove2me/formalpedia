-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.pr_toSpecBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:42.042578+00:00
-- url     : https://prove2.me/submissions/8eee6fe1-1b4b-4fa5-8e24-b5a8339fa4c0

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct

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
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A]
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution : (k : ℕ) → (n : Fin (k + 1) → ℕ) → (i : Fin (k + 1)) →
    pr A k n i ≫ toSpecBase A (n i) = mpStr A k n
  | 0, n, i => by
    induction i using Fin.cases with
    | zero => exact Category.id_comp _
    | succ j => exact j.elim0
  | k + 1, n, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      change (pullback.snd _ _ ≫ pr A k (Fin.tail n) j) ≫ toSpecBase A (Fin.tail n j) = _
      rw [Category.assoc, solution k (Fin.tail n) j, ← pullback.condition]
      rfl
end GroundTheory.Arith.SchemeCoh.ProjSpace
