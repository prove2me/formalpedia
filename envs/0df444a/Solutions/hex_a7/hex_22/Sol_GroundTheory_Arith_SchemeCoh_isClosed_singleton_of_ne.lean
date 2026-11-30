-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isClosed_singleton_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:06.954449+00:00
-- url     : https://prove2.me/submissions/44e47795-d9e1-4deb-ac3d-ac8918b7c08d

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hX : topologicalKrullDim X ≤ 1) {x : X}
    (hx : x ≠ genericPoint X) : IsClosed ({x} : Set X) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  rw [← specializes_iff_mem_closure] at hy
  by_contra hne
  have hlt : y < x := lt_of_le_not_ge (hy : y ≤ x) fun hxy =>
    hne (Specializes.antisymm (hxy : y ⤳ x) hy).eq
  have h := coheight_add_one_le hlt
  rw [coheight_eq_one hX hx] at h
  have h2 := coheight_le_one hX y
  have : (1 : ℕ∞) + 1 ≤ 1 := h.trans h2
  norm_num at this
end GroundTheory.Arith.SchemeCoh
