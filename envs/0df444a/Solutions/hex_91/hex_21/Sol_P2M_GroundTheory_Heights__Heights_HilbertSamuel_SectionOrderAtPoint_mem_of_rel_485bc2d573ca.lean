-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mem_of_rel_485bc2d573ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:24:15.999592+00:00
-- url     : https://prove2.me/submissions/dd606649-6ac5-44f4-bb08-5d634211fb43

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
universe v
variable {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
theorem _root_.solution {V : Ideal R} (hV : V.IsPrime) {a b u : R} (hb : b ∈ V) (hu : u ∉ V) {n : ℕ}
    (c : ℕ → R) (hrel : u * a ^ n + ∑ j ∈ Finset.range n, c j * a ^ j * b ^ (n - j) ∈ V) : a ∈ V := by
  have hsum : ∑ j ∈ Finset.range n, c j * a ^ j * b ^ (n - j) ∈ V := by
    refine V.sum_mem fun j hj => ?_
    have : n - j = (n - j - 1) + 1 := by have := Finset.mem_range.mp hj; omega
    rw [this, pow_succ, ← mul_assoc]
    exact V.mul_mem_left _ hb
  have h := (Submodule.add_mem_iff_left _ hsum).mp hrel
  exact hV.mem_of_pow_mem n ((hV.mem_or_mem h).resolve_left hu)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
