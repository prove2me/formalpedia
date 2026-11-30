-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_first_bd5f943de0bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:26:30.033203+00:00
-- url     : https://prove2.me/submissions/429d243b-c2ff-4d9f-925d-241256b95056

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_f8.hex_76.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_first_8070d2f10e9b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCycle
theorem _root_.solution (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (l t : T) :
    (C (a l) * graphFirst l) * graphSecond t ∈ stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst t} :=
  StackedGraphHorizontal.mul_mem_sup_first _ a l t
end GroundTheory.Heights₂.Heights.StackedExceptionalCycle
