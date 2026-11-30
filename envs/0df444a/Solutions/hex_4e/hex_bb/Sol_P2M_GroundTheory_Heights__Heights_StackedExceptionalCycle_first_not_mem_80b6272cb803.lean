-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_first_not_mem_80b6272cb803
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:50.780071+00:00
-- url     : https://prove2.me/submissions/7c349490-e143-41bd-a753-8a4dc96031ef

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_10.hex_66.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_dualIdeal_isPrime_83a4816ca26a
import Theorems.hex_fa.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_C_mul_X_not_mem_dualIdeal_279e89a83a91
import Theorems.hex_f6.hex_81.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_first_not_mem_a0ba743c82da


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
theorem _root_.solution (b' : Module.Basis T ℤ (dualLattice F')) {a : T → ℤ} {t : T} (ha : a t ≠ 0) :
    C (a t) * graphFirst t ∉ stackedGraph b' a :=
  TopDualSimpleStacked.first_not_mem (dualIdeal_isPrime b') a (C_mul_X_not_mem_dualIdeal b' ha t)
end GroundTheory.Heights₂.Heights.StackedExceptionalCycle
