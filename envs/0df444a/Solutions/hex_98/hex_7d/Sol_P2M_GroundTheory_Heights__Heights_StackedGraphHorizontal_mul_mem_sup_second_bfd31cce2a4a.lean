-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_second_bfd31cce2a4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:38.282141+00:00
-- url     : https://prove2.me/submissions/096efe21-7c6c-4c7f-a0d5-81ce1a164fb6

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Theorems.hex_3a.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_minor_mem_2b64cbc16f0e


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedGraphHorizontal
theorem _root_.solution (P : Ideal (MRing (dualBlocks T))) (a : T → ℤ) (l t : T) :
    graphSecond l * (C (a t) * graphFirst t) ∈
      graphIdeal P (linForm (stackedDiag a)) ⊔ Ideal.span {graphSecond t} := by
  have h := TopDualSimpleStacked.minor_mem P a l t
  have e : graphSecond l * (C (a t) * graphFirst t) =
      (graphSecond l * (C (a t) * graphFirst t) - graphSecond t * (C (a l) * graphFirst l)) +
        (C (a l) * graphFirst l) * graphSecond t := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mem_sup_left h)
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
end GroundTheory.Heights₂.Heights.StackedGraphHorizontal
