-- Prove2me | solution 1 for SoberonConvexBody.Tensors.obstruction_ne_zero_in_zeroNeighborhood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:27.343128+00:00
-- url     : https://prove2.me/submissions/bec57068-23e9-4a82-916a-346ebe932038

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_fb.hex_29.Thm_SoberonConvexBody_Tensors_obstruction_ne_zero_near_standard
import Theorems.hex_f3.hex_1f.Thm_SoberonConvexBody_Tensors_obstruction_reframe_eq_zero


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (ht : 0 < tau) (ht' : tau < 1 / 4) (hq : q ∈ tensorZeroNeighborhood) :
    obstruction tau q ≠ 0 := by
  rcases Set.mem_iUnion.mp hq with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨s, hs⟩
  intro hz
  exact obstruction_ne_zero_near_standard tau (reframe p s q) ht ht' hs
    (obstruction_reframe_eq_zero tau q hz p s)
end SoberonConvexBody.Tensors
