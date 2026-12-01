-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:26:36.490331+00:00
-- url     : https://prove2.me/submissions/076d1a22-7e7c-4702-b7d8-1b42bd16ce95

module
public import Definitions.hex_07.hex_ee.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4PartnerCount
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
public import Theorems.hex_78.hex_98.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_transfer_le

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (hwΔ : 0 < wΔ) (hmd2 : 2 ≤ G.minDegree)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
      G.minDegree + 2 ≤ G.degree w → False)
    (t : Finset V) : 0 ≤ triWeight G wΔ F t := by
  rw [triWeight]
  split_ifs with ht
  · have hb := triWeight_transfer_le G wΔ hwΔ hmd2 F hNoHDT t ht
    linarith
  · exact le_refl 0
end LeanPool.DrossFractionalTriangleDecomposition
