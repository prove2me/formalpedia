-- Prove2me | solution 1 for BookProof.DirectSumEdge.dsOp_edge_pos
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T05:49:33.983986+00:00
-- url     : https://prove2.me/submissions/0c728b6f-456e-4414-8d3e-c7fc7646afa3

-- Generated from ChapterDirectSumEdge.lean — solution of BookProof.DirectSumEdge.dsOp_edge_pos
import Mathlib
import Definitions.hex_49.hex_89.Def_ChapterDirectSumEdge
import Theorems.hex_2f.hex_9d.Thm_BookProof_DirectSumEdge_dsOp_edge_of_fibre_edges_le
open BookProof.DirectSumEdge




open BookProof.FarisLavine BookProof.DirectSumEsa

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] {D : ∀ i, Submodule ℂ (G i)}

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] {D : ∀ i, Submodule ℂ (G i)}

set_option maxHeartbeats 1000000 in
theorem solution (H : ∀ i, D i →ₗ[ℂ] G i) {nu : ℝ} (hnu : 0 < nu) (nus : ι → ℝ)
    (hle : ∀ i, nu ≤ nus i)
    (hedge : ∀ i (u : D i), nus i * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D)
    (hx : (x : lp G 2) ≠ 0) :
    0 < quadForm (dsOp H) x :=
  lt_of_lt_of_le
      (mul_pos hnu (pow_pos (norm_pos_iff.mpr hx) 2))
      (dsOp_edge_of_fibre_edges_le H nu nus hle hedge x)
