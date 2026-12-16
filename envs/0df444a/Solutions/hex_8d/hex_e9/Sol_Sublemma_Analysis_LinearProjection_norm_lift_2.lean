-- Prove2me | solution 2 for Sublemma.Analysis.LinearProjection.norm_lift
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:49:19.071751+00:00
-- url     : https://prove2.me/submissions/6ed64f46-0469-4acb-82d9-5920901e2d49

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs

open Sublemma.Analysis.LinearProjection

theorem solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) : ‖lift v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [lift]
