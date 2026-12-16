-- Prove2me | solution 2 for Sublemma.Analysis.LinearProjection.proj_lift
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:49:22.775628+00:00
-- url     : https://prove2.me/submissions/82266118-245e-46c2-b6c7-12c6b6e661d6

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs

open Sublemma.Analysis.LinearProjection

theorem solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) : proj (lift v) = v := by
  ext i
  simp [proj, lift]
