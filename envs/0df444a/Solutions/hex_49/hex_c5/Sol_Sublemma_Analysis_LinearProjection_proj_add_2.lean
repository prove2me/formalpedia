-- Prove2me | solution 2 for Sublemma.Analysis.LinearProjection.proj_add
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:49:26.571764+00:00
-- url     : https://prove2.me/submissions/2bdee5d2-afbf-4389-bed9-ee14a4b53061

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs

open Sublemma.Analysis.LinearProjection

theorem solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (x y : EuclideanSpace 𝕜 (Fin (n + 1))) : proj (x + y) = proj x + proj y :=
  rfl
