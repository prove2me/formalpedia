-- Prove2me | solution 1 for Submodule.starProjection_eq_self_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:08:13.552784+00:00
-- url     : https://prove2.me/submissions/1988dccd-1430-4b6c-8bfa-1691b0b62432

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
theorem _root_.solution {x : E} : U.starProjection x = x ↔ x ∈ U := by
  exact U.starProjection_eq_self_iff

