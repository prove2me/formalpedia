-- Prove2me | solution 2 for Submodule.starProjection_eq_self_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:10.966895+00:00
-- url     : https://prove2.me/submissions/ab6132f2-3d4b-46ba-871b-a6d44c4d0e75

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
namespace Submodule
theorem _root_.solution {x : E} : U.starProjection x = x ↔ x ∈ U :=
  U.starProjection_eq_self_iff
end Submodule
