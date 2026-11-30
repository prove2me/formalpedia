-- Prove2me | solution 1 for Submodule.orthogonalProjectionOnto_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:35.164621+00:00
-- url     : https://prove2.me/submissions/495f6382-7a2a-42af-b3d8-4ba5bb1835cb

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
theorem _root_.solution
    (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.orthogonalProjectionOnto x =
      ∑ i : ι, inner 𝕜 (b i : E) x • b i :=
  b.orthogonalProjectionOnto_apply_eq_sum x
end Submodule
