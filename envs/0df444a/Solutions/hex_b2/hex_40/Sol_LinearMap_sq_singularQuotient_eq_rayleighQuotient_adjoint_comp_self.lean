-- Prove2me | solution 1 for LinearMap.sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:12:45.14329+00:00
-- url     : https://prove2.me/submissions/fc2317fb-5696-4fff-a3f4-49efc34aa92f

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (x : E) :
    singularQuotient T x ^ 2 =
      rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x := by
  unfold singularQuotient rayleighQuotient
  rw [div_pow, LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
end LinearMap
