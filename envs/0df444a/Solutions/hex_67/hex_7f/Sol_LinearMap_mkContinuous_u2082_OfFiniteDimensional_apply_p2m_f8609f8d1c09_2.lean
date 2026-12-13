-- Prove2me | solution 2 for LinearMap.mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:10.319727+00:00
-- url     : https://prove2.me/submissions/a3b1cf00-5b1c-44ed-bd45-041b30085ed5

import Mathlib
import Definitions.hex_d2.hex_11.Def_BrownianMotion_Auxiliary_LinearAlgebra_F000_BM8fd8dc52





open LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)
theorem solution (x : E) (y : F) :
    f.mkContinuous₂OfFiniteDimensional x y = f x y := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
