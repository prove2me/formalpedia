-- Prove2me | solution 1 for LinearMap.mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:14:25.444869+00:00
-- url     : https://prove2.me/submissions/f9c0023f-710d-4a60-ad7c-6f1fc776a1a7

import Definitions.hex_d2.hex_11.Def_BrownianMotion_Auxiliary_LinearAlgebra_F000_BM8fd8dc52
import Mathlib.Tactic


open LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

@[simp]
theorem _root_.solution (x : E) (y : F) :
    f.mkContinuous₂OfFiniteDimensional x y = f x y  := by
  rfl


