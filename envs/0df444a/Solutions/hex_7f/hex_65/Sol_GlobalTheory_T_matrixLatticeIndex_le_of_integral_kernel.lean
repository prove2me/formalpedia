-- Prove2me | solution 1 for GlobalTheory.T.matrixLatticeIndex_le_of_integral_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:56.846286+00:00
-- url     : https://prove2.me/submissions/2c8a260a-121d-43cd-819d-8a6c981c656c

import Mathlib
import Definitions.hex_2f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexLeOfIntegralKernel
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_c1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexLeOfIntegralKernelStatement
import Theorems.hex_c2.hex_fe.Thm_GlobalTheory_Hk3_HoweDuality_latIdx_le_of_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q a b : ℕ) (x y : Matrix (Fin a) (Fin b) L),
    Formalism.UG.IsUnramInv ϖ σ q →
    (∀ u : Fin b → L, (∀ i, u i ∈ Formalism.UG.intL L) → (∀ i, (Matrix.mulVec x u) i ∈ Formalism.UG.intL L) → ∀ i, (Matrix.mulVec y u) i ∈ Formalism.UG.intL L) →
    GlobalTheory.Hk3.HoweDuality.latIdx y ≤ GlobalTheory.Hk3.HoweDuality.latIdx x := by
  first | exact @GlobalTheory.Hk3.HoweDuality.latIdx_le_of_ker | exact GlobalTheory.Hk3.HoweDuality.latIdx_le_of_ker | (intros; apply GlobalTheory.Hk3.HoweDuality.latIdx_le_of_ker <;> assumption)
