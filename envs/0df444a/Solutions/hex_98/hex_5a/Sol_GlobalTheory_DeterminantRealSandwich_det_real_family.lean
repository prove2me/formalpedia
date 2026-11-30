-- Prove2me | solution 1 for GlobalTheory.DeterminantRealSandwich.det_real_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:17:13.643053+00:00
-- url     : https://prove2.me/submissions/0cb45b7f-38cb-4d68-9056-7280c2ecbca6

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_c9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetRealSandwich
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_DeterminantRealSandwich_sandwich_apply
import Theorems.hex_c0.hex_cc.Thm_GlobalTheory_DeterminantRealSandwich_det_real_sandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DeterminantRealSandwich
open Matrix
namespace GlobalTheory.DeterminantRealSandwich
theorem _root_.solution (ι : Type) [Fintype ι] (j : ℕ) (A B : ι → Matrix (Fin j) (Fin j) ℂ)
    (L : (ι → Fin j → Fin j → ℂ) →ₗ[ℝ] ι → Fin j → Fin j → ℂ)
    (hL : ∀ (h : ι → Fin j → Fin j → ℂ) (w : ι),
      Matrix.of (L h w) = A w * Matrix.of (h w) * B w) :
    LinearMap.det L = ∏ w : ι, (‖(A w).det‖ ^ 2 * ‖(B w).det‖ ^ 2) ^ j := by
  have e : L = LinearMap.pi fun w =>
      ((sandwich (A w) (B w)).restrictScalars ℝ) ∘ₗ LinearMap.proj w := by
    refine LinearMap.ext fun h => funext fun w => funext fun a => funext fun b => ?_
    have h1 : L h w a b = (A w * Matrix.of (h w) * B w) a b := by
      rw [← hL h w]; rfl
    rw [h1, ← sandwich_apply]
    rfl
  rw [e, LinearMap.det_pi (fun w => (sandwich (A w) (B w)).restrictScalars ℝ)]
  exact Finset.prod_congr rfl fun w _ => det_real_sandwich _ _
end GlobalTheory.DeterminantRealSandwich
