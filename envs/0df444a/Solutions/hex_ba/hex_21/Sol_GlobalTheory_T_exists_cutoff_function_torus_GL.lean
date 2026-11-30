-- Prove2me | solution 1 for GlobalTheory.T.exists_cutoff_function_torus_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:10.272627+00:00
-- url     : https://prove2.me/submissions/3545580e-3547-4848-a9fc-5606f5bea464

import Mathlib
import Definitions.hex_3c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCutoffFunctionTorusGL
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCutoffFunctionTorusGLStatement
import Theorems.hex_25.hex_77.Thm_GlobalTheory_JR_LinDesc_exists_cutoff_torus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (r : ℕ) (τ : A.K) (p : Fin r → F) (hG : A.IsGen τ p) (lam : F), ∀ (μK : Measure A.K), μK.IsAddHaarMeasure → ∀ f' : Gl r F → ℂ, IsTest f' → ∃ α : GL (Fin r) F → ℝ, IsLocallyConstant α ∧ HasCompactSupport α ∧ (∀ g, 0 ≤ α g) ∧ ∀ g : GL (Fin r) F, (∃ v w : Fin r → F, f' ((g : Matrix (Fin r) (Fin r) F) * companion p * ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F), v, w, lam) ≠ 0) → ∀ s₀ : A.Kˣ, ∫ s, α (g * LinDesc.tm A hG s₀ * LinDesc.tm A hG s) ∂(LinDesc.unitsMeas A μK) = 1 := by
  first | exact @GlobalTheory.JR.LinDesc.exists_cutoff_torus | exact GlobalTheory.JR.LinDesc.exists_cutoff_torus | (intros; apply GlobalTheory.JR.LinDesc.exists_cutoff_torus <;> assumption)
end _root_.GlobalTheory.T
