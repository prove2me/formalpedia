-- Prove2me | solution 1 for GlobalTheory.T.stableQuadraticGaussIntegral_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:16:03.541859+00:00
-- url     : https://prove2.me/submissions/0ea0d6ec-7a3c-4e84-9977-79c782085631

import Mathlib
import Definitions.hex_6c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussIntegralSqEqOne
import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussIntegralSqEqOneStatement
import Theorems.hex_55.hex_11.Thm_GlobalTheory_JR_WeilQuad_stableGauss_sq_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ) (x : A.Kˣ) (μ : Measure A.L) (ω : A.K → ℂ), Hyp A ψ x μ ω → ∀ G₁ : ℂ, IsStableGauss A ψ x μ 1 G₁ → G₁ ^ 2 = 1 := by
  first | exact @GlobalTheory.JR.WeilQuad.stableGauss_sq_eq_one | exact GlobalTheory.JR.WeilQuad.stableGauss_sq_eq_one | (intros; apply GlobalTheory.JR.WeilQuad.stableGauss_sq_eq_one <;> assumption)
end _root_.GlobalTheory.T
