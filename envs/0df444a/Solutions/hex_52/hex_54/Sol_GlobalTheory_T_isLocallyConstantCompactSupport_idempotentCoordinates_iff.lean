-- Prove2me | solution 1 for GlobalTheory.T.isLocallyConstantCompactSupport_idempotentCoordinates_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T18:20:00.843737+00:00
-- url     : https://prove2.me/submissions/a566ff01-12a7-4a65-8133-451b22571456

import Mathlib
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantCompactSupportIdempotentCoordin
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WHyp
import Definitions.hex_e4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantCompactSupportIdempotentCoordinStatement
import Theorems.hex_1c.hex_30.Thm_GlobalTheory_JR_Hyp_isTest_coord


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
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (e : A.L), (∀ p, Hyp.ci A e (Hyp.cc A e p) = p) → (∀ y, Hyp.cc A e (Hyp.ci A e y) = y) → (∀ φ : A.L → ℂ, IsTest φ → IsTest (fun p => φ (Hyp.cc A e p))) ∧ ∀ Φ : A.K × A.K → ℂ, IsTest Φ → IsTest (fun y => Φ (Hyp.ci A e y)) := by
  first | exact @GlobalTheory.JR.Hyp.isTest_coord | exact GlobalTheory.JR.Hyp.isTest_coord | (intros; apply GlobalTheory.JR.Hyp.isTest_coord <;> assumption)
end _root_.GlobalTheory.T
