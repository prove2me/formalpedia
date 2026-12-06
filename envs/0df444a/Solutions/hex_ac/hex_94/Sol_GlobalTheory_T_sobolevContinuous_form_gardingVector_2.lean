-- Prove2me | solution 2 for GlobalTheory.T.sobolevContinuous_form_gardingVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:24:54.22039+00:00
-- url     : https://prove2.me/submissions/3de17b43-bab8-4720-af19-4faf783a76ca

import Mathlib
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVector
import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_89.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVectorStatement
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_SobGarding_sobCont_gard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (P G : Matrix (Fin n) (Fin n) ℂ), IsUnit P → Pᴴ * Formalism.REAL.Jm ε * P = G → IsURepOn (UJset ε) σ → ∀ ℓ : H →ₗ[ℂ] ℂ, Sobolev₂ (lieG G) (trRep σ P) ℓ → (∀ φ, IsTest φ → ∃ C : ℝ, ∀ w, ‖ℓ (gard ε σ φ w)‖ ≤ C * ‖w‖) ∧ ∀ w ∈ smSub G (trRep σ P), (Continuous fun g : Formalism.REAL.UJ ε => ℓ (σ (umat g) w)) ∧ ∀ φ, IsTest φ → ℓ (gard ε σ φ w) = ∫ g : Formalism.REAL.UJ ε, φ (umat g) • ℓ (σ (umat g) w) ∂(Formalism.REAL.muG ε) := by
  first | exact @GlobalTheory.SobGarding.sobCont_gard | exact GlobalTheory.SobGarding.sobCont_gard | (intros; apply GlobalTheory.SobGarding.sobCont_gard <;> assumption)
end _root_.GlobalTheory.T
