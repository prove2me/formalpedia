-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.exists_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:32:57.928621+00:00
-- url     : https://prove2.me/submissions/566b20f0-7f2e-4753-a096-61b827e72b2b

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) (l : List (Matrix (Fin n) (Fin n) ℂ))
    (hl : ∀ X ∈ l, X ∈ lie G) :
    ∃ L : smooth G ρ →ₗ[ℂ] smooth G ρ, ∀ w : smooth G ρ, (L w : H) = l.foldr (dRep ρ) w := by
  induction l with
  | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
  | cons X l ih =>
    obtain ⟨L, hL⟩ := ih fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    exact ⟨dOp hG hρ (hl X List.mem_cons_self) ∘ₗ L, fun w => by rw [List.foldr_cons, ← hL]; rfl⟩
end GlobalTheory.LowTypeDetermined
