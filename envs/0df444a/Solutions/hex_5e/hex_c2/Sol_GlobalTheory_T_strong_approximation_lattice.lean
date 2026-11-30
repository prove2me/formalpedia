-- Prove2me | solution 1 for GlobalTheory.T.strong_approximation_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:31.812375+00:00
-- url     : https://prove2.me/submissions/da0b8822-73ee-4b3a-ba64-8f70a6b24efd

import Mathlib
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLattice
import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Theorems.hex_06.hex_f6.Thm_GlobalTheory_LatticeOnePlaceApprox_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)) (M : ℕ), 0 < M → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ y ∈ latLoc F L v,
    ∃ x ∈ L, (∃ z ∈ latLoc F L v, (fun i => (1 : Fv F v) ⊗ₜ[F] x i) = y + M • z) ∧
      ∀ u : HeightOneSpectrum (𝓞 F), u ≠ v → ∃ z ∈ latLoc F L u, (fun i => (1 : Fv F u) ⊗ₜ[F] x i) = M • z := by
  first | exact @GlobalTheory.LatticeOnePlaceApprox.exists_approx | exact GlobalTheory.LatticeOnePlaceApprox.exists_approx | (intros; apply GlobalTheory.LatticeOnePlaceApprox.exists_approx <;> assumption)
end _root_.GlobalTheory.T
