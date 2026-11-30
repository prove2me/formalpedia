-- Prove2me | solution 1 for GlobalTheory.T.besselFunctional_equivariant_unipotent_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:22:41.614981+00:00
-- url     : https://prove2.me/submissions/6c37e842-4c5d-41b1-b416-3ad27e600ff1

import Mathlib
import Definitions.hex_20.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalEquivariantUnipotentCharacter
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_8a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalEquivariantUnipotentCharacterStatement
import Theorems.hex_2d.hex_65.Thm_GlobalTheory_SgInf_Afun_isSPsiEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)), Std σ w a μG d → Side z π μS → ∀ u ∈ DD σ w, ∀ v ∈ DD σ w, ∀ ξ : Wp, IsSPsiEquiv z (psiGen k r z c) π (Afun (psiGen k r z c) π μS σ u v ξ) := by
  first | exact @GlobalTheory.SgInf.Afun_isSPsiEquiv | exact GlobalTheory.SgInf.Afun_isSPsiEquiv | (intros; apply GlobalTheory.SgInf.Afun_isSPsiEquiv <;> assumption)
end _root_.GlobalTheory.T
