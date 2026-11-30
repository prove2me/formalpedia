-- Prove2me | solution 1 for GlobalTheory.T.exists_cuspidalCharacter_of_regularCharacter_GLn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:11:41.171151+00:00
-- url     : https://prove2.me/submissions/a218ea63-9e35-4f55-8942-87827e5e1158

import Mathlib
import Definitions.hex_1b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalCharacterOfRegularCharacterGLn
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalCharacterOfRegularCharacterGLnStatement
import Theorems.hex_83.hex_6c.Thm_GlobalTheory_GreenRegular_exists_cusp_of_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (d : ℕ), 0 < d → ∀ (K : Type) [Field K] [Algebra (ZMod g) K], Module.finrank (ZMod g) K = d → ∃ τ : (Kˣ →* ℂˣ) → Gn g d → ℂ, (∀ θ, IsRegularChar g d θ → IsCusp (τ θ) ∧ τ θ 1 = ∏ i ∈ Finset.Ico 1 d, ((g : ℂ) ^ i - 1) ∧ ∀ y : Gn g d, Irreducible (y : Mt g d).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g d).charpoly = 0 → τ θ y = (-1) ^ (d - 1) * ∑ i ∈ Finset.range d, ((θ (z ^ g ^ i) : ℂˣ) : ℂ)) ∧ (∀ θ θ', IsRegularChar g d θ → IsRegularChar g d θ' → (τ θ = τ θ' ↔ ∃ i < d, θ' = θ ^ g ^ i)) := by
  first | exact @GlobalTheory.GreenRegular.exists_cusp_of_regular | exact GlobalTheory.GreenRegular.exists_cusp_of_regular | (intros; apply GlobalTheory.GreenRegular.exists_cusp_of_regular <;> assumption)
end _root_.GlobalTheory.T
