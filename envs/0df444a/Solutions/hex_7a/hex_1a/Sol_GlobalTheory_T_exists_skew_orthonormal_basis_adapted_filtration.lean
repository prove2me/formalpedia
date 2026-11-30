-- Prove2me | solution 1 for GlobalTheory.T.exists_skew_orthonormal_basis_adapted_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:07:09.984495+00:00
-- url     : https://prove2.me/submissions/93fdf031-b9d3-4fc5-9b64-90c4e2d59856

import Mathlib
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_74.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltrationStatement
import Theorems.hex_6a.hex_a0.Thm_GlobalTheory_SkewBasis_exists_skew_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n d m : ℕ) (ε : Fin n → Bool) (A : ℕ → Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (deg : Fin d → ℕ), (∀ c, A (c + 1) ≤ A c) → A m = ⊥ → (∀ c, ∀ X ∈ A c, Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε ∈ A c) → (∀ c, Module.finrank ℂ (A c) = Module.finrank ℂ (A (c + 1)) + Fintype.card {i : Fin d // deg i = c}) → ∃ B : Fin d → Matrix (Fin n) (Fin n) ℂ, (∀ i k, (B i * (B k)ᴴ).trace = if i = k then 1 else 0) ∧ (∀ i, Formalism.REAL.inG ε (B i)) ∧ ∀ c, A c = Submodule.span ℂ (B '' {i | c ≤ deg i}) := by
  first | exact @GlobalTheory.SkewBasis.exists_skew_basis | exact GlobalTheory.SkewBasis.exists_skew_basis | (intros; apply GlobalTheory.SkewBasis.exists_skew_basis <;> assumption)
end _root_.GlobalTheory.T
