-- Prove2me | solution 1 for GlobalTheory.T.exists_repMatrix_combination_killing_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:51:02.888441+00:00
-- url     : https://prove2.me/submissions/ec942f87-1c94-4725-992d-cc89f26323aa

import Mathlib
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepMatrixCombinationKillingCharacters
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepMatrixCombinationKillingCharactersStatement
import Theorems.hex_c8.hex_1c.Thm_GlobalTheory_MatCorner_exists_comb_kills_chars


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ A : Type} [Group Γ] [CommRing A] {r : ℕ} (ρ : Γ →* GL (Fin r) A) (χ : ℕ → (Γ →* Aˣ)), 2 ≤ r → Submodule.span A (Set.range (mat ρ)) = ⊤ → ∀ P : Matrix (Fin r) (Fin r) A, ∃ (m : ℕ) (f : Fin m → A) (h : Fin m → Γ), ∑ k, f k • mat ρ (h k) = P ∧ ∀ c : ℕ, ∑ k, f k * ((χ c (h k) : Aˣ) : A) = 0 := by
  first | exact @GlobalTheory.MatCorner.exists_comb_kills_chars | exact GlobalTheory.MatCorner.exists_comb_kills_chars | (intros; apply GlobalTheory.MatCorner.exists_comb_kills_chars <;> assumption)
end _root_.GlobalTheory.T
