-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.card_pow_sV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:06.727922+00:00
-- url     : https://prove2.me/submissions/482aee0b-00cd-44b0-8e14-28fe676fce25

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (V W : Submodule k (Fin n → k)) (a : ℕ) (Y : Matrix (Fin n) (Fin n) k)
    [∀ (c : Fin a → Fin n → k), Decidable (∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W)] :
    (Nat.card (sV V W Y) : ℂ) ^ a =
      ∑ c : Fin a → Fin n → k, if ∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W then 1 else 0 := by
  have h1 : Nat.card (sV V W Y) ^ a = Nat.card (Fin a → sV V W Y) := by simp [Nat.card_fun]
  have h2 : Nat.card (Fin a → sV V W Y) = Nat.card {c : Fin a → Fin n → k // ∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W} :=
    Nat.card_congr (Equiv.subtypePiEquivPi).symm
  rw [← Nat.cast_pow, h1, h2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp
end GlobalTheory.CompanionTheory.Jp.Pos
