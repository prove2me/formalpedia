-- Prove2me | solution 1 for Formalism.L2.Col.card_of_equiv_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:32:55.255+00:00
-- url     : https://prove2.me/submissions/fd6f0e17-e91f-47f0-89b0-d457133f5d51

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {A : Type} [AddCommGroup A] [Module (𝓞 E) A] {Q : Ideal (𝓞 E)} {i : ℕ}
    (h : Nonempty (A ≃ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ Q))) : Nat.card A = Nat.card (𝓞 E ⧸ Q) ^ i := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin i), Fintype.card_fin]
end Formalism.L2.Col
