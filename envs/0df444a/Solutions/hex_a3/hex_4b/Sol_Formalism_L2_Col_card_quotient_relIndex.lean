-- Prove2me | solution 1 for Formalism.L2.Col.card_quotient_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:32:58.783099+00:00
-- url     : https://prove2.me/submissions/a74caa42-a996-45a7-97d7-2b5b2cd015db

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
theorem _root_.solution {C B N : Submodule (𝓞 E) (Sp E n)} (hCB : C ≤ B) :
    Nat.card ((N ⧸ C.comap N.subtype) ⧸ (B.comap N.subtype).map (C.comap N.subtype).mkQ) =
      B.toAddSubgroup.relIndex N.toAddSubgroup ∧
    Nat.card ((B.comap N.subtype).map (C.comap N.subtype).mkQ) * B.toAddSubgroup.relIndex N.toAddSubgroup =
      C.toAddSubgroup.relIndex N.toAddSubgroup := by
  have hC'B' : C.comap N.subtype ≤ B.comap N.subtype := Submodule.comap_mono hCB
  have hidx : ∀ A : Submodule (𝓞 E) (Sp E n),
      Nat.card (N ⧸ A.comap N.subtype) = A.toAddSubgroup.relIndex N.toAddSubgroup := by
    intro A
    rw [← Submodule.cardQuot_apply]
    rfl
  have h1 : Nat.card ((N ⧸ C.comap N.subtype) ⧸ (B.comap N.subtype).map (C.comap N.subtype).mkQ) =
      B.toAddSubgroup.relIndex N.toAddSubgroup := by
    rw [Nat.card_congr (Submodule.quotientQuotientEquivQuotient _ _ hC'B').toEquiv, hidx]
  refine ⟨h1, ?_⟩
  rw [← h1, ← hidx C,
    Submodule.card_eq_card_quotient_mul_card ((B.comap N.subtype).map (C.comap N.subtype).mkQ)]
end Formalism.L2.Col
