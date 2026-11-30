-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.span_image_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:16.78713+00:00
-- url     : https://prove2.me/submissions/eb5bd3b4-0abc-4945-916e-4bcd92a78cbc

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {σ : R →+* R} {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B]
variable [IsDomain R] [IsDiscreteValuationRing R] [Module.Free R A] [Module.Finite R A]
omit [IsDomain R] [IsDiscreteValuationRing R]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution [Nontrivial R] (i : A →ₛₗ[σ] B)
    (hi : ∀ (n : ℕ) (b : Basis (Fin n) R A), LinearIndependent R (fun k => i (b k)) ∧
      span R (Set.range fun k => i (b k)) = ⊤) :
    span R (Set.range i) = ⊤ ∧ Module.Free R B ∧ Module.Finite R B ∧ finrank R B = finrank R A := by
  obtain ⟨hli, hsp⟩ := hi _ (Module.finBasis R A)
  let c : Basis _ R B := Basis.mk hli hsp.ge
  refine ⟨?_, Module.Free.of_basis c, Module.Finite.of_basis c, ?_⟩
  · rw [eq_top_iff, ← hsp]
    exact span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)
  · rw [finrank_eq_card_basis c, Fintype.card_fin]
end GlobalTheory.HodgeConjLength
