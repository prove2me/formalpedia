-- Prove2me | solution 1 for UpperTheory.Cb.OffDiagonalContinuation.cont_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:32.010784+00:00
-- url     : https://prove2.me/submissions/6b53138e-202f-4dd8-8efd-b356e06065ec

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
namespace UpperTheory.Cb.OffDiagonalContinuation
theorem _root_.solution (q : ℕ) (i m : ℤ) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (K : Ideal A) :
    HtOffCont q φ K D s t m i ↔ (sysOf φ D s t q i m he K).Surj ∧ (sysOf φ D s t q i m he K).Inj := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun j y hy => ?_⟩
    · obtain ⟨j, _, y, e⟩ := h1 x
      exact ⟨j, y, e⟩
    · obtain ⟨k, f, _, e⟩ := h2 j (offT φ D s t he K j) y hy
      exact ⟨k, f, e⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun j h y hy => ?_⟩
    · obtain ⟨j, y, e⟩ := h1 x
      exact ⟨j, offT φ D s t he K j, y, e⟩
    · obtain ⟨k, f, e⟩ := h2 j y hy
      exact ⟨k, f, offD D s K f, e⟩
end UpperTheory.Cb.OffDiagonalContinuation
