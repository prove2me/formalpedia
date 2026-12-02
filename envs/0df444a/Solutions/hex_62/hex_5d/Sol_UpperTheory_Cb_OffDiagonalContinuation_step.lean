-- Prove2me | solution 1 for UpperTheory.Cb.OffDiagonalContinuation.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:16.186839+00:00
-- url     : https://prove2.me/submissions/bce18cde-2e1e-43af-b42a-49b16a5cf7ed

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
import Theorems.hex_08.hex_95.Thm_UpperTheory_Cb_OffDiagonalContinuation_Sys_prod_surj
import Theorems.hex_77.hex_5e.Thm_UpperTheory_Cb_OffDiagonalContinuation_Sys_prod_inj
import Theorems.hex_5d.hex_07.Thm_UpperTheory_Cb_OffDiagonalContinuation_Sys_five
import Theorems.hex_22.hex_cd.Thm_UpperTheory_Cb_OffDiagonalContinuation_mv
import Theorems.hex_95.hex_58.Thm_UpperTheory_Cb_OffDiagonalContinuation_cont_iff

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
theorem _root_.solution [IsFiltered J] (q : ℕ) (i : ℤ) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
    (KU KV KW KP : Ideal A)
    (hsq : ∀ (R : Type) [CommRing R] (ψ : A →+* R),
      Sq (off R (KU.map ψ)) (off R (KV.map ψ)) (off R (KW.map ψ)) (off R (KP.map ψ)))
    (hU : ∀ m, HtOffCont q φ KU D s t m i) (hV : ∀ m, HtOffCont q φ KV D s t m i)
    (hP : ∀ m, HtOffCont q φ KP D s t m i) (n : ℤ) : HtOffCont q φ KW D s t n i := by
  obtain ⟨d, hex, hnat⟩ := mv q i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  have u := fun m => (cont_iff φ D s t q i m he KU).1 (hU m)
  have v := fun m => (cont_iff φ D s t q i m he KV).1 (hV m)
  have p := fun m => (cont_iff φ D s t q i m he KP).1 (hP m)
  have hpu : ∀ (R : Type) [CommRing R] (ψ : A →+* R), off R (KP.map ψ) ≤ off R (KU.map ψ) := fun R _ ψ => (hsq R ψ).pu
  have hpv : ∀ (R : Type) [CommRing R] (ψ : A →+* R), off R (KP.map ψ) ≤ off R (KV.map ψ) := fun R _ ψ => (hsq R ψ).pv
  have huw : ∀ (R : Type) [CommRing R] (ψ : A →+* R), off R (KU.map ψ) ≤ off R (KW.map ψ) := fun R _ ψ => (hsq R ψ).uw
  have hvw : ∀ (R : Type) [CommRing R] (ψ : A →+* R), off R (KV.map ψ) ≤ off R (KW.map ψ) := fun R _ ψ => (hsq R ψ).vw
  refine (cont_iff φ D s t q i (m + 1) he KW).2 (Sys.five
    ((resHom φ D s t q i m he KP KU hpu).diff (resHom φ D s t q i m he KP KV hpv))
    (dHom φ D s t q i m he KU KV KW KP hsq d hnat)
    ((resHom φ D s t q i (m + 1) he KU KW huw).pair (resHom φ D s t q i (m + 1) he KV KW hvw))
    ((resHom φ D s t q i (m + 1) he KP KU hpu).diff (resHom φ D s t q i (m + 1) he KP KV hpv))
    (fun _ => (hex (hsq _ _) m).1) (fun _ => (hex (hsq _ _) m).2.1) (fun _ => (hex (hsq _ _) (m + 1)).2.2)
    (hex (hsq _ _) m).1 (hex (hsq _ _) m).2.1 (hex (hsq _ _) (m + 1)).2.2
    (Sys.prod_surj (u m).1 (v m).1) (p m).1 (p m).2 (Sys.prod_surj (u (m + 1)).1 (v (m + 1)).1)
    (Sys.prod_inj (u (m + 1)).2 (v (m + 1)).2) (p (m + 1)).2)
end UpperTheory.Cb.OffDiagonalContinuation
