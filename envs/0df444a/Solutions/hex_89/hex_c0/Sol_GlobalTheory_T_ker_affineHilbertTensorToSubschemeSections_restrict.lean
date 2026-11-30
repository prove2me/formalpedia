-- Prove2me | solution 1 for GlobalTheory.T.ker_affineHilbertTensorToSubschemeSections_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:42.952163+00:00
-- url     : https://prove2.me/submissions/3d2c6964-08c2-4922-baa7-a41eccc4e25f

import Mathlib
import Definitions.hex_4d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorToSubschemeSectionsRestric
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_ef.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorToSubschemeSectionsRestricStatement
import Theorems.hex_0f.hex_aa.Thm_GlobalTheory_HilbAff_kappa_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A)) (I : (pullback (GlobalTheory.HilbAff.str A B) g).IdealSheafData) (U V : T.affineOpens) (h : (U : T.Opens) ≤ V), letI := (GlobalTheory.HilbAff.secAlg A g U).toAlgebra; letI := (GlobalTheory.HilbAff.secAlg A g V).toAlgebra; ∃ ρ : Γ(T, V) →ₐ[A] Γ(T, U), ρ.toRingHom = (T.presheaf.map (homOfLE h).op).hom ∧ (RingHom.ker (GlobalTheory.HilbAff.kappa A B g I V)).map (Algebra.TensorProduct.map ρ (AlgHom.id A B)) ≤ RingHom.ker (GlobalTheory.HilbAff.kappa A B g I U) := by
  first | (exact @GlobalTheory.HilbAff.kappa_res) | (exact GlobalTheory.HilbAff.kappa_res) | (intros; apply GlobalTheory.HilbAff.kappa_res  <;> assumption)
end _root_.GlobalTheory.T
