-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.DiagPf.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:41.17486+00:00
-- url     : https://prove2.me/submissions/6916ddcd-a47a-4635-b048-d84c04e1eb55

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz LateralTheory.CohomologicalPurity.Hz.DiagPf
variable {A : Type} [CommRing A] (I : Ideal A)
variable {I}
namespace LateralTheory.CohomologicalPurity.Hz.DiagPf
theorem _root_.solution (hC : LeafComp) {T : Type} [CommRing T] (φ : A →+* T) (h : Good φ I) :
    ∃ (X : Obj I) (ρ : T →+* X.Q), ρ.comp φ = X.s := by
  let _ := φ.toAlgebra
  have : Algebra.Etale A T := h.etale
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType A T)
  let e0 := Ideal.quotientKerAlgEquivOfSurjective hf
  have hcomp : (e0.symm : T →+* MvPolynomial (Fin n) A ⧸ RingHom.ker f).comp φ =
      algebraMap A (MvPolynomial (Fin n) A ⧸ RingHom.ker f) := by
    have := AlgHom.comp_algebraMap (e0.symm : T →ₐ[A] MvPolynomial (Fin n) A ⧸ RingHom.ker f)
    rw [← RingHom.algebraMap_toAlgebra φ]
    exact this
  have hg : Good (algebraMap A (MvPolynomial (Fin n) A ⧸ RingHom.ker f)) I := by
    rw [← hcomp]
    exact hC.2 _ _ _ _ _ _ h (hC.1 _ _ e0.symm.toRingEquiv _)
  exact ⟨⟨n, RingHom.ker f, hg⟩, e0.symm, hcomp⟩
end LateralTheory.CohomologicalPurity.Hz.DiagPf
