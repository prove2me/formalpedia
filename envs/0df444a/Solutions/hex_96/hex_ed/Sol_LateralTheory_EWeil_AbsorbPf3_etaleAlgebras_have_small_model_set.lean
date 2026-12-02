-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf3.etaleAlgebras_have_small_model_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:48:46.091567+00:00
-- url     : https://prove2.me/submissions/690d33cb-eee1-419c-b244-2778cc1ea603

import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Definitions.hex_c8.hex_11.Def_Development_EtaleCohomology_WeilConjectures_EtaleAlgebrasHaveSmallModelSet
import Theorems.hex_9b.hex_08.Thm_LateralTheory_E_t_E3Cut_Good_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf3
namespace LateralTheory.EWeil.AbsorbPf3
theorem _root_.solution : LateralTheory.EWeil.AbsorbPf.Model := by
  intro A
  refine ⟨Σ n : ℕ, {I : Ideal (MvPolynomial (Fin n) A) // (algebraMap A (MvPolynomial (Fin n) A ⧸ I)).Etale},
    fun x => CommRingCat.of (MvPolynomial (Fin x.1) A ⧸ x.2.1),
    fun x => CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin x.1) A ⧸ x.2.1)), fun x => x.2.2, ?_⟩
  intro B g hg
  letI := g.hom.toAlgebra
  haveI : Algebra.Etale A B := (RingHom.etale_algebraMap (R := A) (S := B)).mp hg
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mp inferInstance
  let eq : (MvPolynomial (Fin n) A ⧸ RingHom.ker f) ≃ₐ[A] B := Ideal.quotientKerAlgEquivOfSurjective hf
  haveI : Algebra.Etale A (MvPolynomial (Fin n) A ⧸ RingHom.ker f) := Algebra.Etale.of_equiv eq.symm
  have hE : (algebraMap A (MvPolynomial (Fin n) A ⧸ RingHom.ker f)).Etale :=
    (RingHom.etale_algebraMap).mpr inferInstance
  refine ⟨⟨n, RingHom.ker f, hE⟩, (eq.symm.toRingEquiv).toCommRingCatIso, ?_⟩
  ext a
  exact eq.symm.commutes a
end LateralTheory.EWeil.AbsorbPf3
