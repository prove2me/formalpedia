-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.sum_log_norm_embeddings_eq_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:09.686035+00:00
-- url     : https://prove2.me/submissions/ea1352ca-3cee-444b-afd3-648b09488ac5

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution (k A : Type) [Field k] [NumberField k] [NormedField A]
    [CharZero A] [IsAlgClosed A] (x : k) (hx : x ≠ 0) :
    ∑ j : k →+* A, Real.log ‖j x‖ = Real.log ‖((Algebra.norm ℚ x : ℚ) : A)‖ := by
  letI : Algebra ℚ A := DivisionRing.toRatAlgebra
  have h1 : algebraMap ℚ A (Algebra.norm ℚ x) = ∏ σ : k →ₐ[ℚ] A, σ x :=
    Algebra.norm_eq_prod_embeddings ℚ A x
  have h2 : ((Algebra.norm ℚ x : ℚ) : A) = ∏ σ : k →ₐ[ℚ] A, σ x := by
    rw [← h1]; simp
  have h3 : ∏ σ : k →ₐ[ℚ] A, σ x = ∏ j : k →+* A, j x :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom (R := k) (S := A)).symm _ _ (fun σ => rfl)
  rw [h2, h3, norm_prod, Real.log_prod]
  intro j _
  exact norm_ne_zero_iff.mpr ((map_ne_zero j).mpr hx)
end GlobalTheory.CompanionTheory.Ar.Fl
