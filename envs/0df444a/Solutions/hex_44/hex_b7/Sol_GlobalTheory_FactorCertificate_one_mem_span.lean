-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.one_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:19.508956+00:00
-- url     : https://prove2.me/submissions/42d136e3-045a-4c28-abae-8a4466929776

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
import Theorems.hex_fd.hex_90.Thm_GlobalTheory_FactorCertificate_coeff_monicOf
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_FactorCertificate_ringHom_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {F : Type} [Field F] [IsAlgClosed F] (Φ : F[X][X]) (hΦ : Irreducible Φ)
    (a b m : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : MvPolynomial (Unk a b m) F) ∈ Ideal.span (Set.range (eqn Φ a b m)) := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h)
  obtain ⟨x, rfl⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).1 hM
  have h0 : ∀ p, MvPolynomial.eval x (eqn Φ a b m p) = 0 := fun p => by
    have := (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).1
      (hle (Ideal.subset_span ⟨p, rfl⟩))
    simpa [MvPolynomial.aeval_eq_eval] using this
  have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id F := by
    ext; simp
  have hAB : Φ = monicOf (fun y => x (Sum.inl y)) * monicOf (fun y => x (Sum.inr y)) := by
    symm
    rw [← sub_eq_zero]
    ext i j
    have := h0 (i, j)
    rw [ringHom_eqn, hc] at this
    simpa using this
  have key : ∀ {d : ℕ} (v : Fin d × Fin (m + 1) → F), d ≠ 0 → ¬ IsUnit (monicOf v) := by
    intro d v hd hu
    have h1 := natDegree_eq_zero_of_isUnit hu
    have h2 : d ≤ (monicOf v).natDegree :=
      le_natDegree_of_ne_zero (by rw [coeff_monicOf]; exact one_ne_zero)
    omega
  rcases hΦ.isUnit_or_isUnit hAB with hu | hu
  · exact key _ ha hu
  · exact key _ hb hu
end GlobalTheory.FactorCertificate
