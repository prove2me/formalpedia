-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeNoether.exists_homogeneous_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:00:04.891024+00:00
-- url     : https://prove2.me/submissions/65127901-cf3f-4383-88fa-586b97d771a4

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_CompanionTheory_ConeNoether_homogeneousComponent_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether
namespace GlobalTheory.CompanionTheory.ConeNoether
theorem _root_.solution {K σ ι : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (hI : ∀ f ∈ I, ∀ n : ℕ, homogeneousComponent n f ∈ I) (l : ι → MvPolynomial σ K)
    (hl : ∀ i, (l i).IsHomogeneous 1)
    (h : ¬ AlgebraicIndependent K fun i => Ideal.Quotient.mk I (l i)) :
    ∃ (d : ℕ) (F : MvPolynomial ι K), F ≠ 0 ∧ F.IsHomogeneous d ∧ aeval l F ∈ I := by
  rw [algebraicIndependent_iff] at h
  push_neg at h
  obtain ⟨F, hF, hF0⟩ := h
  have hmem : aeval l F ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hF]
    have := comp_aeval_apply (R := K) (f := l) (Ideal.Quotient.mkₐ K I) F
    simpa using this
  obtain ⟨n, hn⟩ : ∃ n, homogeneousComponent n F ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hF0 (by rw [← sum_homogeneousComponent F]; simp [hc])
  exact ⟨n, _, hn, homogeneousComponent_isHomogeneous n F, by
    rw [← homogeneousComponent_aeval l hl]; exact hI _ hmem n⟩
end GlobalTheory.CompanionTheory.ConeNoether
