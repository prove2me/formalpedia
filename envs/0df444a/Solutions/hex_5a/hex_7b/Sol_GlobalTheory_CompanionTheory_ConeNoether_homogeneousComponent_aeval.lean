-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeNoether.homogeneousComponent_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:57:59.056897+00:00
-- url     : https://prove2.me/submissions/46e81395-72b2-445a-8653-92a923909bfb

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous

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
theorem _root_.solution {K σ ι : Type*} [Field K] (l : ι → MvPolynomial σ K)
    (hl : ∀ i, (l i).IsHomogeneous 1) (F : MvPolynomial ι K) (n : ℕ) :
    homogeneousComponent n (aeval l F) = aeval l (homogeneousComponent n F) := by
  classical
  have key : ∀ k, homogeneousComponent n (aeval l (homogeneousComponent k F)) =
      if n = k then aeval l (homogeneousComponent k F) else 0 := fun k => by
    have h := (homogeneousComponent_isHomogeneous k F).aeval l hl
    rw [one_mul] at h
    exact homogeneousComponent_of_mem h
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  simp only [key, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
end GlobalTheory.CompanionTheory.ConeNoether
