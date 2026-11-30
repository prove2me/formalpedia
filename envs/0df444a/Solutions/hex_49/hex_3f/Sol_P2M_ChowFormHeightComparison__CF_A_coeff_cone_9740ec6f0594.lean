-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_coeff_cone_9740ec6f0594
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:39.365311+00:00
-- url     : https://prove2.me/submissions/6f34129a-5cb8-4541-be09-3317087c3b78

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_fa.hex_e6.Thm_P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (g : MvPolynomial (Fin m) R) (d : ℕ) :
    (cone c t g).coeff d = eval₂Hom c t (homogeneousComponent d g) := by
  conv_lhs => rw [← g.sum_homogeneousComponent, map_sum]
  simp only [cone_of_homog c t (homogeneousComponent_isHomogeneous _ g), Polynomial.finsetSum_coeff,
    Polynomial.X_pow_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
end ChowFormHeightComparison₂.CF.A
