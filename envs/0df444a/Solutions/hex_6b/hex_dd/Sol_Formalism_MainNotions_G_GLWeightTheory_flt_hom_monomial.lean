-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_hom_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:26:08.940654+00:00
-- url     : https://prove2.me/submissions/1a3bb280-d47b-424b-a76f-d9d29be3a0ad

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_4a.hex_80.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {B₀ B' : Type*} [CommRing B₀] [CommRing B'] {σ : Type*} (Fl' : flt_Fil B')
    (φ : MvPolynomial σ B₀ →+* B') (wt : (σ →₀ ℕ) →+ ℤ)
    (hX : ∀ w, φ (X w) ∈ Fl'.F (wt (Finsupp.single w 1))) (m : σ →₀ ℕ) :
    φ (monomial m 1) ∈ Fl'.F (wt m) := by
  induction m using Finsupp.induction
  next =>
    rw [← MvPolynomial.C_apply, _root_.map_one, _root_.map_one, _root_.map_zero]
    exact Fl'.one_mem
  next a k f _ _ ih =>
    have e1 : monomial (Finsupp.single a k + f) (1 : B₀) = X a ^ k * monomial f 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    have e2 : wt (Finsupp.single a k) = (k : ℤ) * wt (Finsupp.single a 1) := by
      rw [← nsmul_eq_mul, ← _root_.map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e1, _root_.map_mul, _root_.map_pow, _root_.map_add, e2]
    exact Fl'.mul_mem (flt_pow_mem Fl' (hX a) k) ih
end Formalism.MainNotions.G.GLWeightTheory
