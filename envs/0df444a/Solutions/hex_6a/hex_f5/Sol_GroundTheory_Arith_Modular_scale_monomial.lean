-- Prove2me | solution 1 for GroundTheory.Arith.Modular.scale_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:37:06.31086+00:00
-- url     : https://prove2.me/submissions/7ed8c544-4b99-433d-8729-e8dc0681ffc1

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DirectSum
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
variable {R : Type u} [CommRing R] {σ : Type*} {Q : Type*} [CommRing Q] (π : MvPolynomial σ R →+* Q)
  (i : σ)
namespace GroundTheory.Arith.Modular
theorem _root_.solution (e : σ →₀ ℕ) (c : R) :
    scale π i (MvPolynomial.monomial e c) *
        algebraMap Q (Localization.Away (π (MvPolynomial.X i))) (π (MvPolynomial.X i) ^ e.degree) =
      algebraMap Q _ (π (MvPolynomial.monomial e c)) := by
  set u := IsLocalization.Away.invSelf (S := Localization.Away (π (MvPolynomial.X i)))
    (π (MvPolynomial.X i))
  have hu : algebraMap Q _ (π (MvPolynomial.X i)) * u = 1 := IsLocalization.Away.mul_invSelf _
  have hdeg : e.degree = ∑ j ∈ e.support, e j := rfl
  have hinv : (e.prod fun _ k => u ^ k) *
      algebraMap Q (Localization.Away (π (MvPolynomial.X i))) (π (MvPolynomial.X i) ^ e.degree) = 1 := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_pow, ← hdeg, ← mul_pow, mul_comm, hu, one_pow]
  simp only [scale, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.comp_apply]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul, mul_assoc, mul_assoc, hinv, mul_one, MvPolynomial.monomial_eq, map_mul,
    map_mul, map_finsuppProd, map_finsuppProd]
  simp only [map_pow]
end GroundTheory.Arith.Modular
