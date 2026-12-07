-- Prove2me | solution 2 for WeilConjectures.Curve.pushforwardAlong_frobAlg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.779316+00:00
-- url     : https://prove2.me/submissions/b9e9c785-1076-47d7-9748-1df16e2bf2d0

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_cf.hex_38.Def_AlgebraicCurve_DivisorPushPull
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_88.hex_af.Def_WeilConjectures_Curve_FrobPushforward
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
set_option autoImplicit false

section

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p]
  [CharP F p] [PerfectRing K p] (e : ℕ) (ψ : F ≃+* F)
  (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K F ((iterateFrobeniusEquiv K p e).symm a))

variable [IsAlgClosed K] [IsCurveOver K F]

lemma _root_.WeilConjectures.Curve.inertiaDegAlong_frobAlg (w : Place K F) :
    letI := algebraAlong (WeilConjectures.Curve.frobAlg p e ψ hψ)
    haveI := isScalarTower_along (WeilConjectures.Curve.frobAlg p e ψ hψ)
    haveI := isIntegral_along (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ)
    w.inertiaDeg F = 1 := by
  let := algebraAlong (WeilConjectures.Curve.frobAlg p e ψ hψ)
  have := isScalarTower_along (WeilConjectures.Curve.frobAlg p e ψ hψ)
  have := isIntegral_along (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ)
  have h := Place.deg_restrict_mul_inertiaDeg (F := F) w
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
  exact h

theorem _root_.solution (D : Divisor K F) :
    Divisor.pushforwardAlong (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ) D =
      (WeilConjectures.Curve.divTransport (iterateFrobeniusEquiv K p e).symm ψ hψ).symm D := by
  have h : Divisor.pushforwardAlong (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ) =
      (WeilConjectures.Curve.divTransport (iterateFrobeniusEquiv K p e).symm ψ hψ).symm.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro w n
    letI := algebraAlong (WeilConjectures.Curve.frobAlg p e ψ hψ)
    haveI := isScalarTower_along (WeilConjectures.Curve.frobAlg p e ψ hψ)
    haveI := isIntegral_along (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ)
    change Divisor.pushforward F (Finsupp.single w n) = _
    rw [Divisor.pushforward_single, WeilConjectures.Curve.inertiaDegAlong_frobAlg, Nat.cast_one, mul_one]
    change Finsupp.single (Place.restrictAlong (WeilConjectures.Curve.frobAlg p e ψ hψ) (WeilConjectures.Curve.isIntegral_frobAlg p e ψ hψ) w) n = _
    rw [WeilConjectures.Curve.restrictAlong_frobAlg]
    simp [WeilConjectures.Curve.divTransport, Finsupp.equivMapDomain_single]
  exact DFunLike.congr_fun h D

end WeilConjectures.Curve

end

end
