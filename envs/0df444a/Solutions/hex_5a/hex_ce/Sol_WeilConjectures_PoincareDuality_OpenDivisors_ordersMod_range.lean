-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.OpenDivisors.ordersMod_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:14.207148+00:00
-- url     : https://prove2.me/submissions/bedeb3dc-27df-4396-9f78-4f7e1a26dc2a

import Mathlib
import Definitions.hex_ab.hex_43.Def_WeilConjectures_PoincareDuality_CurveDualityDivisorMod
import Definitions.hex_c6.hex_41.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisorsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.OpenDivisors.ordersMod_range`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.KummerRows

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

theorem sumCoeffs_residues {P : Type*} (n : ℕ) (D : P →₀ ℤ) :
    sumCoeffs P (ZMod n) (residues P n D) = (sumCoeffs P ℤ D : ZMod n) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE, Int.cast_add]
  | single p a =>
    rw [show residues P n (Finsupp.single p a) = Finsupp.single p (a : ZMod n) from
      Finsupp.mapRange_single (hf := (Int.castAddHom (ZMod n)).map_zero),
      sumCoeffs_single, sumCoeffs_single]

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]

private theorem degree_points (D : Points c →₀ ℤ) :
    letI := ffAlg c
    Divisor.degree (Finsupp.domCongr (placeEquiv c) D : Divisor K X.functionField) =
      sumCoeffs (Points c) ℤ D := by
  classical
  letI := ffAlg c
  haveI := WeilConjectures.isCurveOver_functionField c
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE]
  | single p a =>
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one, sumCoeffs_single]

/-- Divisors of functions modulo n are the divisors of degree zero -/
theorem _root_.solution (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) :
    (ordersMod c n).range = (sumCoeffs (Points c) (ZMod n)).ker := by
  classical
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  haveI := WeilConjectures.isCurveOver_functionField c
  let E : (Points c →₀ ℤ) ≃+ Divisor K X.functionField := Finsupp.domCongr (placeEquiv c)
  let P : Divisor K X.functionField →+ Pic K X.functionField := QuotientAddGroup.mk' _
  have hdeg (D : Points c →₀ ℤ) : Divisor.degree (E D) = sumCoeffs (Points c) ℤ D :=
    degree_points c D
  have eOrd (u : X.functionFieldˣ) (v : Place K X.functionField) :
      E (unitDiv c u) v = v.ord (u : X.functionField) := by
    change Finsupp.domCongr (placeEquiv c) (unitDiv c u) v = _
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, unitDiv_apply]
    change (placeEquiv c ((placeEquiv c).symm v)).ord (u : X.functionField) = _
    rw [Equiv.apply_symm_apply]
  ext A
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hd : (E (unitDiv c u.toMul)).IsPrincipal :=
      ⟨u.toMul, u.toMul.ne_zero, eOrd u.toMul⟩
    change sumCoeffs _ _ (residues (Points c) n (unitDiv c u.toMul)) = 0
    rw [sumCoeffs_residues, ← hdeg, Curve.degree_of_isPrincipal hd, Int.cast_zero]
  · intro hA
    obtain ⟨D, rfl⟩ := residues_surjective (Points c) n A
    have hd : (Curve.picDeg K X.functionField (P (E D)) : ZMod n) = 0 := by
      change (Divisor.degree (E D) : ZMod n) = 0
      rw [hdeg, ← sumCoeffs_residues]
      exact hA
    obtain ⟨v, hv⟩ := exists_place_deg_one c
    let e := Curve.picQuotEquiv n
      (HigherDirectImage.Curve.pic0_divisible_of_natCast_ne_zero c n (NeZero.ne n) hn) v hv
    have hq : reduce _ n (P (E D)) = 0 := by
      apply e.injective
      rw [map_zero]
      exact hd
    obtain ⟨p, hp⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq
    obtain ⟨D', hD'⟩ := QuotientAddGroup.mk'_surjective _ p
    have he : P (E D - n • D') = 0 := by
      rw [map_sub, map_nsmul, hD']
      exact sub_eq_zero.mpr hp.symm
    obtain ⟨u, hu, hU⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    let U := Units.mk0 u hu
    have hdiv : E (unitDiv c U) = E D - n • D' := by
      ext v
      rw [eOrd, hU]
      rfl
    have hD : D = unitDiv c U + n • E.symm D' := by
      apply E.injective
      rw [map_add, map_nsmul, E.apply_symm_apply, hdiv, sub_add_cancel]
    refine ⟨reduce _ n (Additive.ofMul U), ?_⟩
    rw [ordersMod_reduce, hD, map_add, map_nsmul]
    have hz : n • residues (Points c) n (E.symm D') = 0 := by
      ext v
      simp [nsmul_eq_mul]
    rw [hz, add_zero]

end WeilConjectures.PoincareDuality.OpenDivisors
end

end
