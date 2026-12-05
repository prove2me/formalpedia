-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDivisorComponent_order
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:27.13646+00:00
-- url     : https://prove2.me/submissions/03c02478-5cc5-4660-9b6f-0754e4a1b1ba

import Mathlib
import Definitions.hex_99.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPrimeFibre
import Theorems.hex_6d.hex_ae.Thm_WeilConjectures_PoincareDuality_TraceFK_chartFractionMap_algebraMap
import Theorems.hex_2e.hex_b5.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_order_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDivisorComponent_order`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Ideal IsDedekindDomain

namespace WeilConjectures.PoincareDuality.TraceFK

universe u

variable {A k : Type u} {B : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Field k] [IsAlgClosed k]

theorem chartInertiaDeg_eq_one_of_point (p : HeightOneSpectrum A) (l : A →+* k)
    (hl : Function.Surjective l) (hp : p.asIdeal = RingHom.ker l)
    (q : HeightOneSpectrum B) (hq : q.asIdeal.LiesOver p.asIdeal) :
    q.asIdeal.inertiaDeg A = 1 := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : q.asIdeal.IsMaximal := q.isMaximal
  let : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let : Field (B ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  let e : A ⧸ p.asIdeal ≃+* k := by
    rw [hp]
    exact l.quotientKerEquivOfSurjective hl
  have : IsAlgClosed (A ⧸ p.asIdeal) := IsAlgClosed.of_ringEquiv k _ e.symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal q.asIdeal]
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    IsAlgClosed.algebraMap_bijective_of_isIntegral

variable {K L : Type*} [Module.IsTorsionFree A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [IsFractionRing B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

theorem chartNorm_order_atPrime_of_point (p : HeightOneSpectrum A) (l : A →+* k)
    (hl : Function.Surjective l) (hp : p.asIdeal = RingHom.ker l) (x : Lˣ) :
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal},
        finiteExtensionOrder q.1 x := by
  have hq (q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal}) :
      q.1.asIdeal.inertiaDeg A = 1 :=
    chartInertiaDeg_eq_one_of_point p l hl hp q.1 q.2
  simpa only [hq, Nat.cast_one, one_mul] using chartNorm_order_atPrime (B := B) p x

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite IsDedekindDomain
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k]
  {X : Scheme.{0}} [IsIntegral X] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (d : ChartData X)

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] in

theorem chartPointRingHom_surjective (l : (etalePt (kPts c)).obj d.obj) :
    Function.Surjective (Spec.preimage l.1).hom :=
  fun a ↦ ⟨d.φ (kappa c d.hU a), d.ρ_kappa l a⟩

set_option backward.isDefEq.respectTransparency.types false in

theorem chartDivisorValue_order (l : (etalePt (kPts c)).obj d.obj)
    (s : ToType ((Gpush X).obj.obj (op d.obj))) :
    Cech.val ((divMap c).hom.app (op d.obj) s) l =
      finiteExtensionOrder (d.hos l) (Units.map d.ψ.toMonoidHom (Gm.unit _ s)) := by
  rw [divMap_val, divMapP_app]
  change d.ordAt l.1 (d.ψ (Gm.unit _ s).val) = _
  exact d.ordAt_eq l.1 (d.hos l) rfl _

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY]
  (dX : ChartData X) (dY : ChartData Y)
  (a : Spec dX.B ⟶ Spec dY.B) [IsFinite a] [Flat a]
  (b : ((smallEtaleBaseChange (genericMap X)).obj dX.obj).left ⟶
    ((smallEtaleBaseChange (genericMap Y)).obj dY.obj).left)

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

set_option backward.isDefEq.respectTransparency.types false in

/-- Orders of norms on a chart -/
theorem _root_.solution
    (ha : a ≫ dY.obj.hom ≫ cY = dX.obj.hom ≫ cX)
    (hb : b ≫ pullback.fst dY.obj.hom (genericMap Y) =
      pullback.fst dX.obj.hom (genericMap X) ≫ a)
    (y : (etalePt (kPts cY)).obj dY.obj)
    (s : ToType ((Gpush X).obj.obj (op dX.obj))) :
    let : Algebra dY.L dX.L := (chartFractionMap dX dY b).toAlgebra
    finiteExtensionOrder (dY.hos y)
      (Units.map (Algebra.norm dY.L) (Units.map dX.ψ.toMonoidHom (Gm.unit _ s))) =
    ∑ᶠ l : {l : (etalePt (kPts cX)).obj dX.obj // l.1 ≫ a = y.1},
      Cech.val ((divMap cX).hom.app (op dX.obj) s) l.1 := by
  let : Algebra dY.L dX.L := (chartFractionMap dX dY b).toAlgebra
  let : Algebra dY.B dX.B := (Spec.preimage a).hom.toAlgebra
  let : Algebra dY.B dX.L :=
    ((algebraMap dX.B dX.L).comp (Spec.preimage a).hom).toAlgebra
  let : IsScalarTower dY.B dX.B dX.L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower dY.B dY.L dX.L :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (chartFractionMap_algebraMap dX dY a b hb x).symm
  have hf : IsFinite (Spec.map (Spec.preimage a)) := (Spec.map_preimage a).symm ▸ ‹IsFinite a›
  have hflat : Flat (Spec.map (Spec.preimage a)) := (Spec.map_preimage a).symm ▸ ‹Flat a›
  let : Module.Finite dY.B dX.B := (IsFinite.SpecMap_iff _).mp hf
  let : Module.Flat dY.B dX.B := Flat.SpecMap_iff.mp hflat
  let x := Units.map dX.ψ.toMonoidHom (Gm.unit _ s)
  have h := chartNorm_order_atPrime_of_point (B := dX.B) (K := dY.L) (dY.hos y)
    (Spec.preimage y.1).hom (chartPointRingHom_surjective cY dY y) rfl x
  refine h.trans ?_
  let e := chartDivisorPrimeFibreEquiv cX cY dX dY a ha y
  refine finsum_eq_of_bijective e.symm e.symm.bijective fun q ↦ ?_
  rw [chartDivisorValue_order]
  change finiteExtensionOrder q.1 x = finiteExtensionOrder (e (e.symm q)).1 x
  rw [Equiv.apply_symm_apply]

end WeilConjectures.PoincareDuality.TraceFK
end

end
