-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_pointPushout
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:29.158219+00:00
-- url     : https://prove2.me/submissions/53074eb7-b678-4f4f-b0b5-4a1b9f3cd447

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_82.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNormBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_pointPushout`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

theorem chartFiniteFlatNorm_eq_of_free {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FinitePresentation R S] [Module.Flat R S] [Module.Free R S]
    (x : S) : chartFiniteFlatNorm (R := R) x = Algebra.norm R x := by
  apply Module.eq_of_localization_maximal
    (fun (P : Ideal R) _ ↦ Localization.AtPrime P)
    (fun (P : Ideal R) _ ↦ Algebra.linearMap R (Localization.AtPrime P))
  intro P _
  let p : PrimeSpectrum R := ⟨P, inferInstance⟩
  change algebraMap R (Localization.AtPrime p.asIdeal) (chartFiniteFlatNorm x) =
    algebraMap R (Localization.AtPrime p.asIdeal) (Algebra.norm R x)
  rw [chartFiniteFlatNorm_atPrime, chartNormAt]
  exact chartNorm_baseChange (A := Localization.AtPrime p.asIdeal) x

theorem chartFiniteFlatNorm_fibre {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] [Module.FinitePresentation R S] [Module.Flat R S] (x : S) :
    Algebra.norm K (1 ⊗ₜ[R] x : K ⊗[R] S) = algebraMap R K (chartFiniteFlatNorm x) :=
  (chartFiniteFlatNorm_eq_of_free (R := K) (1 ⊗ₜ[R] x : K ⊗[R] S)).symm.trans
    (chartFiniteFlatNorm_baseChange x)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
/-- The norm commutes with reduction to a point -/
theorem _root_.solution {R S B : CommRingCat.{0}} [IsNoetherianRing R]
    {K : Type} [Field K] (f : R ⟶ S) (q : R ⟶ .of K) (r : S ⟶ B)
    (p : CommRingCat.of K ⟶ B) (h : IsPushout f q r p)
    (hfin : f.hom.Finite) (hflat : f.hom.Flat) (x : S) :
    let : Algebra R S := f.hom.toAlgebra
    let : Module.Finite R S := hfin
    let : Module.Flat R S := hflat
    let : Module.FinitePresentation R S := Module.finitePresentation_of_finite _ _
    let : Algebra K B := p.hom.toAlgebra
    q (chartFiniteFlatNorm x) = Algebra.norm K (r x) := by
  algebraize [f.hom, q.hom, r.hom, p.hom, r.hom.comp f.hom]
  have : IsScalarTower R K B := .of_algebraMap_eq' <| congr($(h.1.1).hom)
  have : Algebra.IsPushout R S K B := CommRingCat.isPushout_iff_isPushout.mp h
  have : Algebra.IsPushout R K S B := Algebra.IsPushout.symm inferInstance
  have : Module.Finite R S := hfin
  have : Module.Flat R S := hflat
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite _ _
  let e : K ⊗[R] S ≃ₐ[K] B := Algebra.IsPushout.equiv R K S B
  have he : e (1 ⊗ₜ[R] x) = r x := by
    simp only [e, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  change algebraMap R K (chartFiniteFlatNorm x) = Algebra.norm K (r x)
  exact (chartFiniteFlatNorm_fibre x).symm.trans
    ((Algebra.norm_eq_of_algEquiv e (1 ⊗ₜ[R] x)).symm.trans
      (congrArg (Algebra.norm K) he))

end WeilConjectures.PoincareDuality.TraceFK
end

end
