-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_etale_quotient_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:48.165974+00:00
-- url     : https://prove2.me/submissions/e920bc82-8fdb-4a0e-b427-0d94a84c954f

import Mathlib
import Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_etale_quotient_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section ChartG1

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG1

section EtaleQuot

attribute [local instance] Polynomial.algebra

variable {R' K' N : Type} [CommRing R'] [IsDomain R'] [IsNoetherianRing R'] [Field K']
  [Algebra R' K'] [IsFractionRing R' K'] [CommRing N] [Algebra R'[X] N] [Algebra R' N]
  [IsScalarTower R' R'[X] N] [Algebra.FiniteType R' N]

/-- Étale localizations of the boundary over the generic point -/
theorem _root_.solution (g : R'[X])
    (het : Algebra.FormallyEtale K' ((K'[X] ⊗[R'[X]] N) ⧸ genBoundary K' g))
    (J : Ideal N) (hJ0 : J = (Ideal.span {algebraMap R'[X] N g}).radical)
    (y : Ideal (N ⧸ J)) [y.IsPrime] (hy : y.comap (algebraMap R' (N ⧸ J)) = ⊥) :
    ∃ r ∉ y, Algebra.Etale R' (Localization.Away r) := by
  letI : Algebra N (K'[X] ⊗[R'[X]] N) := Algebra.TensorProduct.rightAlgebra
  let M := (nonZeroDivisors R').map (Polynomial.C : R' →+* R'[X])
  have : IsLocalization M K'[X] := Polynomial.isLocalization _ K'
  have : IsLocalization (Algebra.algebraMapSubmonoid N M) (K'[X] ⊗[R'[X]] N) :=
    IsLocalization.tensorRight (S := N) K'[X] M
  have : IsScalarTower R' N (K'[X] ⊗[R'[X]] N) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap R' K'[X] x ⊗ₜ (1 : N) = (1 : K'[X]) ⊗ₜ algebraMap R' N x
      rw [IsScalarTower.algebraMap_apply R' R'[X] N, IsScalarTower.algebraMap_apply R' R'[X] K'[X],
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (algebraMap R' R'[X] x),
        TensorProduct.smul_tmul]
  have hJ : J.map (algebraMap N (K'[X] ⊗[R'[X]] N)) = genBoundary K' g := by
    rw [hJ0, IsLocalization.map_radical (Algebra.algebraMapSubmonoid N M), Ideal.map_span,
      Set.image_singleton]
    rfl
  let S0 := (K'[X] ⊗[R'[X]] N) ⧸ J.map (algebraMap N (K'[X] ⊗[R'[X]] N))
  rw [← hJ] at het
  have : IsScalarTower R' (N ⧸ J) S0 := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change Ideal.Quotient.mk _ (algebraMap R' (K'[X] ⊗[R'[X]] N) x) =
      Ideal.Quotient.mk _ (algebraMap N (K'[X] ⊗[R'[X]] N) (algebraMap R' N x))
    rw [IsScalarTower.algebraMap_apply R' N (K'[X] ⊗[R'[X]] N)]
  have : IsScalarTower R' K' S0 := IsScalarTower.of_algebraMap_eq (R := R') (S := K') (A := S0)
      fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R' (K'[X] ⊗[R'[X]] N) S0,
      IsScalarTower.algebraMap_apply R' K' (K'[X] ⊗[R'[X]] N),
      ← IsScalarTower.algebraMap_apply K' (K'[X] ⊗[R'[X]] N) S0]
  have hdisj : Disjoint ((Algebra.algebraMapSubmonoid (N ⧸ J) (Algebra.algebraMapSubmonoid N M) :
      Submonoid _) : Set (N ⧸ J)) y := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩ hmem
    have : b ∈ y.comap (algebraMap R' (N ⧸ J)) := by
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R' N (N ⧸ J),
        IsScalarTower.algebraMap_apply R' R'[X] N]
      exact hmem
    rw [hy, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hb this
  have := isEtaleAt_of_formallyEtale_localization (R' := R') (K' := K') (S := S0)
    (Algebra.algebraMapSubmonoid (N ⧸ J) (Algebra.algebraMapSubmonoid N M)) y hdisj
  have : Algebra.FiniteType R' (N ⧸ J) := Algebra.FiniteType.trans (S := N) inferInstance
    inferInstance
  have : Algebra.FinitePresentation R' (N ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.exists_etale_of_isEtaleAt y

end EtaleQuot

section ChartG2

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

variable (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG2

section GenEtale

variable (B0 : Type)
  [CommRing B0]
  [IsDomain B0]
  (C0 : Type)
  [CommRing C0]
  [Algebra B0[X] C0]

end GenEtale

section FinalChart

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U']

end FinalChart

end WeilConjectures.TraceFormula.Finiteness
end

end
