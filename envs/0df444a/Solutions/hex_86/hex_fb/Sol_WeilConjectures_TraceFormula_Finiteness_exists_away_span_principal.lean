-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_span_principal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:40.324697+00:00
-- url     : https://prove2.me/submissions/82eeffce-42e6-4951-95a9-a0518f24b5c6

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_span_principal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] Polynomial.algebra in

/-- Ideals of a polynomial ring are generically principal -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (J : Ideal A[X]) : ∃ (a : A) (_ : a ≠ 0) (g : A[X]), g ∈ J ∧
      ∀ j ∈ J, Polynomial.C a * j ∈ Ideal.span {g} := by
  classical
  let L := FractionRing A
  let M := (nonZeroDivisors A).map (Polynomial.C : A →+* A[X])
  have hloc : IsLocalization M L[X] := Polynomial.isLocalization _ L
  have hM : M ≤ nonZeroDivisors A[X] := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (Polynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero hb))
  have hinj : Function.Injective (algebraMap A[X] L[X]) := IsLocalization.injective L[X] hM
  obtain ⟨g0, hg0⟩ := (Submodule.IsPrincipal.principal (J.map (algebraMap A[X] L[X])))
  have hg0mem : g0 ∈ J.map (algebraMap A[X] L[X]) := hg0 ▸ Submodule.mem_span_singleton_self g0
  obtain ⟨⟨⟨g, hgJ⟩, ⟨m, hm⟩⟩, hgm⟩ := (IsLocalization.mem_map_algebraMap_iff M L[X]).mp hg0mem
  have hu : IsUnit (algebraMap A[X] L[X] m) := IsLocalization.map_units L[X] (⟨m, hm⟩ : M)
  have hspan : J.map (algebraMap A[X] L[X]) = Ideal.span {algebraMap A[X] L[X] g} := by
    rw [hg0]
    change Ideal.span {g0} = _
    simp only at hgm
    rw [← hgm, Ideal.span_singleton_mul_right_unit hu]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  have hk : ∀ j ∈ s, ∃ b : A, b ≠ 0 ∧ Polynomial.C b * j ∈ Ideal.span {g} := fun j hj ↦ by
    have : algebraMap A[X] L[X] j ∈ Ideal.span {algebraMap A[X] L[X] g} :=
      hspan ▸ Ideal.mem_map_of_mem _ (hs ▸ Submodule.subset_span hj)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp this
    obtain ⟨⟨r', ⟨m', hm'⟩⟩, hr'⟩ := IsLocalization.surj M r
    obtain ⟨b, hb, rfl⟩ := hm'
    refine ⟨b, nonZeroDivisors.ne_zero hb, Ideal.mem_span_singleton'.mpr ⟨r', hinj ?_⟩⟩
    simp only at hr'
    rw [map_mul, map_mul, ← hr', ← hr]
    ring
  choose! b hb0 hb using hk
  refine ⟨∏ j ∈ s, b j, Finset.prod_ne_zero_iff.mpr fun j hj ↦ hb0 j hj, g, hgJ, fun j hj ↦ ?_⟩
  rw [← hs] at hj
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b hx
    rw [hc, Polynomial.C_mul, mul_comm (Polynomial.C (b x)), mul_assoc]
    exact Ideal.mul_mem_left _ _ (hb x hx)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

section Q

attribute [local instance] ULift.algebra'

variable {A : Type}
  [CommRing A]
  (i j : Fin 2)
  (B : Type)
  [CommRing B]
  [Algebra A B]

end Q

section BC

attribute [local instance] ULift.algebra'

variable {A : Type}
  [CommRing A]
  (i j : Fin 2)
  (B0 : Type)
  [CommRing B0]
  [Algebra A B0]

variable (B' : Type)
  [CommRing B']

end BC

section ChartXB

attribute [local instance] ULift.algebra'

end ChartXB

section C0Facts

attribute [local instance] ULift.algebra'

end C0Facts

end WeilConjectures.TraceFormula.Finiteness
end

end
