-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.geometryQfOpen_exists_flat_quasiFinite_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:24.696728+00:00
-- url     : https://prove2.me/submissions/76ff16bb-4177-4ee1-a64d-50114c123248

import Mathlib
import Definitions.hex_c6.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKChartFlatOpenPrincipal
import Theorems.hex_4f.hex_55.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_finiteChartModel
import Theorems.hex_38.hex_22.Thm_WeilConjectures_P1Proper_flat_away_of_forall_flat_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.geometryQfOpen_exists_flat_quasiFinite_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

universe u

theorem chartFlatOpen_exists_flat_away
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B]
    (q : PrimeSpectrum B) (hq : Module.Flat A (Localization.AtPrime q.asIdeal)) :
    ∃ s : B, s ∉ q.asIdeal ∧
      (∀ Q : PrimeSpectrum B, s ∉ Q.asIdeal →
        Module.Flat A (Localization.AtPrime Q.asIdeal)) ∧
      Module.Flat A (Localization.Away s) := by
  obtain ⟨s, hqs, hs⟩ := chartFlatOpen_exists_principal q hq
  exact ⟨s, hqs, hs,
    WeilConjectures.P1Proper.flat_away_of_forall_flat_localization s hs⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

theorem geometryQfOpen_exists_quasiFinite_away
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (q : PrimeSpectrum B) [Algebra.QuasiFiniteAt A q.asIdeal] :
    ∃ r : B, r ∉ q.asIdeal ∧ Algebra.QuasiFinite A (Localization.Away r) := by
  obtain ⟨r, hr, c, hc⟩ := exists_finiteChartModel (R := A) q
  letI : IsFinite c.p := hc
  have hjp : LocallyQuasiFinite (c.j ≫ c.p) := inferInstance
  have hg : LocallyQuasiFinite
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))) := by
    have h := c.fac ▸ hjp
    rw [← Spec.map_comp] at h
    have he : (CommRingCat.ofHom (algebraMap A B)) ≫
        (CommRingCat.ofHom (algebraMap B (Localization.Away r))) =
        CommRingCat.ofHom (algebraMap A (Localization.Away r)) := by
      apply CommRingCat.hom_ext
      exact (IsScalarTower.algebraMap_eq A B (Localization.Away r)).symm
    simpa only [he] using h
  refine ⟨r, hr, ?_⟩
  exact RingHom.quasiFinite_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mp hg)

theorem geometryQfOpen_flat_quasiFinite_product
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (s r : B) (hs : Module.Flat A (Localization.Away s))
    (hr : Algebra.QuasiFinite A (Localization.Away r)) :
    Module.Flat A (Localization.Away (s * r)) ∧
      Algebra.QuasiFinite A (Localization.Away (s * r)) := by
  let Cs := Localization.Away (algebraMap B (Localization.Away s) r)
  let Cr := Localization.Away (algebraMap B (Localization.Away r) s)
  letI : Module.Flat A (Localization.Away s) := hs
  letI : Algebra.QuasiFinite A (Localization.Away r) := hr
  haveI : IsScalarTower A B Cs :=
    IsScalarTower.to₁₂₄ A B (Localization.Away s) Cs
  haveI : IsScalarTower A B Cr :=
    IsScalarTower.to₁₂₄ A B (Localization.Away r) Cr
  haveI : IsLocalization.Away (s * r) Cs :=
    IsLocalization.Away.mul' (Localization.Away s) Cs s r
  haveI : IsLocalization.Away (s * r) Cr :=
    IsLocalization.Away.mul (Localization.Away r) Cr r s
  letI : Module.Flat A Cs := inferInstance
  letI : Algebra.QuasiFinite A Cr := inferInstance
  let eS : Cs ≃ₐ[A] Localization.Away (s * r) :=
    (IsLocalization.algEquiv (Submonoid.powers (s * r)) Cs
      (Localization.Away (s * r))).restrictScalars A
  let eR : Cr ≃ₐ[A] Localization.Away (s * r) :=
    (IsLocalization.algEquiv (Submonoid.powers (s * r)) Cr
      (Localization.Away (s * r))).restrictScalars A
  exact ⟨Module.Flat.of_linearEquiv eS.symm.toLinearEquiv,
    (Algebra.QuasiFinite.iff_of_algEquiv eR).mp inferInstance⟩

/-- Flat quasi-finite neighbourhoods -/
theorem _root_.solution
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B]
    (q : PrimeSpectrum B) (hflat : Module.Flat A (Localization.AtPrime q.asIdeal))
    [Algebra.QuasiFiniteAt A q.asIdeal] :
    ∃ u : B, u ∉ q.asIdeal ∧ Module.Flat A (Localization.Away u) ∧
      Algebra.QuasiFinite A (Localization.Away u) := by
  obtain ⟨s, hs, _, hsf⟩ := chartFlatOpen_exists_flat_away q hflat
  obtain ⟨r, hr, hrq⟩ := geometryQfOpen_exists_quasiFinite_away (A := A) q
  obtain ⟨hf, hqf⟩ := geometryQfOpen_flat_quasiFinite_product s r hsf hrq
  refine ⟨s * r, ?_, hf, hqf⟩
  intro h
  rcases q.isPrime.mem_or_mem h with h | h
  · exact hs h
  · exact hr h

end WeilConjectures.PoincareDuality.TraceFK
end

end
