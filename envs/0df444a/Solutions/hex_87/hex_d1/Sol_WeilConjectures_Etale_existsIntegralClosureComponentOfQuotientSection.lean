-- Prove2me | solution 1 for WeilConjectures.Etale.existsIntegralClosureComponentOfQuotientSection
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:57.862618+00:00
-- url     : https://prove2.me/submissions/6704793d-18ff-4d9e-89ad-16e2d287aa6a

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Definitions.hex_68.hex_c1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponentHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.existsIntegralClosureComponentOfQuotientSection`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.awayMap_bijective_of_mem_span WeilConjectures.Etale.existsGoodLiftOfClopenRange from Definitions.hex_28.hex_36.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponent
open private WeilConjectures.Etale.quotientComponent_existsIntegralClosureAway WeilConjectures.Etale.quotientComponent_range_isClopen WeilConjectures.Etale.quotientComponent_range_preimage from Definitions.hex_68.hex_c1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponentHeavy

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial Set Topology
open scoped TensorProduct

namespace WeilConjectures.Etale
open private awayMap_bijective_of_mem_span existsGoodLiftOfClopenRange from Definitions.hex_28.hex_36.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponent
open private quotientComponent_existsIntegralClosureAway quotientComponent_range_isClopen quotientComponent_range_preimage from Definitions.hex_68.hex_c1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponentHeavy

universe u

variable {A : Type u} [CommRing A]

/-- A section over A/I yields an element of the integral closure splitting off its component -/
theorem _root_.solution
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (I : Ideal A)
    (s : ((A ⧸ I) ⊗[A] B) →ₐ[A ⧸ I] A ⧸ I)
    (_hsurj : Function.Surjective s)
    (e : (A ⧸ I) ⊗[A] B) (he : IsIdempotentElem e)
    (hker : RingHom.ker s.toRingHom = ((A ⧸ I) ⊗[A] B) ∙ e) :
    ∃ g : integralClosure A B,
      Algebra.TensorProduct.includeRight g.1 = 1 - e ∧
      Function.Bijective
        (Localization.awayMap (integralClosure A B).val.toRingHom g) := by
  let C := integralClosure A B
  let J : Ideal C := I.map (algebraMap A C)
  let f : B →ₐ[A] (A ⧸ I) ⊗[A] B := Algebra.TensorProduct.includeRight
  let t : B →ₐ[A] A ⧸ I := (s.restrictScalars A).comp f
  let v : C →ₐ[A] (A ⧸ I) ⊗[A] B := f.comp C.val
  let u : C →ₐ[A] A ⧸ I := t.comp C.val
  have hJv : ∀ x : C, x ∈ J → v x = 0 := by
    intro x hx
    apply (show J ≤ RingHom.ker v.toRingHom by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change (1 ⊗ₜ[A] algebraMap A B a : (A ⧸ I) ⊗[A] B) = 0
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha])
    exact hx
  have hJu : ∀ x : C, x ∈ J → u x = 0 := by
    intro x hx
    apply (show J ≤ RingHom.ker u.toRingHom by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change u (algebraMap A C a) = 0
      rw [u.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    exact hx
  let vbar : (C ⧸ J) →ₐ[A] (A ⧸ I) ⊗[A] B := Ideal.Quotient.liftₐ J v hJv
  let ubar : (C ⧸ J) →ₐ[A] A ⧸ I := Ideal.Quotient.liftₐ J u hJu
  let Good : C → Prop := fun c ↦
    Function.Bijective (Localization.awayMap C.val.toRingHom c)
  obtain ⟨gbar, hgbar, hrange⟩ :=
    PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
      (quotientComponent_range_isClopen I s e he hker)
  have hlocalGood : ∀ P : PrimeSpectrum (A ⧸ I),
      ∃ c : C, ubar (Ideal.Quotient.mk J c) ∉ P.asIdeal ∧ Good c := by
    intro P
    obtain ⟨c, hcP, hciso, _⟩ :=
      quotientComponent_existsIntegralClosureAway I s e he hker P
    refine ⟨c, ?_, hciso⟩
    rw [Ideal.Quotient.liftₐ_apply J u hJu c]
    exact hcP
  obtain ⟨g, hgGood, hqg⟩ := existsGoodLiftOfClopenRange
    (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective ubar.toRingHom Good
    hlocalGood gbar hgbar hrange
  refine ⟨g, ?_, awayMap_bijective_of_mem_span C.val.toRingHom
    {c | Good c} (fun c hc ↦ hc) g hgGood⟩
  have hvgbar : IsIdempotentElem (vbar gbar) := hgbar.map vbar
  have hopen : PrimeSpectrum.basicOpen (vbar gbar) =
      (PrimeSpectrum.basicOpen (1 - e) :
        Set (PrimeSpectrum ((A ⧸ I) ⊗[A] B))) := by
    ext r
    change vbar gbar ∉ r.asIdeal ↔ 1 - e ∉ r.asIdeal
    change PrimeSpectrum.comap vbar.toRingHom r ∈
        (PrimeSpectrum.basicOpen gbar : Set (PrimeSpectrum (C ⧸ J))) ↔
      r ∈ (PrimeSpectrum.basicOpen (1 - e) :
        Set (PrimeSpectrum ((A ⧸ I) ⊗[A] B)))
    rw [← hrange]
    exact Set.ext_iff.mp (quotientComponent_range_preimage I s e he hker) r
  have hve : vbar gbar = 1 - e :=
    PrimeSpectrum.basicOpen_injOn_isIdempotentElem hvgbar he.one_sub
      (SetLike.ext' hopen)
  rw [← hqg] at hve
  rw [show vbar (Ideal.Quotient.mk J g) = v g from
    Ideal.Quotient.liftₐ_apply J v hJv g] at hve
  exact hve

end WeilConjectures.Etale
end

end
