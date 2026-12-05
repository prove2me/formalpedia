-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_generic_stratum_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:38.648537+00:00
-- url     : https://prove2.me/submissions/414c53a6-0f7d-4e7f-bfdd-2b15c4f9fa83

import Mathlib
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_generic_stratum_pushforward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false in

/-- The generic stratum step for a finite pushforward -/
theorem _root_.solution (hgen : GenericPushforwardLcc.{u})
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    GenericStratumStep ((smallEtalePushforward π).obj G) := by
  intro Z hZ

  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let ιZ : I.subscheme ⟶ X := I.subschemeι
  have hrange : Set.range ιZ = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian ιZ
  obtain ⟨x, hx⟩ := hZ
  rw [← hrange] at hx
  obtain ⟨z, rfl⟩ := hx

  let 𝒱 := I.subscheme.affineOpenCover
  let i := 𝒱.idx z
  obtain ⟨a, ha⟩ := 𝒱.covers z
  have : IsLocallyNoetherian (Spec (𝒱.X i)) := isLocallyNoetherian_of_isOpenImmersion (𝒱.f i)
  have : IsNoetherianRing (𝒱.X i) := isLocallyNoetherian_Spec.mp inferInstance
  let R : CommRingCat.{u} := 𝒱.X i
  let N := nilradical R
  let R' : CommRingCat.{u} := .of (R ⧸ N)
  have : IsReduced R' := (Ideal.isRadical_iff_quotient_reduced N).mp (Ideal.radical_isRadical ⊥)
  have : IsNoetherianRing R' := Ideal.Quotient.isNoetherianRing N
  let q : Spec R' ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk N))
  have hqa : a ∈ Set.range q := by
    change a ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk N))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_nilradical]
    trivial
  obtain ⟨a', -⟩ := hqa
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := a'.asIdeal))
  have : p.IsPrime := hp.1.1

  let g : Spec R' ⟶ X := q ≫ 𝒱.f i ≫ ιZ
  have hGg : IsConstructibleTorsion ((smallEtalePullback (pullback.fst π g)).obj G) :=
    isConstructibleTorsion_pullback _ hG
  obtain ⟨T, t, ht, hpt, hlcc⟩ := hgen R' p hp (pullback.snd π g) _ hGg
  have hbc := (isFiniteLocallyConstant_iso
    ((smallEtalePullback t).mapIso ((bcIso (IsPullback.of_hasPullback π g)).app G))).mpr hlcc
  refine ⟨T, t ≫ g, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact (isFiniteLocallyConstant_iso ((smallEtalePullbackComp t g).app _)).mpr hbc
  · obtain ⟨w, -⟩ := hpt
    exact ⟨(t ≫ g) w, w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    rw [← hrange]
    exact ⟨(t ≫ q ≫ 𝒱.f i) w, by simp [g, ιZ]⟩
  · let O := Set.range (t ≫ q ≫ 𝒱.f i)
    have hO : IsOpen O := by
      have h1 : Set.range (t ≫ q ≫ 𝒱.f i) = (𝒱.f i) '' (q '' Set.range t) := by
        ext y
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
          exact ⟨w, rfl⟩
      change IsOpen (Set.range (t ≫ q ≫ 𝒱.f i))
      rw [h1]
      exact (𝒱.f i).isOpenEmbedding.isOpenMap _
        (isOpen_image_specQuotNil R t.isOpenEmbedding.isOpen_range)
    have e : (Z : Set X) \ Set.range (t ≫ g) = ιZ '' Oᶜ := by
      ext y
      constructor
      · rintro ⟨hyZ, hyt⟩
        rw [← hrange] at hyZ
        obtain ⟨y', rfl⟩ := hyZ
        refine ⟨y', fun hy' ↦ hyt ?_, rfl⟩
        obtain ⟨w, hw⟩ := hy'
        exact ⟨w, by simp only [g, Scheme.Hom.comp_apply] at hw ⊢; rw [hw]⟩
      · rintro ⟨y', hy', rfl⟩
        refine ⟨by rw [← hrange]; exact ⟨y', rfl⟩, ?_⟩
        rintro ⟨w, hw⟩
        apply hy'
        refine ⟨w, ιZ.isClosedEmbedding.injective ?_⟩
        simp only [g, Scheme.Hom.comp_apply] at hw ⊢
        exact hw
    rw [e]
    exact ιZ.isClosedEmbedding.isClosedMap _ hO.isClosed_compl

end WeilConjectures.TraceFormula.Finiteness
end

end
