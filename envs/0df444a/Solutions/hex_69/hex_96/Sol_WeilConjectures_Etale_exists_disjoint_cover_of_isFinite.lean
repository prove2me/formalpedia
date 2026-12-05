-- Prove2me | solution 1 for WeilConjectures.Etale.exists_disjoint_cover_of_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:37:04.485103+00:00
-- url     : https://prove2.me/submissions/b4ae3d7a-65ac-439d-9b18-dd177ac6535c

import Mathlib
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_92.hex_26.Def_WeilConjectures_Etale_FinitePushforward
import Theorems.hex_7a.hex_27.Thm_WeilConjectures_Etale_exists_etale_split_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_disjoint_cover_of_isFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]

set_option maxHeartbeats 1600000 in

/-- Pushforward along a finite morphism: refining covers into disjoint pieces -/
theorem _root_.solution (U : X.Etale) (u : U.left)
    (R : Sieve ((smallEtaleBaseChange f).obj U))
    (hR : R ∈ smallEtaleSiteTopology Y ((smallEtaleBaseChange f).obj U)) :
    ∃ (V : X.Etale) (g : V ⟶ U) (v : V.left) (_ : g.left v = u) (n : ℕ) (P : Fin n → Y.Etale)
      (e : ∀ i, P i ⟶ (smallEtaleBaseChange f).obj V),
      (∀ i, R.arrows (e i ≫ (smallEtaleBaseChange f).map g)) ∧
      (∀ i, IsOpenImmersion (e i).left) ∧
      (⋃ i, Set.range (e i).left = Set.univ) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (e i).left) (Set.range (e j).left)) := by

  obtain ⟨A, ιA, _, ⟨a₀, ha₀⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := u) (U := ⊤) trivial
  let V₀ : X.Etale := MorphismProperty.Over.mk ⊤ (ιA ≫ U.hom) inferInstance
  let g₀ : V₀ ⟶ U := MorphismProperty.Over.homMk ιA rfl trivial

  obtain ⟨B, ψ, eY, hψfin, heY⟩ := exists_spec_model f (ιA ≫ U.hom)
  let _ : Algebra A B := ψ.hom.toAlgebra
  have : Module.Finite A B := hψfin

  let p₀ := a₀.asIdeal
  let Ω := SeparableClosure p₀.ResidueField
  let _ : Algebra A Ω := ((algebraMap p₀.ResidueField Ω).comp (algebraMap A _)).toAlgebra
  have hker : RingHom.ker (algebraMap A Ω) = p₀ := by
    ext a
    change (algebraMap p₀.ResidueField Ω) (algebraMap A _ a) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap p₀.ResidueField Ω).injective,
      Ideal.algebraMap_residueField_eq_zero]

  let R₀ : Sieve ((smallEtaleBaseChange f).obj V₀) := R.pullback ((smallEtaleBaseChange f).map g₀)
  have hR₀ : R₀ ∈ smallEtaleSiteTopology Y _ := (smallEtaleSiteTopology Y).pullback_stable _ hR
  have key : ∀ y : ((smallEtaleBaseChange f).obj V₀).left, ∃ (T : Y.Etale)
      (k : T ⟶ (smallEtaleBaseChange f).obj V₀) (t : T.left), R₀.arrows k ∧ k.left t = y := by
    intro y
    have h := hR₀
    change R₀ ∈ Y.smallGrothendieckTopology (P := @Etale) _ at h
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology (S := Y)
      (P := @Etale) (Q := @Etale) le_rfl] at h
    obtain ⟨T, k, t, hk, -, hkt⟩ := (Scheme.mem_toGrothendieck_smallPretopology _ _).1 h y
    exact ⟨T, k, t, hk, hkt⟩
  have hdata : ∀ q : Ideal B, ∃ (C : Type u) (_ : CommRing C) (_ : Algebra B C)
      (_ : Algebra.Etale B C) (Q : Ideal C), q.IsPrime → (Q.IsPrime ∧
        Q.comap (algebraMap B C) = q ∧ ∃ (T : Y.Etale) (k : T ⟶ (smallEtaleBaseChange f).obj V₀)
          (ιC : Spec (.of C) ⟶ T.left), R₀.arrows k ∧ IsOpenImmersion ιC ∧
            ιC ≫ k.left ≫ eY.hom = Spec.map (CommRingCat.ofHom (algebraMap B C))) := by
    intro q
    by_cases hq : q.IsPrime
    · obtain ⟨T, k, t, hk, hkt⟩ := key (eY.inv ⟨q, hq⟩)
      obtain ⟨C, ιC, _, ⟨c, hc⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
        (x := t) (U := ⊤) trivial
      let φs : Spec C ⟶ Spec B := ιC ≫ k.left ≫ eY.hom
      have : Etale φs := inferInstance
      let φ : B ⟶ C := Spec.preimage φs
      have hφ : φ.hom.Etale := by
        rw [← HasRingHomProperty.Spec_iff (P := @Etale), Spec.map_preimage]
        infer_instance
      let _ : Algebra B C := φ.hom.toAlgebra
      have : Algebra.Etale B C := hφ
      refine ⟨C, inferInstance, inferInstance, inferInstance, c.asIdeal, fun _ ↦
        ⟨inferInstance, ?_, T, k, ιC, hk, inferInstance, ?_⟩⟩
      · have hpt : φs c = ⟨q, hq⟩ := by
          change eY.hom (k.left (ιC c)) = _
          rw [hc, hkt, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
        have : (Spec.map φ) c = ⟨q, hq⟩ := by rw [Spec.map_preimage]; exact hpt
        have := congrArg PrimeSpectrum.asIdeal this
        exact this
      · change φs = Spec.map φ
        rw [Spec.map_preimage]
    · exact ⟨B, inferInstance, inferInstance, inferInstance, ⊥, fun h ↦ absurd h hq⟩
  choose C instR instA instE Q hQ using hdata

  let _ : ∀ q, Algebra A (C q) := fun q ↦ ((algebraMap B (C q)).comp (algebraMap A B)).toAlgebra
  have : ∀ q, IsScalarTower A B (C q) := fun q ↦ IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  obtain ⟨A', _, _, _, φ, n, qs, h, σ, hqs, hσ, hdisj, hspan, -⟩ :=
    exists_etale_split_unit (A := A) (B := B) (Ω := Ω) C Q
      (fun q hq _ ↦ ⟨(hQ q hq).1, (hQ q hq).2.1⟩)

  let πA' : Spec (.of A') ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A A'))
  have : Etale πA' := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.2 inferInstance)
  have : Etale (ιA ≫ U.hom) := inferInstance
  have hVet : Etale (πA' ≫ V₀.hom) := inferInstanceAs (Etale (πA' ≫ ιA ≫ U.hom))
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (πA' ≫ V₀.hom) hVet
  let g' : V ⟶ V₀ := MorphismProperty.Over.homMk πA' rfl trivial
  let v : Spec (.of A') := ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩
  have hv : πA' v = a₀ := by
    apply PrimeSpectrum.ext
    change (RingHom.ker φ.toRingHom).comap (algebraMap A A') = p₀
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change φ (algebraMap A A' a) = 0 ↔ a ∈ p₀
    rw [φ.commutes, ← RingHom.mem_ker, hker]

  let B'' := A' ⊗[A] B
  let iL : Spec (.of B'') ⟶ Spec (.of A') := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : A' →+* B''))
  let iR : Spec (.of B'') ⟶ Spec B := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : (B : Type u) →+* B''))
  have sq₁ := isPullback_tensor A A' B
  have hψ' : Spec.map ψ = eY.inv ≫ pullback.fst (ιA ≫ U.hom) f := by
    rw [← heY, Iso.inv_hom_id_assoc]
  have sq₂ : IsPullback iL (iR ≫ eY.inv) πA' (pullback.fst (ιA ≫ U.hom) f) := by
    refine (sq₁.of_iso (Iso.refl _) eY.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_).flip
    · simp [iR]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      exact hψ'
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  have sq := sq₂.paste_vert (IsPullback.of_hasPullback (ιA ≫ U.hom) f)
  let eV : Spec (.of B'') ≅ pullback V.hom f := sq.isoPullback
  have heVfst : eV.hom ≫ pullback.fst V.hom f = iL := sq.isoPullback_hom_fst
  have heVsnd : eV.hom ≫ pullback.snd V.hom f =
      (iR ≫ eY.inv) ≫ pullback.snd (ιA ≫ U.hom) f := sq.isoPullback_hom_snd
  have hg'e : eV.hom ≫ ((smallEtaleBaseChange f).map g').left = iR ≫ eY.inv := by
    apply pullback.hom_ext
    · change eV.hom ≫ pullback.lift (pullback.fst V.hom f ≫ g'.left) (pullback.snd V.hom f) _ ≫
        pullback.fst _ _ = _
      rw [pullback.lift_fst, ← Category.assoc, heVfst]
      exact sq₂.w
    · change eV.hom ≫ pullback.lift (pullback.fst V.hom f ≫ g'.left) (pullback.snd V.hom f) _ ≫
        pullback.snd _ _ = _
      rw [pullback.lift_snd, heVsnd]
      rfl

  let loc : ∀ i, Spec (.of (Localization.Away (h i))) ⟶ Spec (.of B'') := fun i ↦
    Spec.map (CommRingCat.ofHom (algebraMap B'' (Localization.Away (h i))))
  have hloc : ∀ i, IsOpenImmersion (loc i) := fun i ↦ inferInstance
  have hPet : ∀ i, Etale (loc i ≫ eV.hom ≫ pullback.snd V.hom f) := fun i ↦ inferInstance
  let Pi : Fin n → Y.Etale := fun i ↦
    MorphismProperty.Over.mk ⊤ (loc i ≫ eV.hom ≫ pullback.snd V.hom f) (hPet i)
  let e : ∀ i, Pi i ⟶ (smallEtaleBaseChange f).obj V := fun i ↦
    MorphismProperty.Over.homMk (loc i ≫ eV.hom) (by
      rw [smallEtaleBaseChange_obj_hom, Category.assoc]; rfl) trivial
  have hlocpt : ∀ i (z : Spec (.of B'')), z ∈ Set.range (loc i) ↔ h i ∉ z.asIdeal := by
    intro i z
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap B'' (Localization.Away (h i)))) ↔ _
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (h i)) (h i)]
    rfl
  refine ⟨V, g' ≫ g₀, v, ?_, n, Pi, e, ?_, ?_, ?_, ?_⟩
  · change ιA (πA' v) = u
    rw [hv, ha₀]
  · intro i
    obtain ⟨T, k, ιC, hk, _, hιC⟩ := (hQ (qs i) (hqs i)).2.2
    have hkey' : ((Spec.map (CommRingCat.ofHom (σ i)) ≫ ιC) ≫ k.left) ≫ eY.hom =
        ((loc i ≫ eV.hom) ≫ ((smallEtaleBaseChange f).map g').left) ≫ eY.hom := by
      simp only [Category.assoc]
      rw [hιC, reassoc_of% hg'e]
      have hiR : (iR ≫ eY.inv) ≫ eY.hom = iR := by simp
      erw [hiR]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      exact RingHom.congr_fun (hσ i) x
    have hkey := (cancel_mono eY.hom).1 hkey'
    let m : Pi i ⟶ T := MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (σ i)) ≫ ιC)
      (by
        have hT : T.hom = k.left ≫ ((smallEtaleBaseChange f).obj V₀).hom :=
          (MorphismProperty.Over.w k).symm
        have h1 := congrArg (· ≫ ((smallEtaleBaseChange f).obj V₀).hom) hkey
        rw [hT, ← Category.assoc]
        refine h1.trans ?_
        rw [Category.assoc]
        erw [MorphismProperty.Over.w ((smallEtaleBaseChange f).map g')]
        rfl) trivial
    have hme : e i ≫ (smallEtaleBaseChange f).map g' = m ≫ k := by
      apply MorphismProperty.Over.Hom.ext
      exact hkey.symm
    have : e i ≫ (smallEtaleBaseChange f).map (g' ≫ g₀) =
        (m ≫ k) ≫ (smallEtaleBaseChange f).map g₀ := by
      rw [Functor.map_comp, ← Category.assoc, hme]
    rw [this]
    exact R.downward_closed hk m
  · intro i
    change IsOpenImmersion (loc i ≫ eV.hom)
    infer_instance
  · ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    have hspan' : ¬ (Ideal.span (Set.range h) ≤ (eV.inv z).asIdeal) := by
      rw [hspan, top_le_iff]
      exact (eV.inv z).isPrime.ne_top
    rw [Ideal.span_le, Set.not_subset] at hspan'
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hspan'
    obtain ⟨w, hw⟩ := (hlocpt i (eV.inv z)).2 hi
    refine ⟨i, w, ?_⟩
    change eV.hom (loc i w) = z
    rw [hw, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨w₁, rfl⟩ ⟨w₂, hw⟩
    have h12 : loc j w₂ = loc i w₁ := eV.hom.isOpenEmbedding.injective hw
    have hi := (hlocpt i (loc i w₁)).1 ⟨w₁, rfl⟩
    have hj := (hlocpt j (loc i w₁)).1 ⟨w₂, h12⟩
    exact (loc i w₁).isPrime.mul_notMem hi hj (by rw [hdisj i j hij]; exact Ideal.zero_mem _)

end WeilConjectures.Etale
end

end
