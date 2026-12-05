-- Prove2me | solution 1 for WeilConjectures.Etale.FormalCoverTrivializations.formal_power_trivialization_unique_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:52:58.177101+00:00
-- url     : https://prove2.me/submissions/136a6ccb-6ee4-4279-94ca-962b254ca988

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Theorems.hex_42.hex_36.Thm_AlgebraicGeometry_etaleScheme_thickening_equivalence_functor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.FormalCoverTrivializations.formal_power_trivialization_unique_lifts`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiniteFields.Etale
namespace WeilConjectures.Etale.FormalCoverTrivializations

variable {A : Type u} [hA : CommRing A]

lemma levelTransition_quotient (U : (Spec (.of (PowerSeries A))).Opens)
    {m n : ℕ} (h : m ≤ n) :
    levelTransition U h ≫ levelQuotientProjection U n =
      levelQuotientProjection U m ≫ Spec.map (CommRingCat.ofHom (powerProjection A h)) :=
  pullback.lift_snd _ _ _

lemma levelTransition_square (U : (Spec (.of (PowerSeries A))).Opens)
    {m n : ℕ} (h : m ≤ n) :
    IsPullback (levelTransition U h) (levelQuotientProjection U m)
      (levelQuotientProjection U n) (Spec.map (CommRingCat.ofHom (powerProjection A h))) := by
  have outer : IsPullback (levelTransition U h ≫ levelInclusion U n)
      (levelQuotientProjection U m) U.ι
      (Spec.map (CommRingCat.ofHom (powerProjection A h)) ≫ quotientInclusion (A := A) n) := by
    rw [levelTransition_inclusion, quotientInclusion_projection]
    exact IsPullback.of_hasPullback _ _
  exact outer.of_right (levelTransition_quotient U h) (IsPullback.of_hasPullback _ _)

section Completion
variable {R S : Type u}
  [hR : CommRing R]
  [hS : CommRing S]
  [hRS : Algebra R S]
  {U : (Spec (.of R)).Opens}

end Completion

end WeilConjectures.Etale.FormalCoverTrivializations
end

end

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped Polynomial
namespace WeilConjectures.Etale.FormalCoverTrivializations

private theorem initial_quotient_surjective
    (A : Type u) [hA : CommRing A] (m : ℕ) :
    Surjective (Spec.map (CommRingCat.ofHom (powerProjection A (Nat.zero_le m)))) := by
  constructor
  change Function.Surjective (PrimeSpectrum.comap (powerProjection A (Nat.zero_le m)))
  rw [← Set.range_eq_univ,
    range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective _)]
  apply Set.eq_univ_of_forall
  intro p
  change RingHom.ker (powerProjection A (Nat.zero_le m)) ≤ p.asIdeal
  intro z hz
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hs : s ∈ Ideal.span {(PowerSeries.X : PowerSeries A)} := by
    change Ideal.Quotient.mk (powerIdeal A 0) s = 0 at hz
    have hs := Ideal.Quotient.eq_zero_iff_mem.mp hz
    simpa only [powerIdeal, Nat.zero_add, pow_one] using hs
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hs
  have ht : Ideal.Quotient.mk (powerIdeal A m) (PowerSeries.X : PowerSeries A) ∈
      p.asIdeal := by
    apply p.isPrime.mem_of_pow_mem (m + 1)
    have ht : (Ideal.Quotient.mk (powerIdeal A m) (PowerSeries.X : PowerSeries A)) ^
        (m + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [ht]
    exact p.asIdeal.zero_mem
  rw [ha, map_mul]
  exact p.asIdeal.mul_mem_right _ ht

private theorem initial_level_thickening
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (m : ℕ) :
    IsClosedImmersion (levelTransition U (Nat.zero_le m)) ∧
      Surjective (levelTransition U (Nat.zero_le m)) := by
  have hc := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (powerProjection A (Nat.zero_le m)))
    (Ideal.Quotient.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (PowerSeries.X : PowerSeries A) (Nat.add_le_add_right (Nat.zero_le m) 1))))
  have hs := initial_quotient_surjective A m
  exact ⟨MorphismProperty.of_isPullback (levelTransition_square U (Nat.zero_le m)).flip hc,
    MorphismProperty.of_isPullback (levelTransition_square U (Nat.zero_le m)).flip hs⟩

private def initial_restriction_fully_faithful
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (m : ℕ) :
    (smallEtaleBaseChange (levelTransition U (Nat.zero_le m))).FullyFaithful := by
  obtain ⟨hc, hs⟩ := initial_level_thickening A U m
  letI initialClosed : IsClosedImmersion (levelTransition U (Nat.zero_le m)) := hc
  letI initialSurjective : Surjective (levelTransition U (Nat.zero_le m)) := hs
  let e := etaleScheme_thickening_equivalence (levelTransition U (Nat.zero_le m))
  have hF : e.functor.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful e.functor
  have hf : e.functor = smallEtaleBaseChange (levelTransition U (Nat.zero_le m)) :=
    etaleScheme_thickening_equivalence_functor (levelTransition U (Nat.zero_le m))
  rw [hf] at hF
  exact hF

private theorem iso_lift_unique
    {C D : Type u} [hC : Category C] [hD : Category D]
    (F : C ⥤ D) (hF : F.FullyFaithful) {a b : C} {a0 b0 : D}
    (c : a0 ≅ F.obj a) (d : F.obj b ≅ b0) (e0 : a0 ≅ b0) :
    ∃! e : a ≅ b, c ≪≫ F.mapIso e ≪≫ d = e0 := by
  obtain ⟨e, he⟩ := hF.isoEquiv.surjective (c.symm ≪≫ e0 ≪≫ d.symm)
  change F.mapIso e = c.symm ≪≫ e0 ≪≫ d.symm at he
  refine ⟨e, ?_, ?_⟩
  · show c ≪≫ F.mapIso e ≪≫ d = e0
    rw [he]
    simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id,
      Iso.trans_refl]
  · intro e1 he1
    apply hF.isoEquiv.injective
    change F.mapIso e1 = F.mapIso e
    calc
      F.mapIso e1 = c.symm ≪≫ (c ≪≫ F.mapIso e1 ≪≫ d) ≪≫ d.symm := by
        simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id,
          Iso.trans_refl]
      _ = c.symm ≪≫ e0 ≪≫ d.symm := by rw [he1]
      _ = F.mapIso e := he.symm

private theorem powerProjection_identity
    (A : Type u) [hA : CommRing A] (m : ℕ) :
    powerProjection A (Nat.le_refl m) = RingHom.id (powerQuotient A m) := by
  ext z
  simp [powerProjection]

private theorem powerProjection_composition
    (A : Type u) [hA : CommRing A] {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    (powerProjection A hlm).comp (powerProjection A hmn) =
      powerProjection A (hlm.trans hmn) := by
  ext z
  simp [powerProjection]

private theorem levelTransition_identity
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (m : ℕ) :
    levelTransition U (Nat.le_refl m) = 𝟙 (level U m) := by
  have hq : Spec.map (CommRingCat.ofHom (powerProjection A (Nat.le_refl m))) =
      𝟙 (Spec (.of (powerQuotient A m))) := by
    rw [powerProjection_identity]
    exact Spec.map_id _
  apply pullback.hom_ext
  · exact (levelTransition_inclusion U _).trans (CategoryTheory.Category.id_comp _).symm
  · exact (levelTransition_quotient U _).trans (by
      rw [hq, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp])

private theorem levelTransition_composition
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens)
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    levelTransition U hlm ≫ levelTransition U hmn =
      levelTransition U (hlm.trans hmn) := by
  have hq : Spec.map (CommRingCat.ofHom (powerProjection A hlm)) ≫
      Spec.map (CommRingCat.ofHom (powerProjection A hmn)) =
      Spec.map (CommRingCat.ofHom (powerProjection A (hlm.trans hmn))) := by
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact RingHom.congr_fun (powerProjection_composition A hlm hmn) z
  apply pullback.hom_ext
  · erw [CategoryTheory.Category.assoc, levelTransition_inclusion, levelTransition_inclusion,
      levelTransition_inclusion]
  · have h1 := levelTransition_quotient U hlm
    have h2 := levelTransition_quotient U hmn
    have h3 := levelTransition_quotient U (hlm.trans hmn)
    calc (levelTransition U hlm ≫ levelTransition U hmn) ≫ levelQuotientProjection U n
        = levelTransition U hlm ≫ (levelTransition U hmn ≫ levelQuotientProjection U n) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (levelTransition U hlm ≫ levelQuotientProjection U m) ≫
          Spec.map (CommRingCat.ofHom (powerProjection A hmn)) := by
          rw [h2, CategoryTheory.Category.assoc]
      _ = levelQuotientProjection U l ≫ (Spec.map (CommRingCat.ofHom (powerProjection A hlm)) ≫
          Spec.map (CommRingCat.ofHom (powerProjection A hmn))) := by
          rw [h1, CategoryTheory.Category.assoc]
      _ = levelTransition U (hlm.trans hmn) ≫ levelQuotientProjection U n := by
          rw [hq, h3]

private def levelCoverMap
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    {m n : ℕ} (h : m ≤ n) :
    (levelObject U E m).left ⟶ (levelObject U E n).left :=
  pullback.lift (pullback.fst E.hom (levelInclusion U m))
    ((levelObject U E m).hom ≫ levelTransition U h)
    (by rw [CategoryTheory.Category.assoc, levelTransition_inclusion]; exact pullback.condition)

private theorem levelCoverMap_fst
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    {m n : ℕ} (h : m ≤ n) :
    levelCoverMap A U E h ≫ pullback.fst E.hom (levelInclusion U n) =
      pullback.fst E.hom (levelInclusion U m) :=
  pullback.lift_fst _ _ _

private theorem levelCoverMap_snd
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    {m n : ℕ} (h : m ≤ n) :
    levelCoverMap A U E h ≫ (levelObject U E n).hom =
      (levelObject U E m).hom ≫ levelTransition U h :=
  pullback.lift_snd _ _ _

private theorem levelCoverMap_identity
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale) (m : ℕ) :
    levelCoverMap A U E (Nat.le_refl m) = 𝟙 (levelObject U E m).left := by
  apply pullback.hom_ext
  · erw [levelCoverMap_fst, CategoryTheory.Category.id_comp]
  · erw [levelCoverMap_snd, levelTransition_identity A U m,
      CategoryTheory.Category.comp_id]

private theorem levelCoverMap_composition
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    levelCoverMap A U E hlm ≫ levelCoverMap A U E hmn =
      levelCoverMap A U E (hlm.trans hmn) := by
  apply pullback.hom_ext
  · erw [CategoryTheory.Category.assoc, levelCoverMap_fst, levelCoverMap_fst, levelCoverMap_fst]
  · erw [CategoryTheory.Category.assoc, levelCoverMap_snd, ← CategoryTheory.Category.assoc,
      levelCoverMap_snd, CategoryTheory.Category.assoc, levelTransition_composition A U hlm hmn,
      levelCoverMap_snd]

private theorem splitMap_identity (T : Scheme.{u}) (r : ℕ) :
    splitMap (𝟙 T) r = 𝟙 (splitScheme T r) := by
  apply Sigma.hom_ext
  intro i
  simp only [splitMap, Sigma.ι_desc, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

private theorem splitMap_composition {T S R : Scheme.{u}}
    (f : T ⟶ S) (g : S ⟶ R) (r : ℕ) :
    splitMap f r ≫ splitMap g r = splitMap (f ≫ g) r := by
  apply Sigma.hom_ext
  intro i
  simp only [splitMap, Sigma.ι_desc_assoc, Sigma.ι_desc, CategoryTheory.Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem etale_baseChange_map_fst
    {T S : Scheme.{u}} (f : T ⟶ S) {E F : S.Etale} (v : E ⟶ F) :
    ((smallEtaleBaseChange f).map v).left ≫ pullback.fst F.hom f =
      pullback.fst E.hom f ≫ v.left := by
  change ((MorphismProperty.Over.pullback @Etale ⊤ f).map v).left ≫ _ = _
  rw [MorphismProperty.Over.pullback_map_left]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency.types false in

private theorem splitBaseChangeIso_postcomp
    {T S : Scheme.{u}} (f : T ⟶ S) (r : ℕ) :
    (splitBaseChangeIso f r).hom.left ≫ splitMap f r =
      pullback.fst (splitProjection S r) f := by
  change (splitSquare f r).isoPullback.inv ≫ splitMap f r = _
  exact (splitSquare f r).isoPullback_inv_fst

set_option backward.isDefEq.respectTransparency.types false in

private theorem etale_pullbackComp_fst
    {T S R : Scheme.{u}} (f : T ⟶ S) (g : S ⟶ R)
    (fg : T ⟶ R) (hfg : fg = f ≫ g) (E : R.Etale) :
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      f g (fg := fg) (hfg := hfg)).hom.app E).left ≫
        pullback.fst (pullback.snd E.hom g) f =
      pullback.lift (pullback.fst E.hom fg) (pullback.snd E.hom fg ≫ f)
        (by rw [Category.assoc, ← hfg]; exact pullback.condition) := by
  subst fg
  have hw : ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      f g).hom.app E).left ≫ pullback.snd (pullback.snd E.hom g) f =
        pullback.snd E.hom (f ≫ g) :=
    MorphismProperty.Over.w ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      f g).hom.app E)
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans
      ((MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) f g E).trans
        (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun x => _ ≫ x) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun x => x ≫ f) hw).trans (pullback.lift_snd _ _ _).symm)))

set_option backward.isDefEq.respectTransparency.types false in

private theorem levelObjectComparison_postcomp
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    {m n : ℕ} (h : m ≤ n) :
    (levelObjectComparison U E h).hom.left ≫
        pullback.fst (levelObject U E n).hom (levelTransition U h) =
      levelCoverMap A U E h := by
  exact etale_pullbackComp_fst (levelTransition U h) (levelInclusion U n)
    (levelInclusion U m) (levelTransition_inclusion U h).symm E

set_option backward.isDefEq.respectTransparency.types false in

private theorem restrictTrivialization_postcomp
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) {m n : ℕ} (h : m ≤ n) (e : Trivialization U E r n) :
    (restrictTrivialization U E r h e).hom.left ≫ splitMap (levelTransition U h) r =
      levelCoverMap A U E h ≫ e.hom.left := by
  change ((levelObjectComparison U E h).hom.left ≫
      ((smallEtaleBaseChange (levelTransition U h)).map e.hom).left ≫
        (splitBaseChangeIso (levelTransition U h) r).hom.left) ≫
      splitMap (levelTransition U h) r = _
  have h2 : ((smallEtaleBaseChange (levelTransition U h)).map e.hom).left ≫
      pullback.fst (splitProjection (level U n) r) (levelTransition U h) =
        pullback.fst (levelObject U E n).hom (levelTransition U h) ≫ e.hom.left :=
    etale_baseChange_map_fst (levelTransition U h) e.hom
  rw [Category.assoc, Category.assoc, splitBaseChangeIso_postcomp, h2]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun x => x ≫ e.hom.left) (levelObjectComparison_postcomp A U E h))

private theorem restriction_transport_coherence
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale) (r : ℕ) :
    (∀ m (e : Trivialization U E r m),
      restrictTrivialization U E r (Nat.le_refl m) e = e) ∧
    (∀ {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (e : Trivialization U E r n),
      restrictTrivialization U E r hlm (restrictTrivialization U E r hmn e) =
        restrictTrivialization U E r (hlm.trans hmn) e) := by
  constructor
  · intro m e
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    have h := restrictTrivialization_postcomp A U E r (Nat.le_refl m) e
    rw [levelTransition_identity A U m, splitMap_identity, levelCoverMap_identity] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  · intro l m n hlm hmn e
    let a : Trivialization U E r l :=
      restrictTrivialization U E r hlm (restrictTrivialization U E r hmn e)
    let b : Trivialization U E r l :=
      restrictTrivialization U E r (hlm.trans hmn) e
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    change a.hom.left = b.hom.left
    apply (splitSquare (levelTransition U (hlm.trans hmn)) r).hom_ext
    · have p1 := restrictTrivialization_postcomp A U E r hlm
        (restrictTrivialization U E r hmn e)
      have p2 := restrictTrivialization_postcomp A U E r hmn e
      have p4 := restrictTrivialization_postcomp A U E r (hlm.trans hmn) e
      have hS := splitMap_composition (levelTransition U hlm) (levelTransition U hmn) r
      rw [levelTransition_composition A U hlm hmn] at hS
      have hC := levelCoverMap_composition A U E hlm hmn
      exact (congrArg (fun x => a.hom.left ≫ x) hS.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun x => x ≫ splitMap (levelTransition U hmn) r) p1).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (fun x => levelCoverMap A U E hlm ≫ x) p2).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (fun x => x ≫ e.hom.left) hC).trans p4.symm))))))
    · exact (MorphismProperty.Over.w a.hom).trans (MorphismProperty.Over.w b.hom).symm

/-- Trivializations at level zero lift uniquely to all levels -/
theorem _root_.solution
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    [hFinite : IsFinite E.hom] (r : ℕ) (e0 : Trivialization U E r 0) :
    (∀ m, ∃! e : Trivialization U E r m,
      restrictTrivialization U E r (Nat.zero_le m) e = e0) ∧
    ∃! e : (∀ m, Trivialization U E r m), IsLiftFamily U E r e0 e := by
  classical
  have hUnique : ∀ m, ∃! e : Trivialization U E r m,
      restrictTrivialization U E r (Nat.zero_le m) e = e0 := by
    intro m
    exact iso_lift_unique _ (initial_restriction_fully_faithful A U m)
      (levelObjectComparison U E (Nat.zero_le m))
      (splitBaseChangeIso (levelTransition U (Nat.zero_le m)) r) e0
  refine ⟨hUnique, ?_⟩
  let e : ∀ m, Trivialization U E r m := fun m => Classical.choose (hUnique m)
  have he (m : ℕ) : restrictTrivialization U E r (Nat.zero_le m) (e m) = e0 :=
    (Classical.choose_spec (hUnique m)).1
  have hu (m : ℕ) (a : Trivialization U E r m)
      (ha : restrictTrivialization U E r (Nat.zero_le m) a = e0) : a = e m :=
    (Classical.choose_spec (hUnique m)).2 a ha
  obtain ⟨hId, hComp⟩ := restriction_transport_coherence A U E r
  have h0 : e 0 = e0 := (hId 0 (e 0)).symm.trans (he 0)
  refine ⟨e, ⟨h0, he, ?_⟩, ?_⟩
  · intro m n hmn
    apply hu m
    rw [hComp]
    exact he n
  · intro e1 he1
    funext m
    exact hu m (e1 m) (he1.2.1 m)

end WeilConjectures.Etale.FormalCoverTrivializations
end

end
