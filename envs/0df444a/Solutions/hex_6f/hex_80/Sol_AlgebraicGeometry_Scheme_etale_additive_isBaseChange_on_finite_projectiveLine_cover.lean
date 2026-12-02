-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.etale_additive_isBaseChange_on_finite_projectiveLine_cover
-- status  : ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-12-02T08:01:43.831903+00:00
-- url     : https://prove2.me/submissions/e1e50af0-2431-40ff-97bd-c003342ef12f

import Definitions.hex_4c.hex_98.Def_AlgebraicGeometry_EtaleAdditiveCohomologyBaseChangeMap
import Definitions.hex_ca.hex_54.Def_AlgebraicGeometry_EtaleAdditiveStructureSheaf
import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_cc.hex_82.Def_AlgebraicGeometry_EtaleMayerVietorisBoundaryBaseChange
import Definitions.hex_32.hex_42.Def_AlgebraicGeometry_EtaleOverlapBoundary
import Definitions.hex_69.hex_55.Def_AlgebraicGeometry_OrderedAffineCoverCech
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_ed.hex_e3.Def_AlgebraicGeometry_ProjectiveLineFiniteOverlap
import Definitions.hex_99.hex_3c.Def_AlgebraicGeometry_TwoAffineGlobalSectionsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Theorems.hex_bb.hex_6d.Thm_AlgebraicGeometry_Scheme_subsingleton_etale_additive_one_of_isAffine

noncomputable section

section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite


namespace PhilipponEtaleAdditiveStructureSheaf

universe u

private def identityObject (X : Scheme.{u}) : X.Etale := Scheme.Etale.mk (𝟙 X)

private def identityObjectIsTerminal (X : Scheme.{u}) : IsTerminal (identityObject X) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
    (fun U f => by
      apply MorphismProperty.Over.Hom.ext
      have h := MorphismProperty.Over.w f
      change f.left ≫ 𝟙 X = U.hom at h
      change f.left = U.hom
      exact (Category.comp_id f.left).symm.trans h)

/-- In degree zero the cohomology of the additive sheaf is the space of
global functions, for the same scalar action used in the comparison theorem. -/
def degreeZeroGlobalSections {K : Type u} [Field K] {X : Scheme.{u}} (π : X ⟶ Spec (.of K)) :
    letI := cohomologyModule π 0
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
    (sheaf X).H 0 ≃ₗ[K] Γ(X, ⊤) := by
  letI := cohomologyModule π 0
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
  let T := identityObject X
  let s : CommRingCat.of K ⟶ Γ(X, ⊤) := scalar π T
  let e : (sheaf X).H 0 ≃+ Γ(X, ⊤) :=
    Sheaf.H.equiv₀ (sheaf X) (identityObjectIsTerminal X)
  refine { e with map_smul' := ?_ }
  intro a x
  have h := Sheaf.H.equiv₀_naturality (identityObjectIsTerminal X) (mulScalar π a) x
  change s a * e x = e (Sheaf.H.map (mulScalar π a) 0 x) at h
  change e (Sheaf.H.map (mulScalar π a) 0 x) =
    (algebraMap K Γ(X, ⊤) a) * e x
  rw [← h]
  have hs : s.hom = algebraMap K Γ(X, ⊤) := by
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ (𝟙 X ≫ π).appTop).hom =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ ⊤ le_top).hom
    rw [Category.id_comp]
    have htop : π.appLE ⊤ ⊤ le_top = π.appTop :=
      Scheme.Hom.appLE_eq_app π (U := ⊤)
    exact congrArg (fun k : Γ(Spec (.of K), ⊤) ⟶ Γ(X, ⊤) =>
      ((Scheme.ΓSpecIso (.of K)).inv ≫ k).hom) htop.symm
  rw [show s a = algebraMap K Γ(X, ⊤) a from RingHom.congr_fun hs a]

end PhilipponEtaleAdditiveStructureSheaf

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtaleAdditiveStructureSheaf (sheaf degreeZeroGlobalSections cohomologyModule)
open PhilipponArtinSchreierBaseChange (structureComparison structureCohomologyComparison)
open PhilipponEtaleAcyclicCohomology (globalSections globalSectionsIso terminalComparison)
open PhilipponEtaleCohomologyRestrictionComp (sectionsEquiv sectionsEquiv_restrict)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtalePullbackResolution (restrictGlobalSections)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtaleCharacteristicComparison (IsAdditiveCohomologyBaseChangeInDegree linearComparison)

namespace PhilipponEtaleAdditiveGlobalSectionsBaseChange

universe u

/-- In degree zero the canonical comparison for the additive étale sheaf
is the ordinary map of global sections. -/
theorem sectionsEquiv_comparison {X Y : Scheme.{u}} (a : Y ⟶ X) (x : (sheaf X).H 0) :
    sectionsEquiv (sheaf Y) (structureCohomologyComparison a 0 x) =
      a.appTop (sectionsEquiv (sheaf X) x) := by
  let F := sheaf X
  let G := sheaf Y
  let L := pullbackSheaves a
  let adj := pullbackAdjunction a
  let c := structureComparison a
  let e := globalSectionsIso a
  let TX := Scheme.Etale.mk (𝟙 X)
  let k := (terminalComparison a).inv
  have hcomp : (restrictGlobalSections a).app F ≫ (globalSections Y).map c =
      (globalSections X).map (adj.homEquiv F G c) ≫ e.hom.app G := by
    rw [PhilipponEtalePullbackComposition.restrictGlobalSections_app_eq, Category.assoc]
    have hn : e.hom.app (L.obj F) ≫ (globalSections Y).map c =
        (globalSections X).map ((pushforward a).map c) ≫ e.hom.app G := (e.hom.naturality c).symm
    rw [hn, ← Category.assoc, ← (globalSections X).map_comp, Adjunction.homEquiv_unit]
  let y := PhilipponEtalePrimeTorsionComparison.restrict a F 0 x
  have hy : sectionsEquiv G (Sheaf.H.map c 0 y) =
      ((globalSections Y).map c) (sectionsEquiv (L.obj F) y) :=
    (Sheaf.H.equiv₀_naturality (PhilipponEtaleAcyclicCohomology.isTerminal Y) c y).symm
  change sectionsEquiv G (Sheaf.H.map c 0 y) = a.appTop (sectionsEquiv F x)
  rw [hy, show sectionsEquiv (L.obj F) y = (restrictGlobalSections a).app F (sectionsEquiv F x)
    from sectionsEquiv_restrict a F x]
  change ((restrictGlobalSections a).app F ≫ (globalSections Y).map c) (sectionsEquiv F x) = _
  rw [hcomp]
  have hsec : ∀ z : Γ(X, ⊤),
      ((globalSections X).map (adj.homEquiv F G c) ≫ e.hom.app G) z = a.appTop z := by
    intro z
    change ((globalSections X).map (adj.homEquiv F G (structureComparison a)) ≫ e.hom.app G) z = _
    rw [structureComparison, Equiv.apply_symm_apply]
    let l : Y ⟶ pullback (𝟙 X) a := k.left
    have hk : l ≫ pullback.snd (𝟙 X) a = 𝟙 Y := MorphismProperty.Over.w k
    have he : l ≫ pullback.fst (𝟙 X) a = a := by
      calc
        _ = l ≫ pullback.fst (𝟙 X) a ≫ 𝟙 X := by rw [Category.comp_id]
        _ = l ≫ pullback.snd (𝟙 X) a ≫ a := by rw [pullback.condition]
        _ = a := by rw [← Category.assoc, hk, Category.id_comp]
    change ((pullback.fst (𝟙 X) a).appTop ≫ l.appTop) z = a.appTop z
    rw [← Scheme.Hom.comp_appTop, he]
  exact hsec (sectionsEquiv F x)

private theorem degreeZeroGlobalSections_apply {K : Type u} [Field K] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) (x : (sheaf X).H 0) :
    degreeZeroGlobalSections r x = sectionsEquiv (sheaf X) x := by
  let T := Scheme.Etale.mk (𝟙 X)
  have eq (t₁ t₂ : IsTerminal T) : Sheaf.H.equiv₀ (sheaf X) t₁ x = Sheaf.H.equiv₀ (sheaf X) t₂ x :=
    congrArg (fun t => Sheaf.H.equiv₀ (sheaf X) t x) (Subsingleton.elim t₁ t₂)
  exact eq _ _

/-- The canonical additive étale comparison in degree zero is extension
of scalars when the source has a two-affine cover with affine overlap. -/
theorem isBaseChange_degreeZero {K E : Type u} [Field K] [Field E] [Algebra K E]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (U ⊓ V)) (hCover : U ⊔ V = ⊤) :
    IsAdditiveCohomologyBaseChangeInDegree a r s h.w.symm 0 := by
  let := cohomologyModule r 0
  let := cohomologyModule s 0
  let : Module K ((sheaf Y).H 0) := Module.compHom _ (algebraMap K E)
  let : IsScalarTower K E ((sheaf Y).H 0) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let := PhilipponAffineSectionBaseChange.openAlgebra r ⊤
  let := PhilipponAffineSectionBaseChange.openAlgebra s (a ⁻¹ᵁ ⊤)
  let := PhilipponAffineSectionBaseChange.restrictedModule (R := K) s (a ⁻¹ᵁ ⊤)
  let := PhilipponAffineSectionBaseChange.restrictedModule_isScalarTower (R := K) s (a ⁻¹ᵁ ⊤)
  let f := linearComparison a r s h.w.symm 0
  let g := PhilipponAffineSectionBaseChange.openSectionsLinear r s a h.w.symm ⊤
  let e := degreeZeroGlobalSections r
  let e' : (sheaf Y).H 0 ≃ₗ[E] Γ(Y, a ⁻¹ᵁ ⊤) := degreeZeroGlobalSections s
  have hc : g.comp e.toLinearMap = (e'.restrictScalars K).comp f := by
    apply LinearMap.ext
    intro x
    change a.appTop (degreeZeroGlobalSections r x) =
      degreeZeroGlobalSections s (structureCohomologyComparison a 0 x)
    rw [degreeZeroGlobalSections_apply, degreeZeroGlobalSections_apply, sectionsEquiv_comparison]
  exact (IsBaseChange.iff_of_equiv_comm e e' hc).mpr
    (PhilipponTwoOpenSectionBaseChange.isBaseChange_globalSections r s a h U V hU hV hW hCover)

end PhilipponEtaleAdditiveGlobalSectionsBaseChange

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory
open PhilipponEtaleExtensionByZero (restrict)
namespace PhilipponEtaleOpenCohomology
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
/-- Pullback of the global-functions sheaf to an open subscheme gives its
global-functions sheaf on the small étale site. -/
def restrictAdditiveIso : (restrict f).obj (PhilipponEtaleAdditiveStructureSheaf.sheaf X) ≅ PhilipponEtaleAdditiveStructureSheaf.sheaf Y :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B a
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl))


end PhilipponEtaleOpenCohomology

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleAdditiveStructureSheaf (sheaf cohomologyModule mulScalar mulScalar_app)
open PhilipponEtaleMayerVietoris (mayerVietoris overlapBoundary overlapBoundary_naturality
  overlapBoundary_surjective)
open PhilipponSheafCohomology (freeOn representedSections representedSectionsAddEquiv
  representedSections_map representedSections_restrict)
open PhilipponTwoOpenSectionSequence (overlapDifference)


namespace PhilipponEtaleAdditiveOverlapSequence

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (r : X ⟶ Spec (.of K))

private abbrev openChart (U : X.Opens) := Scheme.Etale.mk U.ι

private theorem topIso_natural {V W : X.Opens} (h : V ≤ W) :
    W.topIso.hom ≫ X.presheaf.map (homOfLE h).op = (X.homOfLE h).appTop ≫ V.topIso.hom := by
  have h' : W.topIso.inv ≫ (X.homOfLE h).appTop =
      X.presheaf.map (homOfLE h).op ≫ V.topIso.inv := by
    rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
      ← X.presheaf.map_comp, ← X.presheaf.map_comp]
    congr 1
  rw [← Iso.eq_inv_comp, ← Category.assoc, h', Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem scalar_topIso (V : X.Opens) (a : K) :
    V.topIso.hom (PhilipponEtaleAdditiveStructureSheaf.scalar r (openChart V) a) =
      (Scheme.TwoAffineOpenCover.algebraOfHom r V).algebraMap a := by
  have h : V.ι.appTop ≫ V.topIso.hom = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    congr 1
  have hm : PhilipponEtaleAdditiveStructureSheaf.scalar r (openChart V) ≫ V.topIso.hom =
      (Scheme.ΓSpecIso (.of K)).inv ≫ r.appLE ⊤ V le_top := by
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ (V.ι ≫ r).appTop) ≫ V.topIso.hom = _
    rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, h]
    rfl
  exact ConcreteCategory.congr_hom hm a

/-- Evaluation on an open chart, expressed as sections on the open. -/
def chartSections (U : X.Opens) :
    ((freeOn X.smallEtaleTopology).obj (openChart U) ⟶ sheaf X) ≃+ Γ(X, U) :=
  (representedSectionsAddEquiv X.smallEtaleTopology (sheaf X) (openChart U)).trans
    U.topIso.commRingCatIsoToRingEquiv.toAddEquiv

private theorem chartSections_restrict {U V : X.Opens} (i : U ≤ V)
    (f : openChart U ⟶ openChart V) (hf : f.left = X.homOfLE i)
    (t : (freeOn X.smallEtaleTopology).obj (openChart V) ⟶ sheaf X) :
    chartSections U ((freeOn X.smallEtaleTopology).map f ≫ t) =
      X.presheaf.map (homOfLE i).op (chartSections V t) := by
  let e := representedSections X.smallEtaleTopology (sheaf X)
  change U.topIso.hom (e _ ((freeOn X.smallEtaleTopology).map f ≫ t)) =
    X.presheaf.map (homOfLE i).op (V.topIso.hom (e _ t))
  rw [representedSections_restrict]
  change U.topIso.hom (f.left.appTop (e (openChart V) t)) = _
  rw [hf]
  exact (ConcreteCategory.congr_hom (topIso_natural i) (e (openChart V) t)).symm

variable (U V : X.Opens) (h : U ⊔ V = ⊤)

set_option maxHeartbeats 1200000 in
/-- The linear connecting map from ordinary sections on the overlap. -/
def overlapSectionsBoundary :
    letI := cohomologyModule r 1
    (OModulePresheaf.unit r).obj (U ⊓ V) →ₗ[K] (sheaf X).H 1 := by
  letI := cohomologyModule r 1
  let e := chartSections (U ⊓ V)
  let d := overlapBoundary U V h (sheaf X)
  let f := d.comp ((Ext.addEquiv₀.symm.toAddMonoidHom).comp e.symm.toAddMonoidHom)
  refine { f with map_smul' := ?_ }
  intro b x
  letI : Algebra K Γ(X, U ⊓ V) := Scheme.TwoAffineOpenCover.algebraOfHom r (U ⊓ V)
  have hm : e (e.symm x ≫ mulScalar r b) = b • x := by
    change (U ⊓ V).topIso.hom
      (representedSections X.smallEtaleTopology (sheaf X) (openChart (U ⊓ V))
        (e.symm x ≫ mulScalar r b)) = _
    rw [representedSections_map, mulScalar_app, map_mul, scalar_topIso,
      OModulePresheaf.unit_algebraMap_smul]
    exact congrArg (fun z : Γ(X, U ⊓ V) => (algebraMap K Γ(X, U ⊓ V) b) * z)
      (e.apply_symm_apply x)
  have hm' : e.symm (b • x) = e.symm x ≫ mulScalar r b := e.symm_apply_eq.mpr hm.symm
  change d (Ext.mk₀ (e.symm (b • x))) = Sheaf.H.map (mulScalar r b) 1 (d (Ext.mk₀ (e.symm x)))
  rw [hm', ← Ext.mk₀_comp_mk₀, overlapBoundary_naturality]

theorem overlapSectionsBoundary_apply (x : Γ(X, U ⊓ V)) :
    overlapSectionsBoundary r U V h x =
      overlapBoundary U V h (sheaf X) (Ext.mk₀ ((chartSections (U ⊓ V)).symm x)) := rfl

/-- The kernel of the degree-one boundary consists of differences of restrictions. -/
theorem overlapSectionsBoundary_exact :
    letI := cohomologyModule r 1
    Function.Exact (overlapDifference r U V) (overlapSectionsBoundary r U V h) := by
  letI := cohomologyModule r 1
  let S := mayerVietoris U V h
  let F := sheaf X
  let e := chartSections (U ⊓ V)
  let d := S.shortComplex_shortExact
  let l := overlapSectionsBoundary r U V h
  let t := (PhilipponSheafCohomology.terminalComparison X.smallEtaleTopology
    (PhilipponEtaleAcyclicCohomology.isTerminal X) F 1)
  have hEval (f : S.shortComplex.X₂ ⟶ F) :
      e (S.shortComplex.f ≫ f) =
        overlapDifference r U V (chartSections U (biprod.inl ≫ f), chartSections V (biprod.inr ≫ f)) := by
    change e (biprod.lift ((freeOn X.smallEtaleTopology).map S.f₁₂)
      (- (freeOn X.smallEtaleTopology).map S.f₁₃) ≫ f) = _
    rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc, Preadditive.neg_comp,
      ← sub_eq_add_neg, map_sub, chartSections_restrict inf_le_left S.f₁₂ rfl,
      chartSections_restrict inf_le_right S.f₁₃ rfl]
    rfl
  intro x
  have hx : l x = 0 ↔ d.extClass.comp (Ext.mk₀ (e.symm x)) (add_zero 1) = 0 := by
    change t.symm _ = 0 ↔ _
    rw [← t.symm.map_zero, t.symm.injective.eq_iff]
    rfl
  rw [hx]
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ d F (Ext.mk₀ (e.symm x)) (add_zero 1) hz
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective S.shortComplex.X₂ F).surjective b
    rw [Ext.mk₀_comp_mk₀] at hb
    refine ⟨(chartSections U (biprod.inl ≫ f), chartSections V (biprod.inr ≫ f)), ?_⟩
    exact (hEval f).symm.trans ((congrArg e ((Ext.mk₀_bijective _ _).injective hb)).trans
      (e.apply_symm_apply x))
  · rintro ⟨⟨y, z⟩, rfl⟩
    let f : S.shortComplex.X₂ ⟶ F := biprod.desc ((chartSections U).symm y) ((chartSections V).symm z)
    have hf : e (S.shortComplex.f ≫ f) = overlapDifference r U V (y, z) := by
      rw [hEval]
      simp only [f, biprod.inl_desc, biprod.inr_desc, AddEquiv.apply_symm_apply]
    rw [e.symm_apply_eq.mpr hf.symm, ← Ext.mk₀_comp_mk₀]
    exact d.extClass_comp_assoc (Ext.mk₀ f)

/-- Affine acyclicity makes the overlap boundary surjective. -/
theorem overlapSectionsBoundary_surjective
    (affineVanishing : ∀ (Z : Scheme.{u}) [IsAffine Z], Subsingleton ((sheaf Z).H 1))
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI := cohomologyModule r 1
    Function.Surjective (overlapSectionsBoundary r U V h) := by
  letI := cohomologyModule r 1
  have hOpen (W : X.Opens) (hW : IsAffineOpen W) :
      Subsingleton (((PhilipponEtaleExtensionByZero.restrict W.ι).obj (sheaf X)).H 1) := by
    letI : IsAffine (W : Scheme.{u}) := hW
    let : Subsingleton ↑((Sheaf.functorH W.toScheme.smallEtaleTopology 1).obj (sheaf W.toScheme)) :=
      affineVanishing (W : Scheme.{u})
    exact ((Sheaf.functorH _ 1).mapIso
      (PhilipponEtaleOpenCohomology.restrictAdditiveIso W.ι)).addCommGroupIsoToAddEquiv.injective.subsingleton
  intro x
  obtain ⟨y, hy⟩ := overlapBoundary_surjective U V h (sheaf X) (hOpen U hU) (hOpen V hV) x
  obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  refine ⟨chartSections (U ⊓ V) t, ?_⟩
  rw [overlapSectionsBoundary_apply, AddEquiv.symm_apply_apply, hy]

end PhilipponEtaleAdditiveOverlapSequence

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleAdditiveStructureSheaf (sheaf cohomologyModule)
open PhilipponAffineSectionBaseChange
open PhilipponArtinSchreierBaseChange (structureComparison structureCohomologyComparison)
open PhilipponEtaleAdditiveOverlapSequence (chartSections overlapSectionsBoundary
  overlapSectionsBoundary_apply overlapSectionsBoundary_exact overlapSectionsBoundary_surjective)
open PhilipponEtaleFreeRepresentableBaseChange
  (homEquiv_map_comp representedSections_pullbackFreeOnIso_inv_comp)
open PhilipponEtaleMayerVietorisBaseChange (freeChartComparison preimageChartIso)
open PhilipponEtaleOverlapBoundaryBaseChange (overlapBoundary_baseChange)
open PhilipponEtaleCharacteristicComparison (IsAdditiveCohomologyBaseChangeInDegree linearComparison)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponSheafCohomology (freeOn representedSections representedSections_restrict)
open PhilipponTwoOpenSectionSequence (overlapDifference)


namespace PhilipponEtaleAdditiveDegreeOneBaseChange

universe u

private theorem chartSections_baseChange {X Y : Scheme.{u}} (a : Y ⟶ X) (U : X.Opens)
    (t : (freeOn X.smallEtaleTopology).obj (Scheme.Etale.mk U.ι) ⟶ sheaf X) :
    chartSections (a ⁻¹ᵁ U) (freeChartComparison a (preimageChartIso a U).hom ≫
        (pullbackSheaves a).map t ≫ structureComparison a) = a.app U (chartSections U t) := by
  let j := (preimageChartIso a U).hom
  change (a ⁻¹ᵁ U).topIso.hom (representedSections Y.smallEtaleTopology (sheaf Y) (Scheme.Etale.mk _)
    (freeChartComparison a j ≫ (pullbackSheaves a).map t ≫ structureComparison a)) = _
  unfold freeChartComparison
  rw [Category.assoc, representedSections_restrict, representedSections_pullbackFreeOnIso_inv_comp,
    homEquiv_map_comp, structureComparison, Equiv.apply_symm_apply]
  let z := representedSections X.smallEtaleTopology (sheaf X) (Scheme.Etale.mk U.ι) t
  change (((pullback.fst U.ι a).appTop ≫ j.left.appTop) ≫ (a ⁻¹ᵁ U).topIso.hom) z =
    (U.topIso.hom ≫ a.app U) z
  have hj : j.left ≫ pullback.fst U.ι a = a ∣_ U :=
    (isPullback_morphismRestrict a U).isoPullback_hom_fst
  rw [← Scheme.Hom.comp_appTop, hj, ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.Hom.appLE_eq_app]

private theorem overlapSectionsBoundary_baseChange {K E : Type u} [Field K] [Field E]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (U V : X.Opens) (h : U ⊔ V = ⊤) (h' : a ⁻¹ᵁ U ⊔ a ⁻¹ᵁ V = ⊤)
    (x : Γ(X, U ⊓ V)) :
    structureCohomologyComparison a 1 (overlapSectionsBoundary r U V h x) =
      overlapSectionsBoundary s (a ⁻¹ᵁ U) (a ⁻¹ᵁ V) h' (a.app (U ⊓ V) x) := by
  rw [overlapSectionsBoundary_apply, overlapSectionsBoundary_apply]
  unfold structureCohomologyComparison
  rw [AddMonoidHom.comp_apply, overlapBoundary_baseChange a U V h h']
  congr 2
  let W := U ⊓ V
  let e := chartSections (a ⁻¹ᵁ W)
  apply e.injective
  change chartSections (a ⁻¹ᵁ W) (freeChartComparison a (preimageChartIso a W).hom ≫
      (pullbackSheaves a).map ((chartSections W).symm x) ≫ structureComparison a) =
    e (e.symm (a.app W x))
  rw [chartSections_baseChange, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Degree-one additive étale cohomology commutes with field extension
for a two-affine cover with affine overlap. -/
theorem isBaseChange_degreeOne {K E : Type u} [Field K] [Field E] [Algebra K E]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)
    (affineVanishing : ∀ (Z : Scheme.{u}) [IsAffine Z], Subsingleton ((sheaf Z).H 1))
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤) :
    IsAdditiveCohomologyBaseChangeInDegree a r s h.w.symm 1 := by
  let U' := a ⁻¹ᵁ U
  let V' := a ⁻¹ᵁ V
  let W := U ⊓ V
  let := openAlgebra r U
  let := openAlgebra r V
  let := openAlgebra r W
  let := openAlgebra s U'
  let := openAlgebra s V'
  let := openAlgebra s (a ⁻¹ᵁ W)
  let := restrictedModule (R := K) s U'
  let := restrictedModule (R := K) s V'
  let := restrictedModule (R := K) s (a ⁻¹ᵁ W)
  let := restrictedModule_isScalarTower (R := K) s U'
  let := restrictedModule_isScalarTower (R := K) s V'
  let := restrictedModule_isScalarTower (R := K) s (a ⁻¹ᵁ W)
  let := cohomologyModule r 1
  let := cohomologyModule s 1
  let : Module K ((sheaf Y).H 1) := Module.compHom _ (algebraMap K E)
  let : IsScalarTower K E ((sheaf Y).H 1) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let u := openSectionsLinear r s a h.w.symm U
  let v := openSectionsLinear r s a h.w.symm V
  let w := openSectionsLinear r s a h.w.symm W
  let f := linearComparison a r s h.w.symm 1
  have hcover' : U' ⊔ V' = ⊤ := by
    change a ⁻¹ᵁ U ⊔ a ⁻¹ᵁ V = ⊤
    rw [← Scheme.Hom.preimage_sup, hcover, Scheme.Hom.preimage_top]
  let : IsAffineHom a := MorphismProperty.of_isPullback h
    (inferInstance : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap K E))))
  refine IsBaseChange.of_right_exact E (u.prodMap v) w f
    (f := overlapDifference r U V) (g := overlapSectionsBoundary r U V hcover)
    (f' := overlapDifference s U' V') (g' := overlapSectionsBoundary s U' V' hcover')
    ?_ ?_ ?_ (isBaseChange_openSectionsLinear r s a h W hW)
    (overlapSectionsBoundary_exact r U V hcover)
    (overlapSectionsBoundary_surjective r U V hcover affineVanishing hU hV)
    (overlapSectionsBoundary_exact s U' V' hcover')
    (overlapSectionsBoundary_surjective s U' V' hcover' affineVanishing (hU.preimage a) (hV.preimage a))
  · apply LinearMap.ext
    intro x
    have e₁ := openSectionsLinear_res r s a h.w.symm (inf_le_left : W ≤ U) x.1
    have e₂ := openSectionsLinear_res r s a h.w.symm (inf_le_right : W ≤ V) x.2
    exact (map_sub w _ _).trans (congrArg₂ Sub.sub e₁ e₂)
  · apply LinearMap.ext
    exact overlapSectionsBoundary_baseChange r s a U V hcover hcover'
  · exact IsBaseChange.prodMap u v (isBaseChange_openSectionsLinear r s a h U hU)
      (isBaseChange_openSectionsLinear r s a h V hV)

end PhilipponEtaleAdditiveDegreeOneBaseChange

end

section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (R L E : Type u) [CommRing R] [Field L] [Field E] [Algebra L E]
    (v : Spec (.of L) ⟶ Spec (.of R)) {P T : Scheme.{u}}
    (r : P ⟶ Spec (.of L)) (d : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
    (hP : IsPullback r d v (ProjSpace.π R 1)) (j : T ⟶ Spec (.of E)) (a : T ⟶ P)
    (hT : IsPullback j a (Spec.map (CommRingCat.ofHom (algebraMap L E))) r)
    {Y : Scheme.{u}} (p : Y ⟶ P) [IsFinite p]
    (h : pullback.snd a p ≫ (p ≫ r) =
      (pullback.fst a p ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap L E))) :
    PhilipponEtaleCharacteristicComparison.IsAdditiveCohomologyBaseChangeInDegree
      (pullback.snd a p) (p ≫ r) (pullback.fst a p ≫ j) h 0 ∧
    PhilipponEtaleCharacteristicComparison.IsAdditiveCohomologyBaseChangeInDegree
      (pullback.snd a p) (p ≫ r) (pullback.fst a p ≫ j) h 1 := by
  let b := pullback.snd a p
  let t := pullback.fst a p ≫ j
  have hY : IsPullback t b (Spec.map (CommRingCat.ofHom (algebraMap L E))) (p ≫ r) :=
    ((IsPullback.of_hasPullback a p).flip.paste_vert hT.flip).flip
  let : IsProper r := MorphismProperty.of_isPullback hP.flip (inferInstance : IsProper (ProjSpace.π R 1))
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from (p ≫ r)]; infer_instance⟩
  obtain ⟨U, V, hU, hV, hUV⟩ := PhilipponEtaleProjectiveLineTwoAffine.exists_two_affine_opens v r d hP
  let U' := p ⁻¹ᵁ U
  let V' := p ⁻¹ᵁ V
  have hU' := hU.preimage p
  have hV' := hV.preimage p
  have hCover : U' ⊔ V' = ⊤ := by
    change p ⁻¹ᵁ U ⊔ p ⁻¹ᵁ V = ⊤
    rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]
  exact ⟨
    PhilipponEtaleAdditiveGlobalSectionsBaseChange.isBaseChange_degreeZero
      (p ≫ r) t b hY U' V' hU' hV' (hU'.inf hV') hCover,
    PhilipponEtaleAdditiveDegreeOneBaseChange.isBaseChange_degreeOne
      (p ≫ r) t b hY AlgebraicGeometry.Scheme.subsingleton_etale_additive_one_of_isAffine U' V' hU' hV' (hU'.inf hV') hCover⟩

end

end
