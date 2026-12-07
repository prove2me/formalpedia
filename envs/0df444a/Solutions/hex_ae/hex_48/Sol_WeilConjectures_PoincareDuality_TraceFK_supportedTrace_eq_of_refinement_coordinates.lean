-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.supportedTrace_eq_of_refinement_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:13.708821+00:00
-- url     : https://prove2.me/submissions/fc22fa52-f66b-4032-a9e1-9afc01fe52b0

import Mathlib
import Definitions.hex_72.hex_09.Def_WeilConjectures_PoincareDuality_TraceFKRefinementTraceCoordinates
import Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Theorems.hex_61.hex_3f.Thm_WeilConjectures_Etale_TraceFlat_supportedWeightedStalkTrace_eq_sum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.supportedTrace_eq_of_refinement_coordinates`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]


variable (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_stalk {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      supportedWeightedStalkTrace j p s F := by
  let pt := Scheme.pointSmallEtale s
  let τ := (supportedTrace j p).app F
  let α := (supportedToAmbient j p).app F
  apply pt.presheafFiber_hom_ext
  intro V x
  ext a
  have hτ := pt.toPresheafFiber_naturality_apply τ.hom V x a
  have hα := pt.toPresheafFiber_naturality_apply α.hom V x a
  exact hτ.trans (((exists_supportedTraceSection j p F V a).choose_spec K s x).trans
    (congrArg (fun z ↦ weightedStalkTrace p s F (fibreWeight p s) z) hα.symm))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

theorem fibreWeight_transport {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    [IsFinite f] [IsFinite f'] {i : X' ⟶ X} {v : Y' ⟶ Y}
    (h : IsPullback i f' f v) {K : Type} [Field K] [IsAlgClosed K]
    (r : Spec (.of K) ⟶ Y') (s : Spec (.of K) ⟶ Y)
    (hs : r ≫ v = s) (t : FibPt f' r) (w : FibPt f s)
    (hw : t.val ≫ i = w.val) :
    fibreWeight f' r t = fibreWeight f s w := by
  subst s
  exact (fibreWeight_baseChange f f' r h t).trans
    (congrArg (fibreWeight f (r ≫ v)) (Subtype.ext hw))

set_option backward.isDefEq.respectTransparency.types false in

theorem fibreWeight_geometricFst {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s) :
    fibreWeight (pullback.fst s f) (𝟙 _)
      ⟨geometricLift f s t, pullback.lift_fst _ _ _⟩ = fibreWeight f s t :=
  fibreWeight_transport (IsPullback.of_hasPullback s f).flip (𝟙 _) s
    (Category.id_comp s) _ t (geometricLift_snd f s t)

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

theorem isClosedImmersion_open_of_finite_point {K : Type} [Field K]
    {U P : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Spec (.of K))
    [IsOpenImmersion j] [IsFinite p] : IsClosedImmersion j := by
  let s : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hs : p.base ⁻¹' {s} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim (p x) s)
  have h := p.isDiscrete_preimage_singleton s
  rw [hs] at h
  have : DiscreteTopology P := isDiscrete_univ_iff.mp h
  exact IsClosedImmersion.of_isPreimmersion j (isClosed_discrete _)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.refinementOpenFibreMap WeilConjectures.PoincareDuality.TraceFK.refinementOpenFibrePoint from Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK
open private refinementOpenFibreMap refinementOpenFibrePoint from Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight

section OpenFibre

variable {K : Type} [Field K] {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) {a : U ⟶ Y} (ha : a = j ≫ p)
    (s : Spec (.of K) ⟶ Y)

private theorem refinementOpenFibreMap_fst :
    refinementOpenFibreMap j p ha s ≫ pullback.fst s p = pullback.fst s a :=
  pullback.lift_fst _ _ _

private theorem refinementOpenFibreMap_snd :
    refinementOpenFibreMap j p ha s ≫ pullback.snd s p = pullback.snd s a ≫ j :=
  pullback.lift_snd _ _ _

private theorem refinementOpenFibreMap_isOpen [IsOpenImmersion j] :
    IsOpenImmersion (refinementOpenFibreMap j p ha s) := by
  let i := refinementOpenFibreMap j p ha s
  have outer : IsPullback (i ≫ pullback.fst s p) (pullback.snd s a) s (j ≫ p) := by
    rw [refinementOpenFibreMap_fst j p ha s, ← ha]
    exact IsPullback.of_hasPullback s a
  have inner : IsPullback i (pullback.snd s a) (pullback.snd s p) j :=
    outer.of_right (refinementOpenFibreMap_snd j p ha s) (IsPullback.of_hasPullback s p)
  exact MorphismProperty.of_isPullback inner.flip inferInstance

variable [IsOpenImmersion j] [IsFinite p]

include ha in

private theorem refinementOpenFibre_finite : IsFinite (pullback.fst s a) := by
  let i := refinementOpenFibreMap j p ha s
  let : IsOpenImmersion i := refinementOpenFibreMap_isOpen j p ha s
  let : IsClosedImmersion i := isClosedImmersion_open_of_finite_point i (pullback.fst s p)
  rw [← refinementOpenFibreMap_fst j p ha s]
  infer_instance

end OpenFibre

section Weight

variable {K : Type} [Field K] [IsAlgClosed K]
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) {a : U ⟶ Y}
    (ha : a = j ≫ p) [IsOpenImmersion j] [IsFinite p]
    (s : Spec (.of K) ⟶ Y) (t : FibPt a s)

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementWeight_eq_open [IsFinite (pullback.fst s a)] :
    fibreWeight (pullback.fst s a) (𝟙 _) (refinementOpenFibrePoint s t) =
      fibreWeight p s (refinementModelPoint j p ha s t) := by
  let i := refinementOpenFibreMap j p ha s
  let : IsOpenImmersion i := refinementOpenFibreMap_isOpen j p ha s
  let tP := refinementModelPoint j p ha s t
  let tA := refinementOpenFibrePoint s t
  let tP' : FibPt (pullback.fst s p) (𝟙 _) :=
    ⟨geometricLift p s tP, pullback.lift_fst _ _ _⟩
  let h := (refinementOpenFibreMap_fst j p ha s).symm
  let i' := refinementOpenFibreMap i (pullback.fst s p) h (𝟙 _)
  let : IsOpenImmersion i' := refinementOpenFibreMap_isOpen i (pullback.fst s p) h (𝟙 _)
  refine (fibreWeight_eq_of_open_fibreMap (pullback.fst s p) (pullback.fst s a)
    (𝟙 _) (𝟙 _) i' (refinementOpenFibreMap_fst i (pullback.fst s p) h (𝟙 _)) tP' tA ?_).trans
    (fibreWeight_geometricFst p s tP)
  have hgeom : tA.val ≫ i = tP'.val := by
    apply pullback.hom_ext
    · rw [Category.assoc, refinementOpenFibreMap_fst]
      exact tA.property.trans tP'.property.symm
    · rw [Category.assoc, refinementOpenFibreMap_snd, ← Category.assoc]
      exact (congrArg (· ≫ j) (geometricLift_snd a s t)).trans
        (geometricLift_snd p s tP).symm
  apply pullback.hom_ext
  · rw [Category.assoc, refinementOpenFibreMap_fst]
    simp only [geometricLift, pullback.lift_fst]
  · rw [Category.assoc, refinementOpenFibreMap_snd, ← Category.assoc, geometricLift_snd,
      geometricLift_snd]
    exact hgeom

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementWeight_eq {Q : Scheme.{0}} (j' : U ⟶ Q) (p' : Q ⟶ Y)
    (ha' : a = j' ≫ p') [IsOpenImmersion j'] [IsFinite p'] :
    fibreWeight p s (refinementModelPoint j p ha s t) =
      fibreWeight p' s (refinementModelPoint j' p' ha' s t) := by
  let : IsFinite (pullback.fst s a) := refinementOpenFibre_finite j p ha s
  exact (refinementWeight_eq_open j p ha s t).symm.trans
    (refinementWeight_eq_open j' p' ha' s t)

end Weight

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.activeFibreEquiv WeilConjectures.PoincareDuality.TraceFK.activeFibrePoint WeilConjectures.PoincareDuality.TraceFK.activeFibrePoint_bijective from Definitions.hex_72.hex_09.Def_WeilConjectures_PoincareDuality_TraceFKRefinementTraceCoordinates

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK
open private activeFibreEquiv activeFibrePoint activeFibrePoint_bijective from Definitions.hex_72.hex_09.Def_WeilConjectures_PoincareDuality_TraceFKRefinementTraceCoordinates

private theorem finsum_open_of_zero_off {T D : Type*} [AddCommMonoid D]
    (P : T → Prop) (f : T → D) (h : ∀ t, ¬ P t → f t = 0) :
    (∑ᶠ t : {t // P t}, f t.val) = ∑ᶠ t, f t := by
  classical
  rw [finsum_subtype_eq_finsum_cond P]
  apply finsum_congr
  intro t
  by_cases ht : P t
  · simp [ht]
  · simp [ht, h t ht]

variable {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
  {a : U ⟶ Y} (ha : a = j ≫ p) [IsOpenImmersion j]
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

variable [IsAlgClosed K] [IsFinite p] (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in
private theorem supportedWeightedStalkTrace_active :
    supportedWeightedStalkTrace j p s F =
      ∑ᶠ t : FibPt a s,
        fibreWeight p s (refinementModelPoint j p ha s t) •
          supportedStalkComponent j p s F (refinementModelPoint j p ha s t) := by
  rw [supportedWeightedStalkTrace_eq_sum]
  refine (finsum_open_of_zero_off (fun t : FibPt p s ↦ t.val default ∈ Set.range j)
    (fun t ↦ fibreWeight p s t • supportedStalkComponent j p s F t) ?_).symm.trans ?_
  · intro t ht
    rw [supportedStalkComponent_offOpen j p s F t ht, nsmul_zero]
  · exact (finsum_comp_equiv (activeFibreEquiv j p ha s)).symm

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedWeightedStalkTrace_eq_of_refinement_coordinates
    {Q : Scheme.{0}} (j' : U ⟶ Q) (p' : Q ⟶ Y)
    (ha' : a = j' ≫ p') [IsOpenImmersion j'] [IsFinite p']
    (m : (Scheme.pointSmallEtale s).sheafFiber.obj
        ((smallEtalePushforward p').obj ((shriek j').obj ((smallEtalePullback (j' ≫ p')).obj F))) ⟶
      (Scheme.pointSmallEtale s).sheafFiber.obj
        ((smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F))))
    (hm : ∀ t : FibPt a s,
      m ≫ supportedStalkComponent j p s F (refinementModelPoint j p ha s t) =
        supportedStalkComponent j' p' s F (refinementModelPoint j' p' ha' s t)) :
    m ≫ supportedWeightedStalkTrace j p s F = supportedWeightedStalkTrace j' p' s F := by
  classical
  rw [supportedWeightedStalkTrace_active j p ha s F,
    supportedWeightedStalkTrace_active j' p' ha' s F]
  let : Finite (FibPt p s) := fibPt_finite
  let : Finite (FibPt a s) := Finite.of_injective _ (activeFibrePoint_bijective j p ha s).injective
  let : Fintype (FibPt a s) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Preadditive.comp_nsmul, hm t]
  exact congrArg (fun n ↦ n • supportedStalkComponent j' p' s F (refinementModelPoint j' p' ha' s t))
    (refinementWeight_eq j p ha s t j' p' ha')

section Sheaf

set_option backward.isDefEq.respectTransparency.types false in

/-- Supported traces agree when coordinates agree -/
theorem _root_.solution {U P Q Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U ⟶ Q) (p' : Q ⟶ Y)
    {a : U ⟶ Y} (ha : a = j ≫ p) (ha' : a = j' ≫ p')
    [IsOpenImmersion j] [IsFinite p] [IsOpenImmersion j'] [IsFinite p']
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    (F : SmallEtaleAbelianSheaf Y)
    (m : (smallEtalePushforward p').obj ((shriek j').obj ((smallEtalePullback (j' ≫ p')).obj F)) ⟶
      (smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)))
    (hm : ∀ (x : Y) (t : FibPt a (algPt Y x)),
      (Scheme.pointSmallEtale (algPt Y x)).sheafFiber.map m ≫
        supportedStalkComponent j p (algPt Y x) F (refinementModelPoint j p ha (algPt Y x) t) =
      supportedStalkComponent j' p' (algPt Y x) F (refinementModelPoint j' p' ha' (algPt Y x) t)) :
    m ≫ (supportedTrace j p).app F = (supportedTrace j' p').app F := by
  have hpoint (x : Y) :
      (Scheme.pointSmallEtale (algPt Y x)).sheafFiber.map (m ≫ (supportedTrace j p).app F) =
        (Scheme.pointSmallEtale (algPt Y x)).sheafFiber.map ((supportedTrace j' p').app F) := by
    rw [Functor.map_comp, supportedTrace_stalk, supportedTrace_stalk]
    exact supportedWeightedStalkTrace_eq_of_refinement_coordinates j p ha (algPt Y x) F
      j' p' ha' _ (hm x)
  have hY := isConservative_pointSmallEtale_ulift (fun x : Y ↦ algPt Y x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default _ x⟩)
  apply (hY.jointlyFaithful (A := Ab.{1})).map_injective
  rintro ⟨_, ⟨x⟩⟩
  change (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt Y x))).sheafFiber.map
      (m ≫ (supportedTrace j p).app F) =
    (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt Y x))).sheafFiber.map
      ((supportedTrace j' p').app F)
  rw [← cancel_mono ((sheafFiberUliftIso _).hom.app _), NatTrans.naturality, NatTrans.naturality, hpoint]
  rfl

end Sheaf

end WeilConjectures.PoincareDuality.TraceFK
end

end
