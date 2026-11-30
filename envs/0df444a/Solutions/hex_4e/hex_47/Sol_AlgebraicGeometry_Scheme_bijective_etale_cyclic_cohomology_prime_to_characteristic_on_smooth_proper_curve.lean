-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.bijective_etale_cyclic_cohomology_prime_to_characteristic_on_smooth_proper_curve
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-11-29T07:04:01.337306+00:00
-- url     : https://prove2.me/submissions/710b704b-f8c3-497b-93df-7931cf686985
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_01.hex_72.Def_AlgebraicGeometry_EtaleCohomologyRestriction
import Definitions.hex_0d.hex_f3.Def_AlgebraicGeometry_EtaleFiniteCurveModelComparison
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Theorems.hex_81.hex_6a.Thm_Algebra_finite_points_and_bijective_extend_points_of_isAlgClosed
import Theorems.hex_4a.hex_87.Thm_AlgebraicGeometry_Scheme_exists_compatible_etale_units_degrees_of_smoothProperCurve
import Theorems.hex_5c.hex_ad.Thm_AlgebraicGeometry_Scheme_exists_finite_etale_units_torsion_model_of_smoothProperCurve
import Theorems.hex_de.hex_fc.Thm_AlgebraicGeometry_Scheme_isIso_etale_restrictGlobalSections_of_separably_closed_field_extension
import Theorems.hex_02.hex_f5.Thm_AlgebraicGeometry_Scheme_subsingleton_etale_units_H_succ_succ_of_smoothProperCurve
import Theorems.hex_2f.hex_95.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
import Theorems.hex_de.hex_78.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le
import Theorems.hex_cb.hex_52.Thm_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace
import Theorems.hex_ec.hex_a3.Thm_AlgebraicGeometry_geometricallyIntegral_of_isAlgClosed

noncomputable section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponKummerSequence

namespace PhilipponEtaleRootsSections
universe u

theorem power_apply {X : Scheme.{u}} (n : ℕ) (U : X.Etale)
    (a : (units X).obj.obj (op U)) : (power X n).hom.app (op U) a = n • a := by
  change ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat).map (power X n)).app (op U) a = _
  rw [power, Functor.map_nsmul, NatTrans.app_nsmul,
    (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat).map_id]
  rfl

/-- The sections of the actual kernel sheaf on an étale object are the
roots of unity in that object's ring of global sections. -/
def sections (X : Scheme.{u}) (n : ℕ) (U : X.Etale) :
    (roots X n).obj.obj (op U) ≃+ Additive (rootsOfUnity n Γ(U.left, ⊤)) := by
  let E : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op U)
  let e := PreservesKernel.iso E (power X n) ≪≫ AddCommGrpCat.kernelIsoKer (E.map (power X n))
  refine e.addCommGroupIsoToAddEquiv.trans ?_
  refine
    { toFun := fun a => Additive.ofMul ⟨Additive.toMul a.val, ?_⟩
      invFun := fun a => ⟨Additive.ofMul a.toMul.val, ?_⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun a => Subtype.ext rfl
      map_add' := fun a b => Subtype.ext rfl }
  · have ha := a.property
    change (power X n).hom.app (op U) a.val = 0 at ha
    rw [power_apply] at ha
    exact ha
  · change (power X n).hom.app (op U) (Additive.ofMul a.toMul.val) = 0
    rw [power_apply]
    exact a.toMul.property

end PhilipponEtaleRootsSections

end

section

set_option autoImplicit false

open Polynomial

namespace PhilipponRootsOverLocalAlgebra
universe u v

/-- In a local algebra over a separably closed field, every root of
unity of invertible order is the image of a root in the base field. -/
theorem exists_scalar_root_of_isSepClosed {K : Type u} [Field K] [IsSepClosed K]
    {R : Type v} [CommRing R] [IsLocalRing R] (f : K →+* R)
    {n : ℕ} (hn : IsUnit (n : R)) (x : R) (hx : x ^ n = 1) :
    ∃ a : K, a ^ n = 1 ∧ f a = x := by
  classical
  have hnK : (n : K) ≠ 0 := by
    intro e
    have e' := congrArg f e
    rw [map_natCast, map_zero] at e'
    exact not_isUnit_zero (e' ▸ hn)
  have hn0 : n ≠ 0 := by intro e; exact hnK (by simp [e])
  let p : K[X] := X ^ n - C 1
  have hmonic : p.Monic := monic_X_pow_sub_C 1 hn0
  have hsep : p.Separable := separable_X_pow_sub_C 1 hnK one_ne_zero
  let : Algebra K R := f.toAlgebra
  have hval : aeval x p = 0 := by simp [p, hx]
  have hfact := (IsSepClosed.splits_of_separable p hsep).eq_prod_roots_of_monic hmonic
  have hnu : ¬ IsUnit (aeval x (p.roots.map (X - C ·)).prod) := by
    rw [← hfact, hval]
    exact not_isUnit_zero
  obtain ⟨a, ha, haroot⟩ := spectrum.exists_mem_of_not_isUnit_aeval_prod hnu
  have hna : ¬ IsUnit (x - f a) := by
    rw [spectrum.mem_iff, ← IsUnit.sub_iff] at ha
    exact ha
  have hamem : a ∈ p.roots := (mem_roots hmonic.ne_zero).mpr haroot
  have hother (b : K) (hb : b ∈ p.roots.erase a) : IsUnit (x - f b) := by
    have hab : b ≠ a := ((nodup_roots hsep).mem_erase_iff.mp hb).1
    have hd : IsUnit (x - f a + -(x - f b)) := by
      have he : x - f a + -(x - f b) = f (b - a) := by rw [map_sub]; ring
      rw [he]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)).map f
    simpa only [neg_neg] using ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add hd).resolve_left hna).neg
  have hfactors :
      IsUnit (((p.roots.erase a).map (fun b => x - f b)).prod) := by
    rw [← Multiset.prod_toList]
    apply List.prod_isUnit
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hz)
    exact hother b hb
  have hz : (p.roots.map (fun b => x - f b)).prod = 0 := by
    rw [hfact, map_multiset_prod, Multiset.map_map] at hval
    have ht (b : K) : algebraMap K R b = f b := rfl
    simpa only [Function.comp_def, map_sub, aeval_X, aeval_C, ht] using hval
  rw [← Multiset.prod_map_erase (f := fun b => x - f b) hamem] at hz
  have hxa : x - f a = 0 := hfactors.mul_left_inj.mp (hz.trans (zero_mul _).symm)
  exact ⟨a, by simpa [p, sub_eq_zero] using haroot, (sub_eq_zero.mp hxa).symm⟩

/-- The scalar-root property over an algebraically closed base. -/
theorem exists_scalar_root {K : Type u} [Field K] [IsAlgClosed K]
    {R : Type v} [CommRing R] [IsLocalRing R] (f : K →+* R)
    {n : ℕ} (hn : IsUnit (n : R)) (x : R) (hx : x ^ n = 1) :
    ∃ a : K, a ^ n = 1 ∧ f a = x :=
  exists_scalar_root_of_isSepClosed f hn x hx

end PhilipponRootsOverLocalAlgebra

end

section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace PhilipponSchemeScalarRoots
universe u

/-- A root of unity in the sections of a scheme over a separably closed
field is locally a scalar when its order is invertible. -/
theorem exists_open_of_pow_eq_one_of_isSepClosed {K : Type u} [Field K] [IsSepClosed K]
    {Y : Scheme.{u}} (s : K →+* Γ(Y, ⊤)) {n : ℕ} (hn : n ≠ 0)
    (hu : IsUnit (n : Γ(Y, ⊤))) (a : Γ(Y, ⊤)ˣ) (ha : a ^ n = 1) (y : Y) :
    ∃ (V : Y.Opens), y ∈ V ∧ ∃ r : rootsOfUnity n K,
      Units.map V.ι.appTop.hom.toMonoidHom a =
        Units.map ((V.ι.appTop.hom.comp s).toMonoidHom) r.val := by
  let g := (Y.presheaf.germ ⊤ y trivial).hom
  have hg : IsUnit (n : Y.presheaf.stalk y) := by
    simpa only [map_natCast] using hu.map g
  have hp : g (a : Γ(Y, ⊤)) ^ n = 1 := by
    have h := congrArg (fun b : Γ(Y, ⊤)ˣ => g (b : Γ(Y, ⊤))) ha
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one] using h
  obtain ⟨c, hc, hc'⟩ := PhilipponRootsOverLocalAlgebra.exists_scalar_root_of_isSepClosed
    (g.comp s) hg (g a.val) hp
  let : NeZero n := ⟨hn⟩
  let r : rootsOfUnity n K := rootsOfUnity.mkOfPowEq c hc
  obtain ⟨V, hyV, i, j, h⟩ := Y.presheaf.germ_eq y (show y ∈ (⊤ : Y.Opens) from trivial)
    (show y ∈ (⊤ : Y.Opens) from trivial) a.val (s c) hc'.symm
  change Y.Opens at V
  refine ⟨V, hyV, r, Units.ext ?_⟩
  change V.ι.appTop a.val = V.ι.appTop (s c)
  let k : V.ι ''ᵁ ⊤ ⟶ V := eqToHom V.ι_image_top
  have h' := congrArg (Y.presheaf.map k.op).hom h
  change Y.presheaf.map k.op (Y.presheaf.map i.op a.val) =
    Y.presheaf.map k.op (Y.presheaf.map j.op (s c)) at h'
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h'
  rw [Scheme.Opens.ι_appTop]
  exact (Subsingleton.elim (k ≫ i) (homOfLE le_top)) ▸
    (Subsingleton.elim (k ≫ j) (homOfLE le_top)) ▸ h'

/-- Roots of invertible order are locally scalar over an algebraically
closed field. -/
theorem exists_open_of_pow_eq_one {K : Type u} [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (s : K →+* Γ(Y, ⊤)) {n : ℕ} (hn : n ≠ 0)
    (hu : IsUnit (n : Γ(Y, ⊤))) (a : Γ(Y, ⊤)ˣ) (ha : a ^ n = 1) (y : Y) :
    ∃ (V : Y.Opens), y ∈ V ∧ ∃ r : rootsOfUnity n K,
      Units.map V.ι.appTop.hom.toMonoidHom a =
        Units.map ((V.ι.appTop.hom.comp s).toMonoidHom) r.val :=
  exists_open_of_pow_eq_one_of_isSepClosed s hn hu a ha y

end PhilipponSchemeScalarRoots

end

section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponKummerSequence PhilipponEtaleRootsSections

namespace PhilipponEtaleRootsScalarMap
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (π : X ⟶ Spec (.of K))

/-- The scalar homomorphism on the global sections of an object of the
small étale site. -/
def scalar (U : X.Etale) : CommRingCat.of K ⟶ Γ(U.left, ⊤) :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ (U.hom ≫ π).appTop

@[reassoc]
theorem scalar_naturality {U V : X.Etale} (f : V ⟶ U) :
    scalar π U ≫ f.left.appTop = scalar π V := by
  rw [scalar, scalar, Category.assoc, ← Scheme.Hom.comp_appTop,
    ← Category.assoc, MorphismProperty.Over.w f]

/-- The finite coefficient group before sheafification. -/
def coefficient (K : Type u) [Field K] (n : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Additive (rootsOfUnity n K))

def constantUnits (n : ℕ) :
    (Functor.const X.Etaleᵒᵖ).obj (coefficient K n) ⟶ (units X).obj where
  app U := AddCommGrpCat.ofHom
    (((Units.map (scalar π U.unop).hom.toMonoidHom).comp (Subgroup.subtype _)).toAdditive)
  naturality U V f := by
    apply AddCommGrpCat.ext
    intro a
    change Additive (rootsOfUnity n K) at a
    change Additive.ofMul (Units.map (scalar π V.unop).hom.toMonoidHom a.toMul.val) =
      Additive.ofMul (Units.map f.unop.left.appTop.hom.toMonoidHom
        (Units.map (scalar π U.unop).hom.toMonoidHom a.toMul.val))
    apply Additive.ofMul.injective.eq_iff.mpr
    apply Units.ext
    exact (ConcreteCategory.congr_hom (scalar_naturality π f.unop) (a.toMul.val : K)).symm

theorem constantUnits_power (n : ℕ) : constantUnits π n ≫ (power X n).hom = 0 := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro a
  change Additive (rootsOfUnity n K) at a
  change (power X n).hom.app (op U.unop) ((constantUnits π n).app (op U.unop) a) = 0
  rw [power_apply]
  change (Units.map (scalar π U.unop).hom.toMonoidHom a.toMul.val) ^ n = 1
  rw [← map_pow, (mem_rootsOfUnity n _).mp a.toMul.property, map_one]

/-- The natural map from constant scalar roots into the exact kernel
used by the Kummer sequence. -/
def constantRoots (n : ℕ) :
    (Functor.const X.Etaleᵒᵖ).obj (coefficient K n) ⟶ (roots X n).obj :=
  kernel.lift (power X n).hom (constantUnits π n) (constantUnits_power π n) ≫
    (PreservesKernel.iso (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat) (power X n)).inv

@[reassoc]
theorem constantRoots_comp (n : ℕ) :
    constantRoots π n ≫ (kernel.ι (power X n)).hom = constantUnits π n := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat
  change (kernel.lift (power X n).hom (constantUnits π n) (constantUnits_power π n) ≫
    (PreservesKernel.iso F (power X n)).inv) ≫ F.map (kernel.ι (power X n)) = _
  rw [Category.assoc, PreservesKernel.iso_inv_ι]
  exact kernel.lift_ι _ _ _

theorem roots_incl_injective (n : ℕ) (U : X.Etale) :
    Function.Injective ((kernel.ι (power X n)).hom.app (op U)) := by
  let : Mono (kernel.ι (power X n)).hom := inferInstanceAs
    (Mono ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat).map (kernel.ι (power X n))))
  exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance

theorem constantRoots_ι (n : ℕ) (U : X.Etale) (a : Additive (rootsOfUnity n K)) :
    (kernel.ι (power X n)).hom.app (op U) ((constantRoots π n).app (op U) a) =
      Additive.ofMul (Units.map (scalar π U).hom.toMonoidHom a.toMul.val) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (constantRoots_comp π n) (op U)) a

end PhilipponEtaleRootsScalarMap

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponKummerSequence PhilipponEtaleRootsScalarMap

namespace PhilipponEtaleRootsConstant
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (π : X ⟶ Spec (.of K))

theorem locally_injective (n : ℕ) :
    Presheaf.IsLocallyInjective X.smallEtaleTopology (constantRoots π n) := by
  constructor
  intro U a b hab
  let W : U.unop.left → X.Etale := fun _ => U.unop
  let f (x : U.unop.left) : W x ⟶ U.unop := 𝟙 _
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows W f) ?_ ?_
  · apply (Sieve.generate_le_iff _ _).mpr
    rintro _ _ ⟨x⟩
    have h := congrArg ((kernel.ι (power X n)).hom.app (op U.unop)) hab
    change (kernel.ι (power X n)).hom.app (op U.unop) ((constantRoots π n).app (op U.unop) a) =
      (kernel.ι (power X n)).hom.app (op U.unop) ((constantRoots π n).app (op U.unop) b) at h
    rw [constantRoots_ι, constantRoots_ι] at h
    change Additive (rootsOfUnity n K) at a b
    let g := (U.unop.left.presheaf.germ ⊤ x trivial).hom.comp (scalar π U.unop).hom
    have h' : g (a.toMul.val : K) = g (b.toMul.val : K) :=
      congrArg (fun z : Additive (Γ(U.unop.left, ⊤)ˣ) =>
        (U.unop.left.presheaf.germ ⊤ x trivial).hom (z.toMul : Γ(U.unop.left, ⊤))) h
    change a = b
    exact Additive.toMul.injective (rootsOfUnity.coe_injective (g.injective h'))
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, x, rfl⟩

section SepClosed

variable [IsSepClosed K]

theorem locally_surjective_of_isSepClosed (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (constantRoots π n) := by
  constructor
  intro U a
  let α : Γ(U.left, ⊤)ˣ := ((kernel.ι (power X n)).hom.app (op U) a :
    Additive (Γ(U.left, ⊤)ˣ)).toMul
  have hα : α ^ n = 1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f => f.hom) (kernel.condition (power X n))) (op U)) a
    change (power X n).hom.app (op U) ((kernel.ι (power X n)).hom.app (op U) a) = 0 at h
    rw [PhilipponEtaleRootsSections.power_apply] at h
    exact h
  have hu' : IsUnit (n : Γ(U.left, ⊤)) := by
    simpa only [map_natCast] using hu.map U.hom.appTop.hom
  choose V hx r hr using fun x : U.left =>
    PhilipponSchemeScalarRoots.exists_open_of_pow_eq_one_of_isSepClosed (scalar π U).hom hn hu' α hα x
  let W (x : U.left) : X.Etale := Scheme.Etale.mk ((V x).ι ≫ U.hom)
  let f (x : U.left) : W x ⟶ U := MorphismProperty.Over.homMk (V x).ι rfl trivial
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows W f) ?_ ?_
  · apply (Sieve.generate_le_iff _ _).mpr
    rintro _ _ ⟨x⟩
    refine ⟨Additive.ofMul (r x), roots_incl_injective n (W x) ?_⟩
    rw [constantRoots_ι, NatTrans.naturality_apply (kernel.ι (power X n)).hom (f x).op]
    have h := ConcreteCategory.congr_hom (scalar_naturality π (f x)) (r x).val.val
    change (V x).ι.appTop (scalar π U (r x).val.val) = scalar π (W x) (r x).val.val at h
    apply congrArg Additive.ofMul
    apply Units.ext
    change scalar π (W x) (r x).val.val = (V x).ι.appTop α.val
    exact h.symm.trans (congrArg Units.val (hr x)).symm
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, ⟨x, hx x⟩, rfl⟩

/-- For invertible order over a separably closed field, the small étale
roots-of-unity sheaf is constant with the scalar roots as coefficients. -/
def constant_iso_of_isSepClosed (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    roots X n ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (coefficient K n) := by
  letI := locally_injective π n
  letI := locally_surjective_of_isSepClosed π n hn hu
  have h := X.smallEtaleTopology.W_of_isLocallyBijective (constantRoots π n)
  letI := (X.smallEtaleTopology.W_iff (constantRoots π n)).mp h
  exact (asIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constantRoots π n)) ≪≫
    asIso ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).counit.app (roots X n))).symm

/-- Scalar roots of order invertible in a separably closed field give
the cyclic coefficient group of that order. -/
def coefficientIsoZMod (n : ℕ) (hn : (n : K) ≠ 0) :
    coefficient K n ≅ AddCommGrpCat.of (ULift.{u} (ZMod n)) := by
  let : NeZero (n : K) := ⟨hn⟩
  let : NeZero n := NeZero.of_neZero_natCast K
  have hcard : Nat.card (Additive (rootsOfUnity n K)) = n :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity K n
  have e := zmodAddCyclicAddEquiv (G := Additive (rootsOfUnity n K)) inferInstance
  rw [hcard] at e
  exact (e.symm.trans AddEquiv.ulift.symm).toAddCommGrpIso

/-- The roots-of-unity sheaf of invertible order computes the cohomology of
constant cyclic coefficients over a separably closed field. -/
def cohomologyEquivZMod (n : ℕ) (hn : (n : K) ≠ 0) (q : ℕ) :
    (roots X n).H q ≃+ ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod n)))).H q := by
  let : NeZero (n : K) := ⟨hn⟩
  let : NeZero n := NeZero.of_neZero_natCast K
  let g := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop).hom
  have hu : IsUnit (n : Γ(X, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map g
  let e := (constant_iso_of_isSepClosed π n (NeZero.ne n) hu).trans
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso (coefficientIsoZMod (K := K) n hn))
  exact ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv

end SepClosed

end PhilipponEtaleRootsConstant

end

section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Polynomial

namespace PhilipponKummerAffineCover
universe u
variable {R : Type u} [CommRing R]

/-- The finite monic algebra adjoining a root of a unit. -/
def equation (n : ℕ) (a : Rˣ) : R[X] := X ^ n - C (a : R)

theorem root_pow (n : ℕ) (a : Rˣ) :
    AdjoinRoot.root (equation n a) ^ n = algebraMap R (AdjoinRoot (equation n a)) (a : R) := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.eval₂_root (equation n a)
  simp only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact h

/-- When `n` is a unit, the derivative is a unit in the entire monic
quotient. Hence the monic algebra is already standard étale. -/
theorem etale (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : R)) (a : Rˣ) :
    Algebra.Etale R (AdjoinRoot (equation n a)) := by
  let f := equation n a
  let A := AdjoinRoot f
  let x : A := AdjoinRoot.root f
  have hx : IsUnit x := by
    apply isUnit_of_dvd_unit (dvd_pow_self x hn)
    rw [root_pow n a]
    exact a.isUnit.map (algebraMap R A)
  have hder : IsUnit (AdjoinRoot.mk f f.derivative) := by
    have hd : AdjoinRoot.mk f f.derivative = algebraMap R A (n : R) * x ^ (n - 1) := by
      change AdjoinRoot.mk f (derivative (X ^ n - C (a : R))) = _
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, map_mul, map_pow]
      rfl
    rw [hd]
    exact (hu.map (algebraMap R A)).mul (hx.pow _)
  let P : StandardEtalePair R := ⟨f, monic_X_pow_sub_C (a : R) hn, f.derivative, 1, 0, 1, by simp⟩
  let away : A ≃ₐ[R] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    (IsLocalization.atUnit A (Localization.Away (AdjoinRoot.mk f f.derivative))
      (AdjoinRoot.mk f f.derivative) hder).restrictScalars R
  letI : Algebra.IsStandardEtale R A := Algebra.IsStandardEtale.of_equiv
    (P.equivAwayAdjoinRoot.trans away.symm)
  infer_instance

theorem algebraMap_injective [Nontrivial R] (n : ℕ) (hn : n ≠ 0) (a : Rˣ) :
    Function.Injective (algebraMap R (AdjoinRoot (equation n a))) := by
  let f := equation n a
  have hm : f.Monic := monic_X_pow_sub_C (a : R) hn
  have hleft : Function.LeftInverse (fun x => (AdjoinRoot.modByMonicHom hm x).coeff 0)
      (algebraMap R (AdjoinRoot f)) := by
    intro r
    change (AdjoinRoot.modByMonicHom hm (AdjoinRoot.mk f (C r))).coeff 0 = r
    have hdeg : (C r).degree < f.degree := by
      apply lt_of_le_of_lt degree_C_le
      rw [show f.degree = n from degree_X_pow_sub_C (Nat.pos_of_ne_zero hn) (a : R)]
      exact_mod_cast Nat.pos_of_ne_zero hn
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hm).mpr hdeg, coeff_C_zero]
  exact hleft.injective

/-- A finite étale surjection on which an invertible affine section has
an actual `n`-th root. -/
theorem exists_affine_cover [Nontrivial R] (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : R)) (a : Rˣ) :
    ∃ (S : CommRingCat.{u}) (g : CommRingCat.of R ⟶ S) (b : (S : Type u)ˣ),
      IsFinite (Spec.map g) ∧ Etale (Spec.map g) ∧ Surjective (Spec.map g) ∧
      b ^ n = Units.map g.hom.toMonoidHom a := by
  let f := equation n a
  let A := AdjoinRoot f
  let g : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  have hm : f.Monic := monic_X_pow_sub_C (a : R) hn
  letI : Module.Finite R A := hm.finite_adjoinRoot
  letI : Algebra.Etale R A := etale n hn hu a
  have hfinite : (algebraMap R A).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have hetale : (algebraMap R A).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have hx : IsUnit (AdjoinRoot.root f) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ hn)
    rw [root_pow n a]
    exact a.isUnit.map (algebraMap R A)
  refine ⟨_, g, hx.unit, (IsFinite.SpecMap_iff g).mpr hfinite,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hetale, ?_, ?_⟩
  · exact ⟨hfinite.to_isIntegral.comap_surjective (algebraMap_injective n hn a)⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    exact root_pow n a

end PhilipponKummerAffineCover

end

section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

namespace PhilipponKummerLocalRoots
universe u

abbrev UnitsOn (X : Scheme.{u}) := Γ(X, ⊤)ˣ

/-- Pullback on actual global units. -/
abbrev pull {X Y : Scheme.{u}} (f : X ⟶ Y) : UnitsOn Y →* UnitsOn X :=
  Units.map f.appTop.hom.toMonoidHom

theorem pull_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull (f ≫ g) = (pull f).comp (pull g) := by
  simp only [pull, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  rfl

theorem exists_root_spec (R : CommRingCat.{u}) (n : ℕ) (hn : n ≠ 0)
    (hu : IsUnit (n : Γ(Spec R, ⊤))) (a : UnitsOn (Spec R)) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec R) (b : UnitsOn Y),
      IsFinite f ∧ Etale f ∧ Surjective f ∧ b ^ n = pull f a := by
  let e := Scheme.ΓSpecIso R
  rcases subsingleton_or_nontrivial R with h | h
  · letI : Subsingleton Γ(Spec R, ⊤) := e.commRingCatIsoToRingEquiv.injective.subsingleton
    exact ⟨_, 𝟙 _, 1, inferInstance, inferInstance, inferInstance, Subsingleton.elim _ _⟩
  · letI : Nontrivial R := h
    have hu' : IsUnit (n : R) := by simpa only [map_natCast] using hu.map e.hom.hom
    obtain ⟨S, g, b, hf, he, hs, hb⟩ :=
      PhilipponKummerAffineCover.exists_affine_cover n hn hu' (Units.map e.hom.hom.toMonoidHom a)
    refine ⟨_, Spec.map g, Units.map (Scheme.ΓSpecIso S).inv.hom.toMonoidHom b, hf, he, hs, ?_⟩
    rw [← map_pow, hb]
    change Units.map ((e.hom ≫ g ≫ (Scheme.ΓSpecIso S).inv).hom.toMonoidHom) a = _
    rw [Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, e.hom_inv_id, Category.id_comp]

theorem exists_root_affine (X : Scheme.{u}) [IsAffine X] (n : ℕ) (hn : n ≠ 0)
    (hu : IsUnit (n : Γ(X, ⊤))) (a : UnitsOn X) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (b : UnitsOn Y),
      IsFinite f ∧ Etale f ∧ Surjective f ∧ b ^ n = pull f a := by
  let e := X.isoSpec
  have hu' : IsUnit (n : Γ(Spec Γ(X, ⊤), ⊤)) := by
    simpa only [map_natCast] using hu.map e.inv.appTop.hom
  obtain ⟨Y, f, b, hf, he, hs, hb⟩ := exists_root_spec _ n hn hu' (pull e.inv a)
  letI := hf
  letI := he
  letI := hs
  refine ⟨Y, f ≫ e.inv, b, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [pull_comp]
  exact hb

/-- Every point is covered by an étale chart on which the given unit
has an actual root. The root is a section of the chart's structure sheaf. -/
theorem exists_root_near (X : Scheme.{u}) (n : ℕ) (hn : n ≠ 0)
    (hu : IsUnit (n : Γ(X, ⊤))) (a : UnitsOn X) (x : X) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (y : Y) (b : UnitsOn Y),
      Etale f ∧ f y = x ∧ b ^ n = pull f a := by
  obtain ⟨i, z, rfl⟩ := X.affineCover.exists_eq x
  let g := X.affineCover.f i
  have hu' : IsUnit (n : Γ(X.affineCover.X i, ⊤)) := by
    simpa only [map_natCast] using hu.map g.appTop.hom
  obtain ⟨Y, f, b, _, he, hs, hb⟩ := exists_root_affine _ n hn hu' (pull g a)
  obtain ⟨y, rfl⟩ := hs.surj z
  letI := he
  refine ⟨Y, f ≫ g, y, b, inferInstance, rfl, ?_⟩
  rw [pull_comp]
  exact hb

end PhilipponKummerLocalRoots

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory Polynomial


namespace PhilipponProperGlobalUnitRoots

universe u v

variable {K : Type u} [Field K] [IsSepClosed K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Units in a finite algebra over a separably closed field have roots of
every order invertible in that field. -/
theorem exists_unit_pow_of_finite [Module.Finite K A] (n : ℕ) (hn : (n : K) ≠ 0)
    (a : Aˣ) : ∃ b : Aˣ, b ^ n = a := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let J := nilradical A
  let e := IsArtinianRing.quotNilradicalEquivPi A
  let q := Ideal.Quotient.mk J
  let : NeZero (n : K) := ⟨hn⟩
  let : NeZero n := NeZero.of_neZero_natCast K
  have h₀ : n ≠ 0 := NeZero.ne n
  have hu : IsUnit (n : A) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map (algebraMap K A)
  have hfac (i : MaximalSpectrum A) :
      ∃ x : A ⧸ i.asIdeal, x ^ n = e (q a.val) i := by
    let : i.asIdeal.IsMaximal := i.isMaximal
    let : Field (A ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
    have : IsSepClosed (A ⧸ i.asIdeal) := Algebra.IsAlgebraic.isSepClosed (F := K)
    let : NeZero (n : A ⧸ i.asIdeal) := ⟨fun h =>
      hn ((algebraMap K (A ⧸ i.asIdeal)).injective (by simpa only [map_natCast, map_zero] using h))⟩
    exact IsSepClosed.exists_pow_nat_eq (e (q a.val) i) n
  choose x hx using hfac
  let y : A ⧸ J := e.symm x
  have hy : y ^ n = q a.val := by
    apply e.injective
    rw [map_pow, e.apply_symm_apply]
    exact funext hx
  let p := PhilipponKummerAffineCover.equation n a
  let : Algebra.Etale A (AdjoinRoot p) := PhilipponKummerAffineCover.etale n h₀ hu a
  have hpoly : p.eval₂ (algebraMap A (A ⧸ J)) y = 0 := by
    change (PhilipponKummerAffineCover.equation n a).eval₂ (algebraMap A (A ⧸ J)) y = 0
    rw [PhilipponKummerAffineCover.equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      sub_eq_zero]
    exact hy
  let f : AdjoinRoot p →ₐ[A] A ⧸ J := AdjoinRoot.liftAlgHom p (Algebra.ofId A _) y hpoly
  let g := Algebra.FormallySmooth.lift J IsArtinianRing.isNilpotent_nilradical f
  let b := g (AdjoinRoot.root p)
  have hb : b ^ n = a.val := by
    change (g (AdjoinRoot.root (PhilipponKummerAffineCover.equation n a))) ^ n = a.val
    rw [← map_pow, PhilipponKummerAffineCover.root_pow, g.commutes]
    rfl
  have hunit : IsUnit b := isUnit_of_dvd_unit (dvd_pow_self b h₀) (hb.symm ▸ a.isUnit)
  exact ⟨hunit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hb])⟩

/-- For integral algebras it suffices to work in the finite subalgebra
generated by a unit and its inverse. -/
theorem exists_unit_pow_of_isIntegral [Algebra.IsIntegral K A] (n : ℕ) (hn : (n : K) ≠ 0)
    (a : Aˣ) : ∃ b : Aˣ, b ^ n = a := by
  let S := Algebra.adjoin K ({a.val, a.inv} : Set A)
  have : Module.Finite K S := Algebra.finite_adjoin_of_finite_of_isIntegral
    ((Set.finite_singleton a.inv).insert a.val) (fun x _ => Algebra.IsIntegral.isIntegral x)
  let a₀ : Sˣ :=
    { val := ⟨a.val, Algebra.subset_adjoin (by simp)⟩
      inv := ⟨a.inv, Algebra.subset_adjoin (by simp)⟩
      val_inv := Subtype.ext a.val_inv
      inv_val := Subtype.ext a.inv_val }
  obtain ⟨b, hb⟩ := exists_unit_pow_of_finite n hn a₀
  refine ⟨Units.map S.val.toMonoidHom b, ?_⟩
  rw [← map_pow, hb]
  rfl

/-- Global units on a scheme universally closed over a separably closed
field are divisible by orders invertible in the field. -/
theorem exists_global_unit_pow {X : Scheme.{u}} (π : X ⟶ Spec (.of K)) [UniversallyClosed π]
    (n : ℕ) (hn : (n : K) ≠ 0) (a : Γ(X, ⊤)ˣ) : ∃ b : Γ(X, ⊤)ˣ, b ^ n = a := by
  let f := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop
  have hf : f.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed π
  algebraize [f.hom]
  exact exists_unit_pow_of_isIntegral n hn a

end PhilipponProperGlobalUnitRoots

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponKummerSequence


namespace PhilipponKummerCohomologyReduction

private def exactMiddleKernelEquiv {A B C D E : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (f : A →+ B) (g : B →+ C) (h : C →+ D) (i : D →+ E)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hhi : Function.Exact h i)
    (hf : Function.Surjective f) : C ≃+ i.ker := by
  let k := h.codRestrict i.ker (fun x => (hhi (h x)).mpr ⟨x, rfl⟩)
  refine AddEquiv.ofBijective k ⟨?_, ?_⟩
  · intro a b he
    have hab : h a = h b := congrArg Subtype.val he
    have hz : h (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨v, hv⟩ := (hgh (a - b)).mp hz
    exact sub_eq_zero.mp (hv.symm.trans ((hfg v).mpr (hf v)))
  · intro x
    obtain ⟨y, hy⟩ := (hhi x.val).mp x.property
    exact ⟨y, Subtype.ext hy⟩

section Ext

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable (P : C) {S : ShortComplex C} (hS : S.ShortExact)

private abbrev extMap {U V : C} (f : U ⟶ V) (q : ℕ) :=
  (Ext.mk₀ f).postcomp P (add_zero q)

include hS in
private def extKernelEquiv (q : ℕ) (h₀ : Function.Surjective (extMap P S.g q)) :
    Ext P S.X₁ (q + 1) ≃+ (extMap P S.g (q + 1)).ker :=
  exactMiddleKernelEquiv (extMap P S.g q) (hS.extClass.postcomp P (rfl : q + 1 = q + 1))
    (extMap P S.f (q + 1)) (extMap P S.g (q + 1))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' P hS q (q + 1) rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' P hS q (q + 1) rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' P hS (q + 1))) h₀

end Ext

universe u
variable {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}} (π : X ⟶ Spec (.of K))

/-- Multiplication by a natural number on an additive group, with its
range and kernel giving the quotient and torsion terms in Kummer. -/
abbrev multiplication (M : Type*) [AddCommGroup M] (n : ℕ) : M →+ M := n • AddMonoidHom.id M

private abbrev constantIntegers (X : Scheme.{u}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The Kummer sequence is short exact when its order is invertible. -/
theorem short_exact (X : Scheme.{u}) (n : ℕ) (hn : n ≠ 0)
    (hu : IsUnit (n : Γ(X, ⊤))) : (sequence X n).ShortExact := by
  let hcover : Sheaf.IsLocallySurjective (power X n) := by
    constructor
    intro U a
    have hU : IsUnit (n : Γ(U.left, ⊤)) := by simpa only [map_natCast] using hu.map U.hom.appTop.hom
    choose Y f y b he hx hr using fun x : U.left =>
      PhilipponKummerLocalRoots.exists_root_near U.left n hn hU a x
    let W (x : U.left) : X.Etale :=
      have : Etale (f x) := he x
      Scheme.Etale.mk (f x ≫ U.hom)
    let g (x : U.left) : W x ⟶ U := MorphismProperty.Over.homMk (f x) rfl trivial
    apply X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows W g)
    · apply (Sieve.generate_le_iff _ _).mpr
      rintro _ _ ⟨x⟩
      exact ⟨b x, hr x⟩
    · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion.mpr ⟨x, y x, hx x⟩
  let : Sheaf.IsLocallySurjective (power X n) := hcover
  let : Epi (sequence X n).g := inferInstanceAs (Epi (power X n))
  let : Mono (sequence X n).f := inferInstanceAs (Mono (kernel.ι (power X n)))
  exact { exact := ShortComplex.exact_kernel (power X n) }

/-- The power map on units induces multiplication by its order on cohomology. -/
theorem power_cohomology (n q : ℕ) :
    Sheaf.H.map (power X n) q = multiplication ((units X).H q) n := by
  ext a
  let F := Sheaf.functorH X.smallEtaleTopology q
  have h : F.map (power X n) = n • 𝟙 (F.obj (units X)) := by
    rw [power, Functor.map_nsmul, F.map_id]
  exact congrArg (fun f : F.obj (units X) ⟶ F.obj (units X) => f a) h

include π in
private theorem isUnit_natCast (n : ℕ) (hn : (n : K) ≠ 0) : IsUnit (n : Γ(X, ⊤)) := by
  let f := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map f.hom

private theorem power_surjective_degreeZero [UniversallyClosed π] (n : ℕ) (hn : (n : K) ≠ 0) :
    Function.Surjective (Sheaf.H.map (power X n) 0) := by
  let T := Scheme.Etale.mk (𝟙 X)
  let hT : IsTerminal T := IsTerminal.isTerminalOfObj (Scheme.Etale.forget X) _ Over.mkIdTerminal
  let e := Sheaf.H.equiv₀ (units X) hT
  intro x
  let a : Γ(X, ⊤)ˣ := (e x : Additive (Γ(X, ⊤)ˣ)).toMul
  obtain ⟨b, hb⟩ := PhilipponProperGlobalUnitRoots.exists_global_unit_pow π n hn a
  refine ⟨e.symm (Additive.ofMul b), e.injective ?_⟩
  change e (Sheaf.H.map (power X n) 0 (e.symm (Additive.ofMul b))) = e x
  rw [← Sheaf.H.equiv₀_naturality hT (power X n), AddEquiv.apply_symm_apply,
    PhilipponEtaleRootsSections.power_apply]
  exact congrArg Additive.ofMul hb

/-- In degree one, the global units on a proper scheme have all the
required roots. The resulting constant cohomology is its unit cohomology
torsion subgroup. -/
def degreeOneEquivTorsion [UniversallyClosed π] (n : ℕ) (hn : (n : K) ≠ 0) :
    (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod n)))).H 1) ≃+
        (multiplication ((units X).H 1) n).ker := by
  let : NeZero (n : K) := ⟨hn⟩
  let : NeZero n := NeZero.of_neZero_natCast K
  let h := short_exact X n (NeZero.ne n) (isUnit_natCast π n hn)
  let e := PhilipponEtaleRootsConstant.cohomologyEquivZMod π n hn 1
  have he := extKernelEquiv (constantIntegers X) h 0 (power_surjective_degreeZero π n hn)
  change (roots X n).H 1 ≃+ (Sheaf.H.map (power X n) 1).ker at he
  rw [power_cohomology] at he
  exact e.symm.trans he

end PhilipponKummerCohomologyReduction

end

section

set_option autoImplicit false

open Polynomial

namespace PhilipponFieldExtensionRootsOfUnity

/-- All roots of unity of a given positive order over an extension of an
algebraically closed field come from the base field. -/
theorem bijective_restrictRootsOfUnity {K E : Type*} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (restrictRootsOfUnity (algebraMap K E) n) := by
  constructor
  · intro x y h
    apply rootsOfUnity.coe_injective
    apply (algebraMap K E).injective
    exact congrArg (fun z : rootsOfUnity n E => ((z : Eˣ) : E)) h
  · intro z
    let ζ := ((z : Eˣ) : E)
    have hζ : ζ ^ n = 1 := (mem_rootsOfUnity' n (z : Eˣ)).mp z.property
    let p : K[X] := X ^ n - C 1
    let : Module.Finite K (AdjoinRoot p) := (monic_X_pow_sub_C (1 : K) hn).finite_adjoinRoot
    have hz : p.eval₂ (Algebra.ofId K E) ζ = 0 := by
      simp [p, hζ]
    let f := AdjoinRoot.liftAlgHom p (Algebra.ofId K E) ζ hz
    obtain ⟨g, hg⟩ := (Algebra.finite_points_and_bijective_extend_points_of_isAlgClosed
      (K := K) (E := E) (A := AdjoinRoot p)).2.surjective f
    let y := g (AdjoinRoot.root p)
    have hy : algebraMap K E y = ζ := by
      change (Algebra.ofId K E).comp g = f at hg
      change ((Algebra.ofId K E).comp g) (AdjoinRoot.root p) = ζ
      rw [hg]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    have hy' : y ^ n = 1 := by
      apply (algebraMap K E).injective
      rw [map_pow, hy, hζ, map_one]
    let : NeZero n := ⟨hn⟩
    use rootsOfUnity.mkOfPowEq y hy'
    apply rootsOfUnity.coe_injective
    exact hy

end PhilipponFieldExtensionRootsOfUnity

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtaleAcyclicCohomology (globalSections globalSectionsIso
  isTerminal pullbackConstantIso terminalComparison)
open PhilipponEtaleBaseChangeComparison (baseChange)
open PhilipponEtaleRootsConstant (constant_iso_of_isSepClosed)
open PhilipponEtaleRootsScalarMap (coefficient constantRoots constantRoots_ι scalar scalar_naturality)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponKummerBaseChange (sequenceComparison sequenceComparison_roots_ι
  unitsComparison unitsToPushforward)
open PhilipponKummerSequence (power roots units)


namespace PhilipponKummerRootComparison

universe u

private abbrev constants (X : Scheme.{u}) :=
  constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}

private def scalarIso {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    (constants X).obj (coefficient K n) ≅ roots X n :=
  (constant_iso_of_isSepClosed r n hn hu).symm

private abbrev scalarUnits {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) :
    (constants X).obj (coefficient K n) ⟶ units X :=
  (scalarIso r n hn hu).hom ≫ kernel.ι (power X n)

private theorem scalarUnits_homEquiv {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤)))
    {T : X.Etale} (hT : IsTerminal T) (x : Additive (rootsOfUnity n K)) :
    ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} hT).homEquiv
      (coefficient K n) (units X) (scalarUnits r n hn hu)) x =
      Additive.ofMul (Units.map (scalar r T).hom.toMonoidHom x.toMul.val) := by
  let J := X.smallEtaleTopology
  let P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} := (Functor.const X.Etaleᵒᵖ).obj (coefficient K n)
  let B := roots X n
  let L := presheafToSheaf J AddCommGrpCat.{u}
  let R := sheafToPresheaf J AddCommGrpCat.{u}
  let adj := sheafificationAdjunction J AddCommGrpCat.{u}
  let f : P ⟶ R.obj B := constantRoots r n
  have e : adj.unit.app P ≫ (scalarIso r n hn hu).hom.hom = f := by
    have hunit : f ≫ adj.unit.app (R.obj B) = adj.unit.app P ≫ R.map (L.map f) :=
      adj.unit.naturality f
    change adj.unit.app P ≫ R.map (L.map f ≫ adj.counit.app B) = f
    rw [R.map_comp, ← Category.assoc, ← hunit, Category.assoc,
      adj.right_triangle_components, Category.comp_id]
  rw [Adjunction.homEquiv_unit, constantSheafAdj, Adjunction.comp_unit_app]
  change ((𝟙 _ ≫ (adj.unit.app P).app (op T)) ≫
    ((scalarIso r n hn hu).hom.hom.app (op T) ≫ (kernel.ι (power X n)).hom.app (op T))) x = _
  have he : (adj.unit.app P).app (op T) ≫ (scalarIso r n hn hu).hom.hom.app (op T) =
      (constantRoots r n).app (op T) := NatTrans.congr_app e (op T)
  rw [Category.id_comp, ← Category.assoc, he]
  exact constantRoots_ι r n T x

private theorem scalar_pullback {K E : Type u} [Field K] [Field E] [Algebra K E]
    {X Y : Scheme.{u}} (a : Y ⟶ X) (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E))
    (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) (U : X.Etale) :
    scalar r U ≫ (pullback.fst U.hom a).appTop =
      CommRingCat.ofHom (algebraMap K E) ≫ scalar s ((baseChange a).obj U) := by
  have comm : pullback.fst U.hom a ≫ (U.hom ≫ r) =
      ((baseChange a).obj U).hom ≫ (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) := by
    change _ = pullback.snd U.hom a ≫ _
    rw [← Category.assoc, pullback.condition, Category.assoc, h]
  simp only [scalar, Category.assoc, ← Scheme.Hom.comp_appTop, comm]
  rw [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
  rw [← Category.assoc ((baseChange a).obj U).hom s, Scheme.Hom.comp_appTop]

private def scalarMap (K E : Type u) [Field K] [Field E] [Algebra K E] (n : ℕ) :
    coefficient K n ⟶ coefficient E n :=
  AddCommGrpCat.ofHom (restrictRootsOfUnity (algebraMap K E) n).toAdditive

private theorem scalarUnits_pullback
    {K E : Type u} [Field K] [IsSepClosed K] [Field E] [IsSepClosed E] [Algebra K E]
    {X Y : Scheme.{u}} (a : Y ⟶ X) (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E))
    (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) (n : ℕ) (hn : n ≠ 0)
    (hr : IsUnit (n : Γ(X, ⊤))) (hs : IsUnit (n : Γ(Y, ⊤))) :
    (pullbackSheaves a).map (scalarUnits r n hn hr) ≫ unitsComparison a =
      (pullbackConstantIso a).hom.app (coefficient K n) ≫
        (constants Y).map (scalarMap K E n) ≫ scalarUnits s n hn hs := by
  let TX := Scheme.Etale.mk (𝟙 X)
  let TY := Scheme.Etale.mk (𝟙 Y)
  let cX := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} (isTerminal X)
  let cY := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} (isTerminal Y)
  let A := coefficient K n
  let adj := pullbackAdjunction a
  let d := (cX.comp adj).ofNatIsoRight (globalSectionsIso a)
  let e := scalarMap K E n
  let k := (terminalComparison a).inv
  have hx : d.homEquiv A (units Y) ((pullbackSheaves a).map (scalarUnits r n hn hr) ≫
      unitsComparison a) = cX.homEquiv A (units X) (scalarUnits r n hn hr) ≫
        (globalSections X).map (unitsToPushforward a) ≫ (globalSectionsIso a).hom.app (units Y) := by
    dsimp only [d]
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    change cX.homEquiv A _ (adj.homEquiv _ _ _) ≫ (globalSectionsIso a).hom.app _ = _
    rw [adj.homEquiv_naturality_left, unitsComparison, Equiv.apply_symm_apply,
      cX.homEquiv_naturality_right, Category.assoc]
  have hy : d.homEquiv A (units Y) ((pullbackConstantIso a).hom.app A ≫
      (constants Y).map e ≫ scalarUnits s n hn hs) =
      e ≫ cY.homEquiv (coefficient E n) (units Y) (scalarUnits s n hn hs) := by
    change d.homEquiv A _ ((d.leftAdjointUniq cY).hom.app A ≫ _) = _
    rw [d.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      ← cY.homEquiv_unit, cY.homEquiv_naturality_left]
  apply (d.homEquiv A (units Y)).injective
  rw [hx, hy]
  rw [PhilipponEtaleAcyclicCohomology.globalSectionsIso_hom_app_eq_map a (units Y) k]
  apply AddCommGrpCat.ext
  intro x
  change Additive (rootsOfUnity n K) at x
  let t := (pullback.fst TX.hom a).appTop
  change Additive.ofMul (Units.map k.left.appTop.hom.toMonoidHom
    (Units.map t.hom.toMonoidHom
      (cX.homEquiv A (units X) (scalarUnits r n hn hr) x).toMul)) =
    cY.homEquiv (coefficient E n) (units Y) (scalarUnits s n hn hs) (e x)
  rw [scalarUnits_homEquiv r n hn hr (isTerminal X),
    scalarUnits_homEquiv s n hn hs (isTerminal Y)]
  apply Additive.ofMul.injective
  apply Units.ext
  have hscalar : (scalar r TX ≫ t) ≫ k.left.appTop =
      CommRingCat.ofHom (algebraMap K E) ≫ scalar s TY := by
    rw [scalar_pullback a r s h TX, Category.assoc, scalar_naturality s k]
  change ((scalar r TX ≫ t) ≫ k.left.appTop) ((x.toMul.val : Kˣ) : K) =
    (CommRingCat.ofHom (algebraMap K E) ≫ scalar s TY) ((x.toMul.val : Kˣ) : K)
  rw [hscalar]

/-- For invertible order, the comparison on Kummer roots along an extension
of algebraically closed fields is an isomorphism. -/
theorem isIso_sequenceComparison_roots
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] [Algebra K E]
    {X Y : Scheme.{u}} (a : Y ⟶ X) (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E))
    (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) (n : ℕ) (hn : (n : K) ≠ 0) :
    IsIso (sequenceComparison a n).τ₁ := by
  let : NeZero (n : K) := ⟨hn⟩
  let : NeZero n := NeZero.of_neZero_natCast K
  have hnE : (n : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact fun hz => hn ((algebraMap K E).injective (hz.trans (map_zero _).symm))
  have hr : IsUnit (n : Γ(X, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map (scalar r (Scheme.Etale.mk (𝟙 X))).hom
  have hs : IsUnit (n : Γ(Y, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnE).map (scalar s (Scheme.Etale.mk (𝟙 Y))).hom
  let i := scalarIso r n (NeZero.ne n) hr
  let j := scalarIso s n (NeZero.ne n) hs
  let L := pullbackSheaves a
  let m := scalarMap K E n
  have hiso : IsIso m := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact PhilipponFieldExtensionRootsOfUnity.bijective_restrictRootsOfUnity n (NeZero.ne n)
  have he : L.map i.hom ≫ (sequenceComparison a n).τ₁ =
      (pullbackConstantIso a).hom.app (coefficient K n) ≫ (constants Y).map m ≫ j.hom := by
    apply (cancel_mono (kernel.ι (power Y n))).mp
    simp only [Category.assoc, sequenceComparison_roots_ι]
    rw [← Category.assoc (L.map i.hom), ← L.map_comp]
    exact scalarUnits_pullback a r s h n (NeZero.ne n) hr hs
  have : IsIso (L.map i.hom ≫ (sequenceComparison a n).τ₁) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (L.map i.hom) _

end PhilipponKummerRootComparison

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open PhilipponKummerCohomologyReduction (multiplication power_cohomology short_exact)
open PhilipponKummerSequence (power roots units)


namespace PhilipponCurveKummerGroups

universe u

private abbrev integers (X : Scheme.{u}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Vanishing for units in two consecutive degrees implies vanishing for
Kummer roots in the larger degree. -/
theorem subsingleton_roots_succ_of_units (X : Scheme.{u}) (n q : ℕ)
    (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤)))
    [Subsingleton ((units X).H q)] [Subsingleton ((units X).H (q + 1))] :
    Subsingleton ((roots X n).H (q + 1)) := by
  let hS := short_exact X n hn hu
  refine subsingleton_of_forall_eq 0 ?_
  intro x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (integers X) hS x
    (Subsingleton.elim (α := (units X).H (q + 1)) _ _) rfl
  have hy₀ := Subsingleton.elim (α := (units X).H q) y 0
  rw [← hy, hy₀, Ext.zero_comp]

/-- If degree is surjective with a kernel divisible by the coefficient
order and the second cohomology of units vanishes, second cohomology
with roots of unity has the same order as the coefficients. -/
theorem natCard_roots_two_of_degree (X : Scheme.{u}) (n : ℕ)
    (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤))) [Subsingleton ((units X).H 2)]
    (degree : (units X).H 1 →+ ℤ) (hsur : Function.Surjective degree)
    (hdiv : ∀ x, degree x = 0 → ∃ y, n • y = x) :
    Nat.card ((roots X n).H 2) = n := by
  let hS := short_exact X n hn hu
  let δ : (units X).H 1 →+ (roots X n).H 2 := hS.extClass.postcomp (integers X) rfl
  have hδ : Function.Surjective δ := fun x =>
    Ext.covariant_sequence_exact₁ (integers X) hS x
      (Subsingleton.elim (α := (units X).H 2) _ _) rfl
  have hex : Function.Exact (Sheaf.H.map (power X n) 1) δ :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' (integers X) hS 1 2 rfl)
  rw [power_cohomology] at hex
  let φ : (units X).H 1 →+ ZMod n := (Int.castAddHom (ZMod n)).comp degree
  have hφ : Function.Surjective φ := ZMod.intCast_surjective.comp hsur
  have hker : δ.ker = φ.ker := by
    ext x
    change δ x = 0 ↔ (degree x : ZMod n) = 0
    rw [hex x, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩
      have hy' : n • y = x := hy
      exact ⟨degree y, by rw [← hy', map_nsmul, nsmul_eq_mul]⟩
    · rintro ⟨d, hd⟩
      obtain ⟨y, hy⟩ := hsur d
      have hz : degree (x - n • y) = 0 := by
        rw [map_sub, map_nsmul, nsmul_eq_mul, hy, hd, sub_self]
      obtain ⟨z, hz'⟩ := hdiv _ hz
      refine ⟨z + y, ?_⟩
      change n • (z + y) = x
      rw [nsmul_add, hz', sub_add_cancel]
  let e := (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ))
  let : NeZero n := ⟨hn⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end PhilipponCurveKummerGroups

end

section

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 30000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

namespace PhilipponIntegralDimension

lemma ring_dimension_le_of_integral {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro I J h
  exact Ideal.IsIntegral.comap_lt_comap (R := R) h

lemma dimension_eq_iSup_stalk (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  rw [show topologicalKrullDim X = Order.krullDim X from
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  simp_rw [Order.krullDim_eq_iSup_coheight, ringKrullDim_stalk_eq_coheight]

lemma stalk_dimension_le {X : Scheme.{u}} (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [dimension_eq_iSup_stalk]
  exact le_iSup (fun x : X => ringKrullDim (X.presheaf.stalk x)) x

lemma affine_dimension_eq (X : Scheme.{u}) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq X.isoSpec.hom X.isoSpec.hom.homeomorph.isHomeomorph

/-- An integral morphism cannot increase Krull dimension, without a finite-type hypothesis. -/
theorem dimension_le_of_integral {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [dimension_eq_iSup_stalk]
  refine iSup_le fun x => ?_
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  let W := f ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage f
  letI : IsAffine (W : Scheme) := hW
  letI : IsAffine (V : Scheme) := hV
  let z : W := ⟨x, hx⟩
  have he : ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim ((W : Scheme).presheaf.stalk z) :=
    ringKrullDim_eq_of_ringEquiv
      (asIso (W.ι.stalkMap z)).commRingCatIsoToRingEquiv
  have hsec : ringKrullDim Γ(X, W) ≤ ringKrullDim Γ(Y, V) :=
    ring_dimension_le_of_integral (f.app V).hom (f.isIntegral_app V hV)
  have hdimW : topologicalKrullDim (W : Scheme) = ringKrullDim Γ(X, W) := by
    rw [affine_dimension_eq]
    exact ringKrullDim_eq_of_ringEquiv W.topIso.commRingCatIsoToRingEquiv
  have hdimV : topologicalKrullDim (V : Scheme) = ringKrullDim Γ(Y, V) := by
    rw [affine_dimension_eq]
    exact ringKrullDim_eq_of_ringEquiv V.topIso.commRingCatIsoToRingEquiv
  calc
    ringKrullDim (X.presheaf.stalk x) =
        ringKrullDim ((W : Scheme).presheaf.stalk z) := he
    _ ≤ topologicalKrullDim (W : Scheme) := stalk_dimension_le (X := (W : Scheme)) z
    _ = ringKrullDim Γ(X, W) := hdimW
    _ ≤ ringKrullDim Γ(Y, V) := hsec
    _ = topologicalKrullDim (V : Scheme) := hdimV.symm
    _ ≤ topologicalKrullDim Y := topologicalKrullDim_subspace_le Y (V : Set Y)

/-- Base change by an arbitrary algebraic field extension does not increase dimension. -/
theorem dimension_le_algebraic_baseChange
    (K L : Type u) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of K)) :
    topologicalKrullDim (pullback π (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u}) ≤
      topologicalKrullDim X := by
  haveI : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  exact dimension_le_of_integral (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap K L))))

lemma dimension_le_of_openCover {X : Scheme.{u}} (U : X.OpenCover) (d : WithBot ℕ∞)
    (h : ∀ i, topologicalKrullDim (U.X i) ≤ d) : topologicalKrullDim X ≤ d := by
  rw [dimension_eq_iSup_stalk]
  refine iSup_le fun x => ?_
  obtain ⟨i, y, rfl⟩ := U.exists_eq x
  have he : ringKrullDim (X.presheaf.stalk (U.f i y)) =
      ringKrullDim ((U.X i).presheaf.stalk y) :=
    ringKrullDim_eq_of_ringEquiv (asIso ((U.f i).stalkMap y)).commRingCatIsoToRingEquiv
  exact (he.trans_le (stalk_dimension_le (X := U.X i) y)).trans (h i)

end PhilipponIntegralDimension

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace PhilipponSmoothRelativeDimension

lemma dimension_eq_of_smoothOfRelativeDimension
    (K : Type u) [Field K] {X : Scheme.{u}} [Nonempty X]
    (f : X ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d f] :
    topologicalKrullDim X = (d : WithBot ℕ∞) := by
  letI : Smooth f := SmoothOfRelativeDimension.smooth d f
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, _hx, hclosed⟩ := nonempty_inter_closedPoints
    (X := X) Set.univ_nonempty isOpen_univ.isLocallyClosed
  apply le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f d)
  calc
    (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) :=
      (SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed K f d x hclosed).symm
    _ ≤ topologicalKrullDim X := PhilipponIntegralDimension.stalk_dimension_le x

/-- On a preconnected smooth source, the dimension of any one nonempty
actual fibre determines the relative dimension of the whole morphism. -/
theorem smoothOfRelativeDimension_of_fiber_dimension
    {X Y : Scheme.{u}} [PreconnectedSpace X] (f : X ⟶ Y) [Smooth f]
    (y : Y) [Nonempty (f.fiber y)] (d : ℕ)
    (hdim : topologicalKrullDim (f.fiber y) = (d : WithBot ℕ∞)) :
    SmoothOfRelativeDimension d f := by
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  letI : SmoothOfRelativeDimension n f := hn
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  letI : SmoothOfRelativeDimension n (f.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd f (Y.fromSpecResidueField y) inferInstance
  have hF := dimension_eq_of_smoothOfRelativeDimension
    (Y.residueField y) (f.fiberToSpecResidueField y) n
  have he : (n : WithBot ℕ∞) = (d : WithBot ℕ∞) := hF.symm.trans hdim
  have hnd : n = d := by exact_mod_cast he
  cases hnd
  exact hn

end PhilipponSmoothRelativeDimension

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits


namespace PhilipponExtComparison

universe u v u' v' w w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {Q : C} {P : D} (p : P ⟶ R.obj Q)

private theorem comparison_comp {M N : C} {n k m : ℕ} (x : Ext Q M n) (a : Ext M N k)
    (h : n + k = m) :
    comparison R p N m (x.comp a h) =
      (comparison R p M n x).comp (a.mapExactFunctor R) h := by
  change (Ext.mk₀ p).comp ((x.comp a h).mapExactFunctor R) (zero_add m) = _
  rw [Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc (Ext.mk₀ p) (x.mapExactFunctor R) (a.mapExactFunctor R)
    (zero_add n) h (by simpa using h)).symm

private theorem comparison_boundary {S : ShortComplex C} (hS : S.ShortExact)
    (n : ℕ) (x : Ext Q S.X₃ n) :
    comparison R p S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (comparison R p S.X₃ n x).comp (hS.map_of_exact R).extClass rfl := by
  rw [comparison_comp, Ext.mapExactFunctor_extClass]

private def post {A : Type*} [Category* A] [Abelian A] [HasExt A]
    (Z : A) (n : ℕ) {U V : A} (a : U ⟶ V) :=
  (Ext.mk₀ a).postcomp Z (add_zero n)

private theorem post_comm {U V : C} (a : U ⟶ V) (n : ℕ) :
    (post P n (R.map a)).comp (comparison R p U n) =
      (comparison R p V n).comp (post Q n a) :=
  AddMonoidHom.ext (fun x => (comparison_post R p a n x).symm)

private theorem boundary_comm {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    ((hS.map_of_exact R).extClass.postcomp P (rfl : n + 1 = n + 1)).comp
        (comparison R p S.X₃ n) =
      (comparison R p S.X₁ (n + 1)).comp (hS.extClass.postcomp Q rfl) :=
  AddMonoidHom.ext (fun x => (comparison_boundary R p hS n x).symm)

/-- Bijective comparison for all coefficients in degree zero implies
injective comparison in degree one. -/
theorem comparison_injective_one_of_zero [EnoughInjectives C]
    (h₀ : ∀ M, Function.Bijective (comparison R p M 0)) (M : C) :
    Function.Injective (comparison R p M 1) := by
  let i := Injective.ι M
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let hT := hS.map_of_exact R
  exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
    (post Q 0 S.g) (hS.extClass.postcomp Q (rfl : 0 + 1 = 1)) (post Q 1 S.f)
    (post P 0 (R.map S.g)) (hT.extClass.postcomp P (rfl : 0 + 1 = 1)) (post P 1 (R.map S.f))
    (comparison R p S.X₂ 0) (comparison R p S.X₃ 0)
    (comparison R p M 1) (comparison R p S.X₂ 1)
    (post_comm R p S.g 0) (boundary_comm R p hS 0) (post_comm R p S.f 1)
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' Q hS 0 1 rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' Q hS 0 1 rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' P hT 0 1 rfl))
    (h₀ S.X₂).2 (h₀ S.X₃).1
    (fun x y _ => (Ext.eq_zero_of_injective x).trans (Ext.eq_zero_of_injective y).symm)


end PhilipponExtComparison

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open PhilipponEtaleAcyclicCohomology (pullbackConstantIso)
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleSmallSite (pullbackSheaves)
open PhilipponKummerBaseChange (restrict_boundary sequenceComparison unitsComparison)
open PhilipponKummerCohomologyReduction (multiplication power_cohomology short_exact)
open PhilipponKummerSequence (power roots units)

namespace PhilipponCurvePicardComparison

universe u

/-- When both degree-two groups have prime order, a single class with
nonzero restriction proves that the canonical comparison is an isomorphism. -/
theorem bijective_restrict_two_of_prime_card {X T : Scheme.{u}} (a : T ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (p : ℕ) (hp : p.Prime)
    (hX : Nat.card (F.H 2) = p) (hT : Nat.card (((pullbackSheaves a).obj F).H 2) = p)
    (hne : ∃ x, restrict a F 2 x ≠ 0) :
    Function.Bijective (restrict a F 2) := by
  let f := restrict a F 2
  let : Fact (Nat.card (F.H 2)).Prime := ⟨by rwa [hX]⟩
  let : Finite (((pullbackSheaves a).obj F).H 2) :=
    Nat.finite_of_card_ne_zero (fun h0 => hp.ne_zero (hT.symm.trans h0))
  have hk : f.ker = ⊥ := by
    rcases f.ker.eq_bot_or_eq_top_of_prime_card with hb | ht
    · exact hb
    · obtain ⟨x, hx⟩ := hne
      exact (hx (show x ∈ f.ker from ht.symm ▸ AddSubgroup.mem_top x)).elim
  exact (Nat.bijective_iff_injective_and_card f).mpr ⟨f.ker_eq_bot_iff.mp hk, hX.trans hT.symm⟩

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] [Algebra K E]
variable {X T : Scheme.{u}}

/-- Given the two degree-two group orders, a line bundle whose restricted
units class has degree one suffices for bijectivity in degree two. -/
theorem bijective_constant_restrict_two_of_degree_one_class
    (r : X ⟶ Spec (.of K)) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)))
    (p : ℕ) (hp : p.Prime) (hinv : (p : K) ≠ 0)
    (hX : Nat.card ((roots X p).H 2) = p) (hT : Nat.card ((roots T p).H 2) = p)
    (degree : (units T).H 1 →+ ℤ) (x : (units X).H 1)
    (hx : degree (Sheaf.H.map (unitsComparison a) 1 (restrict a (units X) 1 x)) = 1) :
    Function.Bijective (restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod p)))) 2) := by
  have hinvE : (p : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact fun hz => hinv ((algebraMap K E).injective (hz.trans (map_zero _).symm))
  have huX : IsUnit (p : Γ(X, ⊤)) := by
    let f := (Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hinv).map f.hom
  have huT : IsUnit (p : Γ(T, ⊤)) := by
    let f := (Scheme.ΓSpecIso (.of E)).inv ≫ s.appTop
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hinvE).map f.hom
  let hSeqX := short_exact X p hp.ne_zero huX
  let hSeqT := short_exact T p hp.ne_zero huT
  let L := pullbackSheaves a
  let c := (sequenceComparison a p).τ₁
  have : IsIso c :=
    PhilipponKummerRootComparison.isIso_sequenceComparison_roots a r s h p hinv
  let cH := (Sheaf.functorH T.smallEtaleTopology 2).mapIso (asIso c)
  have hCard : Nat.card ((L.obj (roots X p)).H 2) = p :=
    (Nat.card_congr cH.addCommGroupIsoToAddEquiv.toEquiv).trans hT
  have hne : restrict a (roots X p) 2 (x.comp hSeqX.extClass rfl) ≠ 0 := by
    intro hz
    let y := Sheaf.H.map (unitsComparison a) 1 (restrict a (units X) 1 x)
    have hy : y.comp hSeqT.extClass rfl = 0 := by
      rw [← restrict_boundary a p hSeqX hSeqT 1 x, hz, map_zero]
    let Z₀ := (constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
    obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ Z₀ hSeqT y rfl hy
    change Sheaf.H.map (power T p) 1 t = y at ht
    rw [power_cohomology] at ht
    have hmul : p • t = y := ht
    have hinteger : (p : ℤ) * degree t = 1 := by
      have hd := (congrArg degree hmul).trans (show degree y = 1 from hx)
      simpa only [map_nsmul, nsmul_eq_mul] using hd
    have hdvd : (p : ℤ) ∣ (1 : ℤ) := ⟨degree t, hinteger.symm⟩
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hb := bijective_restrict_two_of_prime_card a (roots X p) p hp hX hCard ⟨_, hne⟩
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let e := (C.mapIso (PhilipponEtaleRootsConstant.coefficientIsoZMod p hinv)).symm ≪≫
    (PhilipponEtaleRootsConstant.constant_iso_of_isSepClosed r p hp.ne_zero huX).symm
  exact PhilipponEtaleComparisonRetract.bijective_restrict_of_retract a e.hom e.inv e.hom_inv_id 2 hb


theorem bijective_restrict_one_of_finite_units_model
    (r : X ⟶ Spec (.of K)) [IsProper r] (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)
    (n : ℕ) (hn : (n : K) ≠ 0) (A : Type u) [CommRing A] [Algebra K A] [Module.Finite K A]
    (hX : Nonempty ({x : (units X).H 1 // n • x = 0} ≃ (A →ₐ[K] K)))
    (hT : Nonempty ({x : (units T).H 1 // n • x = 0} ≃ (A →ₐ[K] E))) :
    Function.Bijective (restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod n)))) 1) := by
  let C := AddCommGrpCat.of (ULift.{u} (ZMod n))
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj C
  let G := (constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj C
  let P := pullbackSheaves a
  let : IsProper s := MorphismProperty.of_isPullback h.flip inferInstance
  have hnE : (n : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact fun hz => hn ((algebraMap K E).injective (hz.trans (map_zero _).symm))
  obtain ⟨eX⟩ := hX
  obtain ⟨eT⟩ := hT
  let kX := PhilipponKummerCohomologyReduction.degreeOneEquivTorsion r n hn
  let kT := PhilipponKummerCohomologyReduction.degreeOneEquivTorsion s n hnE
  let c : P.obj F ≅ G := (pullbackConstantIso a).app C
  let cH : (P.obj F).H 1 ≃ G.H 1 :=
    ((Sheaf.functorH T.smallEtaleTopology 1).mapIso c).addCommGroupIsoToAddEquiv.toEquiv
  obtain ⟨hfin, hpoints⟩ :=
    Algebra.finite_points_and_bijective_extend_points_of_isAlgClosed (K := K) (E := E) (A := A)
  let d := Equiv.ofBijective _ hpoints
  let toPointsX : F.H 1 ≃ (A →ₐ[K] K) := kX.toEquiv.trans eX
  let toPointsT : (P.obj F).H 1 ≃ (A →ₐ[K] K) := cH.trans (kT.toEquiv.trans (eT.trans d.symm))
  let : Finite (A →ₐ[K] K) := hfin
  let : Finite ((P.obj F).H 1) := Finite.of_injective toPointsT toPointsT.injective
  have hinj : Function.Injective (restrict a F 1) := by
    let : P.Additive := (PhilipponEtaleSmallSite.pullbackAdjunction a).left_adjoint_additive
    let : P.IsLeftAdjoint := (PhilipponEtaleSmallSite.pullbackAdjunction a).isLeftAdjoint
    unfold restrict
    exact PhilipponExtComparison.comparison_injective_one_of_zero P _
      (fun Q => PhilipponEtalePrimeTorsionComparison.bijective_restrict_zero a Q
        (AlgebraicGeometry.Scheme.isIso_etale_restrictGlobalSections_of_separably_closed_field_extension
          K E (algebraMap K E) r s a h Q)) F
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hinj, Nat.card_congr (toPointsX.trans toPointsT.symm)⟩

end PhilipponCurvePicardComparison

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponCurveKummerGroups (natCard_roots_two_of_degree subsingleton_roots_succ_of_units)
open PhilipponCurvePicardComparison (bijective_constant_restrict_two_of_degree_one_class
  bijective_restrict_one_of_finite_units_model)
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleSmallSite (pullbackSheaves)
open PhilipponKummerBaseChange (sequenceComparison unitsComparison)
open PhilipponKummerCohomologyReduction (multiplication)
open PhilipponKummerSequence (roots units)

namespace PhilipponEtaleSmoothCurveKummerReduction

universe u

/-- Comparison in all positive degrees follows from a finite model of
Picard torsion, the degree maps, and the vanishing of higher cohomology
of units. -/
theorem bijective_cyclic_succ_of_picard_and_units
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] [Algebra K E]
    {X T : Scheme.{u}} (r : X ⟶ Spec (.of K)) [IsProper r]
    (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)
    (p : ℕ) (hp : p.Prime) (hinv : (p : K) ≠ 0)
    (A : Type u) [CommRing A] [Algebra K A] [Module.Finite K A]
    (hX : Nonempty ({x : (units X).H 1 // p • x = 0} ≃ (A →ₐ[K] K)))
    (hT : Nonempty ({x : (units T).H 1 // p • x = 0} ≃ (A →ₐ[K] E)))
    (degreeX : (units X).H 1 →+ ℤ) (degreeT : (units T).H 1 →+ ℤ)
    (hsurX : Function.Surjective degreeX) (hsurT : Function.Surjective degreeT)
    (hdivX : ∀ x, degreeX x = 0 → ∃ y, p • y = x)
    (hdivT : ∀ x, degreeT x = 0 → ∃ y, p • y = x)
    (x : (units X).H 1)
    (hx : degreeT (Sheaf.H.map (unitsComparison a) 1 (restrict a (units X) 1 x)) = 1)
    (hvanX : ∀ n : ℕ, Subsingleton ((units X).H (n + 2)))
    (hvanT : ∀ n : ℕ, Subsingleton ((units T).H (n + 2))) (q : ℕ) :
    Function.Bijective (restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod p)))) (q + 1)) := by
  have hinvE : (p : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact fun hz => hinv ((algebraMap K E).injective (hz.trans (map_zero _).symm))
  have huX : IsUnit (p : Γ(X, ⊤)) := by
    let f := (Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hinv).map f.hom
  have huT : IsUnit (p : Γ(T, ⊤)) := by
    let f := (Scheme.ΓSpecIso (.of E)).inv ≫ s.appTop
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hinvE).map f.hom
  cases q with
  | zero => exact bijective_restrict_one_of_finite_units_model r s a h p hinv A hX hT
  | succ q =>
    cases q with
    | zero =>
      have : Subsingleton ((units X).H 2) := hvanX 0
      have : Subsingleton ((units T).H 2) := hvanT 0
      exact bijective_constant_restrict_two_of_degree_one_class r s a h.w.symm p hp hinv
        (natCard_roots_two_of_degree X p hp.ne_zero huX degreeX hsurX hdivX)
        (natCard_roots_two_of_degree T p hp.ne_zero huT degreeT hsurT hdivT) degreeT x hx
    | succ q =>
      let n := q + 3
      have : Subsingleton ((units X).H (q + 2)) := hvanX q
      have : Subsingleton ((units T).H (q + 2)) := hvanT q
      have : Subsingleton ((units X).H n) := hvanX (q + 1)
      have : Subsingleton ((units T).H n) := hvanT (q + 1)
      have : Subsingleton ((roots X p).H n) :=
        subsingleton_roots_succ_of_units X p (q + 2) hp.ne_zero huX
      have : Subsingleton ((roots T p).H n) :=
        subsingleton_roots_succ_of_units T p (q + 2) hp.ne_zero huT
      let c := (sequenceComparison a p).τ₁
      have : IsIso c :=
        PhilipponKummerRootComparison.isIso_sequenceComparison_roots a r s h.w.symm p hinv
      let iso := (Sheaf.functorH T.smallEtaleTopology n).mapIso (asIso c)
      let eqv := iso.addCommGroupIsoToAddEquiv
      have : Subsingleton (((pullbackSheaves a).obj (roots X p)).H n) :=
        ⟨fun y z => eqv.injective (Subsingleton.elim (α := (roots T p).H n) _ _)⟩
      have hb : Function.Bijective (restrict a (roots X p) n) :=
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
      let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
      let e := (C.mapIso (PhilipponEtaleRootsConstant.coefficientIsoZMod p hinv)).symm ≪≫
        (PhilipponEtaleRootsConstant.constant_iso_of_isSepClosed r p hp.ne_zero huX).symm
      exact PhilipponEtaleComparisonRetract.bijective_restrict_of_retract a e.hom e.inv e.hom_inv_id n hb

end PhilipponEtaleSmoothCurveKummerReduction

end

section

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (L E : Type u) [Field L] [IsAlgClosed L] [Field E] [IsAlgClosed E] (φ : L →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of L)) [IsProper r] [Smooth r]
    (hdim : topologicalKrullDim X ≤ 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (N : ℕ) (hN : N.Prime) (hNinv : (N : L) ≠ 0) (q : ℕ) :
    Function.Bijective (PhilipponEtalePrimeTorsionComparison.restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod N)))) (q + 1)) := by
  obtain ⟨n, hr⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace r
  let : SmoothOfRelativeDimension n r := hr
  have hdimX := PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension L r n
  have hn : n ≤ 1 := by
    have hn' : (n : WithBot ℕ∞) ≤ 1 := hdimX ▸ hdim
    exact_mod_cast hn'
  by_cases h0 : n = 0
  · have h0' : topologicalKrullDim X ≤ 0 := by rw [hdimX, h0, Nat.cast_zero]
    exact PhilipponEtaleFiniteModelFieldComparison.bijective_restrict_succ_of_dimension_le_zero
      φ r h0' s a h _ q
  have hn1 : n = 1 := by omega
  have h1 : topologicalKrullDim X = 1 := by simpa only [hn1, Nat.cast_one] using hdimX
  let : Algebra L E := φ.toAlgebra
  let : GeometricallyIntegral r := geometricallyIntegral_of_isAlgClosed r
  let : GeometricallyIntegral s := MorphismProperty.of_isPullback h.flip inferInstance
  let : IsIntegral T := GeometricallyIntegral.isIntegral_of_subsingleton s
  let : IsProper s := MorphismProperty.of_isPullback h.flip (inferInstance : IsProper r)
  let : Smooth s := MorphismProperty.of_isPullback h.flip (inferInstance : Smooth r)
  let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  let : SmoothOfRelativeDimension n s := MorphismProperty.of_isPullback h.flip hr
  have hdimT := (PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension E s n).trans
    (hdimX.symm.trans h1)
  obtain ⟨A, _, _, _, hA, hB⟩ := AlgebraicGeometry.Scheme.exists_finite_etale_units_torsion_model_of_smoothProperCurve L E φ r h1 s a h N hN hNinv
  obtain ⟨degreeX, degreeT, hsurX, hsurT, hdivX, hdivT, hcompat⟩ :=
    AlgebraicGeometry.Scheme.exists_compatible_etale_units_degrees_of_smoothProperCurve L E φ r h1 s a h N hN hNinv
  obtain ⟨x, hx⟩ := hsurX 1
  exact PhilipponEtaleSmoothCurveKummerReduction.bijective_cyclic_succ_of_picard_and_units
    r s a h N hN hNinv A hA hB degreeX degreeT hsurX hsurT hdivX hdivT
    x ((hcompat x).trans hx) (AlgebraicGeometry.Scheme.subsingleton_etale_units_H_succ_succ_of_smoothProperCurve L r h1) (AlgebraicGeometry.Scheme.subsingleton_etale_units_H_succ_succ_of_smoothProperCurve E s hdimT) q

end

end
