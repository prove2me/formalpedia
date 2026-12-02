-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.exists_compatible_etale_units_degrees_of_smoothProperCurve
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-12-02T17:23:54.617445+00:00
-- url     : https://prove2.me/submissions/e26bb7d4-4483-4614-b78a-00ebc53c02be
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_6d.hex_df.Thm_AlgebraicGeometry_Scheme_exists_compatible_etale_units_degreeMaps_of_smoothProperCurve
import Theorems.hex_ad.hex_a8.Thm_AlgebraicGeometry_Scheme_exists_etale_units_divisible_degree_kernel_of_smoothProperCurve
import Theorems.hex_2f.hex_95.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
import Theorems.hex_de.hex_78.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le
import Theorems.hex_cb.hex_52.Thm_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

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
noncomputable section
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

end


section
set_option autoImplicit false

open scoped TensorProduct

namespace PhilipponTensorProductOverAlgClosed

noncomputable section

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

private theorem repr_map_left {I A D : Type*}
    [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    (b : Module.Basis I k B) (f : A →ₐ[k] D) (x : A ⊗[k] B) (i : I) :
    (b.baseChange D).repr (Algebra.TensorProduct.map f (AlgHom.id k B) x) i =
      f ((b.baseChange A).repr x i) := by
  induction x with
  | zero => simp
  | tmul a y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- A nonzero finite-type algebra over an algebraically closed field has a rational point. -/
theorem exists_specialization [IsAlgClosed k] (D : Type*) [CommRing D] [Nontrivial D]
    [Algebra k D] [Algebra.FiniteType k D] : Nonempty (D →ₐ[k] k) := by
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal D) bot_ne_top
  let : m.IsMaximal := hm
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (D ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

/-- Over an algebraically closed field, the tensor product of a field extension
with any domain algebra is a domain. -/
theorem isDomain_tensorProduct [IsAlgClosed k] [IsDomain B]
    (A : Type*) [Field A] [Algebra k A] : IsDomain (A ⊗[k] B) := by
  classical
  have hn := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k A B
    (RingHom.injective _) (RingHom.injective _)
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, hn⟩
  intro x y hxy
  by_contra h
  push Not at h
  let I := Module.Free.ChooseBasisIndex k B
  let b : Module.Basis I k B := Module.Free.chooseBasis k B
  let fx := (b.baseChange A).repr x
  let fy := (b.baseChange A).repr y
  have nonzero_index {z : A ⊗[k] B} (hz : z ≠ 0) :
      ∃ i : I, (b.baseChange A).repr z i ≠ 0 := by
    by_contra h'
    push Not at h'
    apply hz ((b.baseChange A).repr.injective ?_)
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using h' i
  obtain ⟨i, hi⟩ := nonzero_index h.1
  obtain ⟨j, hj⟩ := nonzero_index h.2
  let s : Finset A := (fx.support.image fx ∪ fy.support.image fy) ∪ {(fx i)⁻¹, (fy j)⁻¹}
  let R := Algebra.adjoin k (s : Set A)
  let : Algebra.FiniteType k R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have hmem (g : I →₀ A) (hg : g.support.image g ⊆ s) (a : I) : g a ∈ R := by
    by_cases ha : a ∈ g.support
    · exact Algebra.subset_adjoin (hg (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    · simpa only [Finsupp.notMem_support_iff.mp ha] using R.zero_mem
  have hxs : fx.support.image fx ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hys : fy.support.image fy ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  let liftCoeffs (g : I →₀ A) (hg : g.support.image g ⊆ s) : I →₀ R :=
    Finsupp.onFinset g.support (fun a => ⟨g a, hmem g hg a⟩)
      (fun a ha => Finsupp.mem_support_iff.mpr fun ha' => ha (Subtype.ext ha'))
  let X := (b.baseChange R).repr.symm (liftCoeffs fx hxs)
  let Y := (b.baseChange R).repr.symm (liftCoeffs fy hys)
  have hX : (b.baseChange R).repr X = liftCoeffs fx hxs := (b.baseChange R).repr.apply_symm_apply _
  have hY : (b.baseChange R).repr Y = liftCoeffs fy hys := (b.baseChange R).repr.apply_symm_apply _
  let ι := Algebra.TensorProduct.map R.val (AlgHom.id k B)
  have he (z : R ⊗[k] B) (a : I) :
      (b.baseChange A).repr (ι z) a = ((b.baseChange R).repr z a : A) :=
    repr_map_left b R.val z a
  have hι : Function.Injective ι := by
    intro u v huv
    apply (b.baseChange R).repr.injective
    ext a
    exact (he u a).symm.trans ((congrArg (fun z => (b.baseChange A).repr z a) huv).trans (he v a))
  have hx : ι X = x := by
    apply (b.baseChange A).repr.injective
    ext a
    rw [he, hX]
    rfl
  have hy : ι Y = y := by
    apply (b.baseChange A).repr.injective
    ext a
    rw [he, hY]
    rfl
  have hXY : X * Y = 0 := hι (by rw [map_mul, map_zero, hx, hy, hxy])
  obtain ⟨τ⟩ := exists_specialization (k := k) R
  let ψ := Algebra.TensorProduct.map τ (AlgHom.id k B)
  have unit_specializes (a : R) (ha : (a : A) ≠ 0) (ha' : (a : A)⁻¹ ∈ R) : τ a ≠ 0 := by
    let inv : R := ⟨(a : A)⁻¹, ha'⟩
    have e : a * inv = 1 := Subtype.ext (mul_inv_cancel₀ ha)
    have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨inv, e⟩
    exact (hu.map τ).ne_zero
  have specialize_nonzero (g : I →₀ A) (hg : g.support.image g ⊆ s)
      (z : R ⊗[k] B) (hz : (b.baseChange R).repr z = liftCoeffs g hg)
      (a : I) (ha : g a ≠ 0) (ha' : (g a)⁻¹ ∈ R) : ψ z ≠ 0 := by
    intro hzero
    have e := repr_map_left b τ z a
    rw [show Algebra.TensorProduct.map τ (AlgHom.id k B) z = 0 from hzero,
      map_zero, Finsupp.zero_apply, hz] at e
    exact unit_specializes _ ha ha' e.symm
  have hxi : (fx i)⁻¹ ∈ R :=
    Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hyj : (fy j)⁻¹ ∈ R :=
    Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
  let e := Algebra.TensorProduct.lid k B
  have hzero : e (ψ X) * e (ψ Y) = 0 := by
    rw [← map_mul, ← map_mul, hXY, map_zero, map_zero]
  exact mul_ne_zero
    (fun hzero => specialize_nonzero fx hxs X hX i hi hxi (e.injective (hzero.trans (map_zero e).symm)))
    (fun hzero => specialize_nonzero fy hys Y hY j hj hyj (e.injective (hzero.trans (map_zero e).symm)))
    hzero

end

end PhilipponTensorProductOverAlgClosed
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace PhilipponIntegralFieldExtension

universe u

/-- An extension field of an algebraically closed field is geometrically integral. -/
theorem geometricallyIntegral_specMap {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (φ : K →+* E) : GeometricallyIntegral (Spec.map (CommRingCat.ofHom φ)) := by
  constructor
  intro L _ z T a b h
  let : Algebra K E := φ.toAlgebra
  let ψ := (Spec.preimage z).hom
  let : Algebra K L := ψ.toAlgebra
  have hz : Spec.map (CommRingCat.ofHom (algebraMap K L)) = z := Spec.map_preimage z
  let : IsDomain (E ⊗[K] L) := PhilipponTensorProductOverAlgClosed.isDomain_tensorProduct E
  have h' : IsPullback a b (Spec.map (CommRingCat.ofHom (algebraMap K E)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := hz.symm ▸ h
  let e := h'.isoPullback ≪≫ pullbackSpecIso K E L
  exact IsIntegral.of_isIso e.inv

/-- Flatness makes the generic fiber dense. With geometrically integral
fibers over an integral, locally Noetherian base, the source is integral. -/
theorem isIntegral_of_flat {X Y : Scheme.{u}} (a : Y ⟶ X) [IsIntegral X]
    [IsLocallyNoetherian X] [Flat a] [GeometricallyIntegral a] : IsIntegral Y := by
  have : IsReduced Y := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian a
  let η := genericPoint X
  let j := a.fiberι η
  have hη : IsGenericPoint η Set.univ := genericPoint_spec X
  have hd : DenseRange j := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro y
    obtain ⟨z, hzy, hz⟩ := Flat.generalizingMap a (hη.specializes (Set.mem_univ (a y)))
    have hz' : z ∈ Set.range j := (a.range_fiberι η).ge hz
    exact hzy.mem_closed isClosed_closure (subset_closure hz')
  have hir : IsIrreducible (Set.range j) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (a.fiber η)).image j j.continuous.continuousOn
  have : IrreducibleSpace Y := by
    apply (irreducibleSpace_def Y).mpr
    change IsIrreducible (Set.univ : Set Y)
    rw [← hd.closure_range]
    exact hir.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- An integral finite-type scheme over an algebraically closed field stays
integral after any field extension. -/
theorem isIntegral_of_baseChange {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (φ : K →+* E) {X Y : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K))
    [LocallyOfFiniteType r] (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r) : IsIntegral Y := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian r
  let : GeometricallyIntegral (Spec.map (CommRingCat.ofHom φ)) := geometricallyIntegral_specMap φ
  let : GeometricallyIntegral a := MorphismProperty.of_isPullback h inferInstance
  let : Flat a := MorphismProperty.of_isPullback h
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
  exact isIntegral_of_flat a

/-- The dimension of a smooth integral scheme over an algebraically closed
field is unchanged by any field extension. -/
theorem dimension_eq_of_smooth_baseChange {K E : Type u} [Field K] [IsAlgClosed K] [Field E]
    (φ : K →+* E) {X Y : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K))
    [Smooth r] (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  let : IsIntegral Y := isIntegral_of_baseChange φ r s a h
  obtain ⟨n, hr⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace r
  let : SmoothOfRelativeDimension n r := hr
  let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  let : SmoothOfRelativeDimension n s := MorphismProperty.of_isPullback h.flip hr
  exact (PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension E s n).trans
    (PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension K r n).symm

end PhilipponIntegralFieldExtension
end


section
set_option autoImplicit false

namespace PhilipponDivisibleDegreeKernel

private theorem restrict_eq_zero {A : Type*} [AddCommGroup A] (p : ℕ) (hp : 1 < p)
    (d₀ d : A →+ ℤ) (hdiv : ∀ x, d₀ x = 0 → ∃ y, p • y = x) :
    ∀ x, d₀ x = 0 → d x = 0 := by
  suffices H : ∀ n : ℕ, ∀ x, (d x).natAbs = n → d₀ x = 0 → d x = 0 by
    exact fun x hx => H (d x).natAbs x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hnx hx
    obtain ⟨y, hy⟩ := hdiv x hx
    have h₀ : (p : ℤ) * d₀ y = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, hy, hx]
    have hp₀ : (p : ℤ) ≠ 0 := by omega
    have hy₀ : d₀ y = 0 := (mul_eq_zero.mp h₀).resolve_left hp₀
    have h₁ : (p : ℤ) * d y = d x := by rw [← nsmul_eq_mul, ← map_nsmul, hy]
    by_contra hne
    have hv : 0 < (d y).natAbs := by
      rw [Nat.pos_iff_ne_zero, Int.natAbs_ne_zero]
      exact fun he => hne (h₁.symm.trans (by simp [he]))
    have hn : n = p * (d y).natAbs := by
      rw [← hnx, ← h₁, Int.natAbs_mul, Int.natAbs_natCast]
    have hlt : (d y).natAbs < n := by
      rw [hn]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp hv
    exact hne (h₁.symm.trans (by simp [ih _ hlt y rfl hy₀]))

/-- If the kernel of a surjective degree map to the integers is divisible by
`p > 1`, then the kernel of any surjective degree map has the same property. -/
theorem divisible_of_other {A : Type*} [AddCommGroup A] (p : ℕ) (hp : 1 < p)
    (d₀ d : A →+ ℤ) (h₀ : Function.Surjective d₀) (h : Function.Surjective d)
    (hdiv : ∀ x, d₀ x = 0 → ∃ y, p • y = x) :
    ∀ x, d x = 0 → ∃ y, p • y = x := by
  obtain ⟨t, ht⟩ := h₀ 1
  have he (x : A) : d x = d₀ x * d t := by
    have hx : d₀ (x - d₀ x • t) = 0 := by rw [map_sub, map_zsmul, ht, Int.zsmul_eq_mul, mul_one, sub_self]
    have hh := restrict_eq_zero p hp d₀ d hdiv _ hx
    rwa [map_sub, map_zsmul, Int.zsmul_eq_mul, sub_eq_zero] at hh
  have ht' : d t ≠ 0 := by
    obtain ⟨x, hx⟩ := h 1
    intro hz
    rw [he x, hz, mul_zero] at hx
    exact zero_ne_one hx
  intro x hx
  apply hdiv x
  rw [he x] at hx
  exact (mul_eq_zero.mp hx).resolve_right ht'

end PhilipponDivisibleDegreeKernel
end


end

section
open PhilipponKummerSequence (units)

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (K E : Type u) [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] (φ : K →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r]
    (hdim : topologicalKrullDim X = 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (p : ℕ) (hp : p.Prime) (hinv : (p : K) ≠ 0) :
    ∃ (degreeX : (units X).H 1 →+ ℤ) (degreeT : (units T).H 1 →+ ℤ),
      Function.Surjective degreeX ∧ Function.Surjective degreeT ∧
      (∀ x, degreeX x = 0 → ∃ y, p • y = x) ∧
      (∀ x, degreeT x = 0 → ∃ y, p • y = x) ∧
      ∀ x, degreeT (Sheaf.H.map (PhilipponKummerBaseChange.unitsComparison a) 1
        (PhilipponEtalePrimeTorsionComparison.restrict a (units X) 1 x)) = degreeX x := by
  obtain ⟨dx, dy, hx, hy, hxy⟩ := AlgebraicGeometry.Scheme.exists_compatible_etale_units_degreeMaps_of_smoothProperCurve K E φ r hdim s a h
  obtain ⟨cx, hcx, hdivx⟩ := AlgebraicGeometry.Scheme.exists_etale_units_divisible_degree_kernel_of_smoothProperCurve K r hdim p hp hinv
  let : Algebra K E := φ.toAlgebra
  let : IsIntegral T := PhilipponIntegralFieldExtension.isIntegral_of_baseChange φ r s a h
  let : IsProper s := MorphismProperty.of_isPullback h.flip (inferInstance : IsProper r)
  let : Smooth s := MorphismProperty.of_isPullback h.flip (inferInstance : Smooth r)
  have hdimT := (PhilipponIntegralFieldExtension.dimension_eq_of_smooth_baseChange φ r s a h).trans hdim
  have hinvE : (p : E) ≠ 0 := by
    rw [← map_natCast φ]
    exact fun he => hinv (φ.injective (he.trans (map_zero φ).symm))
  obtain ⟨cy, hcy, hdivy⟩ := AlgebraicGeometry.Scheme.exists_etale_units_divisible_degree_kernel_of_smoothProperCurve E s hdimT p hp hinvE
  exact ⟨dx, dy, hx, hy,
    PhilipponDivisibleDegreeKernel.divisible_of_other p hp.one_lt cx dx hcx hx hdivx,
    PhilipponDivisibleDegreeKernel.divisible_of_other p hp.one_lt cy dy hcy hy hdivy, hxy⟩
end

