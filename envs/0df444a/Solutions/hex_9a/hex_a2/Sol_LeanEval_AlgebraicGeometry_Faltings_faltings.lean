-- Prove2me | solution 1 for LeanEval.AlgebraicGeometry.Faltings.faltings
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T22:01:18.671907+00:00
-- url     : https://prove2.me/submissions/fc6e9db7-be70-49ec-a730-cc698ac96994

import Mathlib
import Definitions.hex_61.hex_d3.Def_LeanEval_AlgebraicGeometry_Faltings_Places
import Definitions.hex_2f.hex_07.Def_LeanEval_AlgebraicGeometry_Faltings_Adeles
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Theorems.hex_ea.hex_9e.Thm_OAI_NumberTheory_Vojta_strong_bombieri_lang
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
import Theorems.hex_9f.hex_c7.Thm_AlgebraicCurve_CurveModel_exists_comp_toBase_eq_id_and_base_closedPoint_eq_of_deg_eq_one
import Theorems.hex_4f.hex_e3.Thm_AlgebraicCurve_Place_exists_of_valuationSubring
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_5b.hex_ad.Thm_LeanEval_AlgebraicGeometry_Faltings_finite_setOf_place_notMem
import Theorems.hex_17.hex_8e.Thm_P2M_Dup_AlgebraicCurve_Place_mem_iff_adicValuation_le_one
import Theorems.hex_d0.hex_2d.Thm_GlobalTheory_GeomConnFn_geometricallyConnected_of_algClosed_in_functionField
import Theorems.hex_69.hex_66.Thm_GlobalTheory_ProperCurve_isProjOver_of_isProper
import Theorems.hex_b5.hex_1b.Thm_AlgebraicGeometry_geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace
import Theorems.hex_a9.hex_b3.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_90.hex_fb.Thm_AlgebraicGeometry_geometricallyIntegral_of_forall_isAlgClosed_isIntegral_pullback
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_de.hex_78.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le
import Theorems.hex_71.hex_1d.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_le_topologicalKrullDim
import Theorems.hex_0d.hex_22.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk
import Theorems.hex_36.hex_c6.Thm_AlgebraicCurve_exists_isAffineOpen_sup_eq_top
import Theorems.hex_61.hex_0a.Thm_AlgebraicCurve_isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_22.hex_37.Thm_AlgebraicCurve_finiteDimensional_lSpace_zero
import Theorems.hex_5c.hex_1d.Thm_AlgebraicCurve_exists_linearEquiv_adeleSpaceQuot_H1
import Theorems.hex_7e.hex_3a.Thm_AlgebraicCurve_riemannGenusBounded_of_indexFinite
import Theorems.hex_94.hex_08.Thm_AlgebraicCurve_exists_riemannGenusReachedAt_of_bounded
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_32.hex_36.Thm_AlgebraicCurve_finite_H0_H1_structureSheaf_of_smoothProperCurve
import Theorems.hex_18.hex_79.Thm_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_cechDiff_baseChange_of_isAlgClosed
import Theorems.hex_54.hex_10.Thm_AlgebraicCurve_finite_and_finrank_kaehlerSections_H0_eq_genusFF_of_isAlgClosed
import Theorems.hex_c5.hex_71.Thm_AlgebraicGeometry_Scheme_Hom_kaehlerToSections_bijective_of_isAffineOpen
import Theorems.hex_4e.hex_fa.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_of_isProper
import Theorems.hex_f5.hex_a4.Thm_AlgebraicGeometry_Scheme_Hom_isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension
import Theorems.hex_b1.hex_69.Thm_AlgebraicGeometry_Scheme_Modules_isLocallyFreeOfRank_one_iff_isInvertible
import Theorems.hex_44.hex_38.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor
import Theorems.hex_cd.hex_12.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn
import Theorems.hex_1f.hex_ba.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorPowSection

section
set_option autoImplicit false
open LeanEval.AlgebraicGeometry.Faltings
namespace FaltingsBridge.PartA
universe u v u' v'
/-- Compatible ring isomorphisms of the two layers of a pair `K ⊆ F`. -/
structure Compat (K : Type u) (F : Type v) (K' : Type u') (F' : Type v')
    [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F'] where
  eK : K ≃+* K'
  eF : F ≃+* F'
  comm : ∀ x, eF (algebraMap K F x) = algebraMap K' F' (eK x)

end FaltingsBridge.PartA
end

section
set_option autoImplicit false
open LeanEval.AlgebraicGeometry.Faltings
namespace FaltingsBridge.PartA
universe u v u' v'
variable {K : Type u} {F : Type v} {K' : Type u'} {F' : Type v'}
  [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
namespace Compat
/-- The inverse compatible pair. -/
def symm (c : Compat K F K' F') : Compat K' F' K F where
  eK := c.eK.symm
  eF := c.eF.symm
  comm x := by
    apply c.eF.injective
    rw [c.comm]
    simp

theorem symm_symm (c : Compat K F K' F') : c.symm.symm = c := rfl

/-- The image of a subalgebra. -/
def mapSubalg (c : Compat K F K' F') (S : Subalgebra K F) : Subalgebra K' F' :=
  { S.toSubring.map c.eF.toRingHom with
    algebraMap_mem' := fun r => by
      refine ⟨algebraMap K F (c.eK.symm r), S.algebraMap_mem _, ?_⟩
      simp [c.comm] }

theorem mem_mapSubalg (c : Compat K F K' F') (S : Subalgebra K F) (x : F') :
    x ∈ c.mapSubalg S ↔ c.eF.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

/-- The transport of a place. -/
def mapPlace (c : Compat K F K' F') (v : Place K F) : Place K' F' where
  toValuationSubalgebra :=
    { c.mapSubalg v.toSubalgebra with
      neg_mem' := fun {x} hx => by
        rw [Subalgebra.mem_carrier, mem_mapSubalg] at hx ⊢
        simpa using neg_mem hx
      mem_or_inv_mem' := fun x => by
        simp only [Subalgebra.mem_carrier, mem_mapSubalg, map_inv₀]
        exact v.mem_or_inv_mem' _ }
  ne_top := fun h => by
    apply v.ne_top
    rw [eq_top_iff]
    intro x _
    have h' : c.mapSubalg v.toSubalgebra = ⊤ := h
    have : c.eF x ∈ c.mapSubalg v.toSubalgebra := by rw [h']; trivial
    simpa [mem_mapSubalg] using this

theorem mem_mapPlace (c : Compat K F K' F') (v : Place K F) (x : F') :
    x ∈ c.mapPlace v ↔ c.eF.symm x ∈ v := mem_mapSubalg c _ x

theorem mapPlace_symm_mapPlace (c : Compat K F K' F') (v : Place K F) :
    c.symm.mapPlace (c.mapPlace v) = v := by
  ext x
  show x ∈ c.symm.mapPlace (c.mapPlace v) ↔ x ∈ v
  rw [mem_mapPlace, mem_mapPlace]
  simp [Compat.symm]

theorem mapPlace_injective (c : Compat K F K' F') : Function.Injective c.mapPlace :=
  Function.LeftInverse.injective c.mapPlace_symm_mapPlace

theorem mapPlace_surjective (c : Compat K F K' F') : Function.Surjective c.mapPlace :=
  fun w => ⟨c.symm.mapPlace w, c.symm.mapPlace_symm_mapPlace w⟩

/-- The induced map on adeles. -/
def adeleFun (c : Compat K F K' F') (x : Adele K F) : Adele K' F' :=
  RestrictedProduct.mapAlong (fun _ : Place K F => F) (fun _ : Place K' F' => F')
    c.symm.mapPlace c.symm.mapPlace_injective.tendsto_cofinite (fun _ y => c.eF y)
    (Filter.Eventually.of_forall fun j y hy => by
      have := (mem_mapPlace c.symm j y).1 hy
      simpa [Compat.symm] using this) x

theorem adeleFun_apply (c : Compat K F K' F') (x : Adele K F) (w : Place K' F') :
    c.adeleFun x w = c.eF (x (c.symm.mapPlace w)) := rfl

theorem adeleFun_symm_adeleFun (c : Compat K F K' F') (x : Adele K F) :
    c.symm.adeleFun (c.adeleFun x) = x := by
  ext v
  rw [adeleFun_apply, adeleFun_apply, symm_symm, mapPlace_symm_mapPlace]
  simp [Compat.symm]

theorem adeleFun_apply_mapPlace (c : Compat K F K' F') (x : Adele K F) (v : Place K F) :
    c.adeleFun x (c.mapPlace v) = c.eF (x v) := by
  rw [adeleFun_apply, mapPlace_symm_mapPlace]

/-- The additive equivalence of adele groups. -/
def adeleEquiv (c : Compat K F K' F') : Adele K F ≃+ Adele K' F' where
  toFun := c.adeleFun
  invFun := c.symm.adeleFun
  left_inv := c.adeleFun_symm_adeleFun
  right_inv := fun y => c.symm.adeleFun_symm_adeleFun y
  map_add' x y := by
    ext w
    simp only [adeleFun_apply]
    exact map_add c.eF _ _

theorem adeleEquiv_smul (c : Compat K F K' F') (k : K) (x : Adele K F) :
    c.adeleEquiv (k • x) = c.eK k • c.adeleEquiv x := by
  ext w
  show c.eF ((k • x) (c.symm.mapPlace w)) = (c.eK k • c.adeleFun x) w
  show c.eF (k • x (c.symm.mapPlace w)) = c.eK k • c.eF (x (c.symm.mapPlace w))
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, c.comm]

theorem adeleEquiv_mem_integral (c : Compat K F K' F') (x : Adele K F) :
    c.adeleEquiv x ∈ integralAdele K' F' ↔ x ∈ integralAdele K F := by
  constructor
  · intro h v
    have := h (c.mapPlace v)
    change c.adeleFun x (c.mapPlace v) ∈ c.mapPlace v at this
    rw [adeleFun_apply_mapPlace, mem_mapPlace] at this
    simpa using this
  · intro h w
    obtain ⟨v, rfl⟩ := c.mapPlace_surjective w
    change c.adeleFun x (c.mapPlace v) ∈ c.mapPlace v
    rw [adeleFun_apply_mapPlace, mem_mapPlace]
    simpa using h v

theorem adeleEquiv_mem_principal (c : Compat K F K' F') (x : Adele K F) :
    c.adeleEquiv x ∈ Adele.principal K' F' ↔ x ∈ Adele.principal K F := by
  constructor
  · intro h v w
    have := h (c.mapPlace v) (c.mapPlace w)
    change c.adeleFun x (c.mapPlace v) = c.adeleFun x (c.mapPlace w) at this
    rw [adeleFun_apply_mapPlace, adeleFun_apply_mapPlace] at this
    exact c.eF.injective this
  · intro h v w
    obtain ⟨v, rfl⟩ := c.mapPlace_surjective v
    obtain ⟨w, rfl⟩ := c.mapPlace_surjective w
    change c.adeleFun x (c.mapPlace v) = c.adeleFun x (c.mapPlace w)
    rw [adeleFun_apply_mapPlace, adeleFun_apply_mapPlace, h v w]

theorem adeleEquiv_symm_apply (c : Compat K F K' F') (x : Adele K F) :
    c.symm.adeleEquiv (c.adeleEquiv x) = x := c.adeleFun_symm_adeleFun x

theorem adeleEquiv_mem_sup_aux (c : Compat K F K' F') (x : Adele K F)
    (hx : x ∈ integralAdele K F ⊔ Adele.principal K F) :
    c.adeleEquiv x ∈ integralAdele K' F' ⊔ Adele.principal K' F' := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  exact Submodule.mem_sup.2 ⟨c.adeleEquiv y, (c.adeleEquiv_mem_integral y).2 hy,
    c.adeleEquiv z, (c.adeleEquiv_mem_principal z).2 hz, (map_add c.adeleEquiv y z).symm⟩

theorem adeleEquiv_mem_sup (c : Compat K F K' F') (x : Adele K F) :
    c.adeleEquiv x ∈ integralAdele K' F' ⊔ Adele.principal K' F' ↔
      x ∈ integralAdele K F ⊔ Adele.principal K F := by
  refine ⟨fun h => ?_, c.adeleEquiv_mem_sup_aux x⟩
  have := c.symm.adeleEquiv_mem_sup_aux _ h
  rwa [adeleEquiv_symm_apply] at this

/-- The additive equivalence of the adele quotients. -/
def quotEquiv (c : Compat K F K' F') :
    (Adele K F ⧸ integralAdele K F ⊔ Adele.principal K F) ≃+
      (Adele K' F' ⧸ integralAdele K' F' ⊔ Adele.principal K' F') :=
  QuotientAddGroup.congr (integralAdele K F ⊔ Adele.principal K F).toAddSubgroup
    (integralAdele K' F' ⊔ Adele.principal K' F').toAddSubgroup c.adeleEquiv (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (c.adeleEquiv_mem_sup x).2 hx
      · intro hy
        exact ⟨c.symm.adeleEquiv y, (c.symm.adeleEquiv_mem_sup y).2 hy,
          c.symm.adeleEquiv_symm_apply y⟩)

theorem quotEquiv_smul (c : Compat K F K' F') (k : K)
    (q : Adele K F ⧸ integralAdele K F ⊔ Adele.principal K F) :
    c.quotEquiv (k • q) = c.eK k • c.quotEquiv q := by
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (c.adeleEquiv_smul k x)

theorem genus_eq (c : Compat K F K' F') [BundledFunctionField K F] [BundledFunctionField K' F'] :
    genus K F = genus K' F' := by
  unfold genus
  have := lift_rank_eq_of_equiv_equiv c.eK c.quotEquiv c.eK.bijective c.quotEquiv_smul
  have h2 := congrArg Cardinal.toNat this
  simpa [Module.finrank] using h2

/-- The ring isomorphism of valuation rings of a place and its transport. -/
def valEquiv (c : Compat K F K' F') (v : Place K F) : v ≃+* c.mapPlace v where
  toFun x := ⟨c.eF x, by rw [mem_mapPlace]; simpa using x.2⟩
  invFun y := ⟨c.eF.symm y, (mem_mapPlace c v _).1 y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem valEquiv_smul (c : Compat K F K' F') (v : Place K F) (k : K) (x : v) :
    c.valEquiv v (k • x) = c.eK k • c.valEquiv v x := by
  ext
  show c.eF ((k • x : v) : F) = ((c.eK k • c.valEquiv v x : c.mapPlace v) : F')
  rw [SetLike.val_smul, SetLike.val_smul, Algebra.smul_def, Algebra.smul_def, map_mul, c.comm]
  rfl

theorem residue_smul_aux (c : Compat K F K' F') (v : Place K F) (k : K)
    (r : IsLocalRing.ResidueField v) :
    IsLocalRing.ResidueField.mapEquiv (c.valEquiv v) (k • r) =
      c.eK k • IsLocalRing.ResidueField.mapEquiv (c.valEquiv v) r := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  have h1 : k • IsLocalRing.residue v x = IsLocalRing.residue v (k • x) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  have h2 : c.eK k • IsLocalRing.residue (c.mapPlace v) (c.valEquiv v x) =
      IsLocalRing.residue (c.mapPlace v) (c.eK k • c.valEquiv v x) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  have h3 : ∀ y : v, IsLocalRing.ResidueField.mapEquiv (c.valEquiv v)
      (IsLocalRing.residue v y) = IsLocalRing.residue (c.mapPlace v) (c.valEquiv v y) :=
    fun _ => rfl
  rw [h1, h3, h3, h2, valEquiv_smul]

theorem rank_residue_eq_one (c : Compat K F K' F') (v : Place K F)
    (h : Module.rank K (IsLocalRing.ResidueField v) = 1) :
    Module.rank K' (IsLocalRing.ResidueField (c.mapPlace v)) = 1 := by
  have := lift_rank_eq_of_equiv_equiv c.eK (IsLocalRing.ResidueField.mapEquiv (c.valEquiv v)).toAddEquiv
    c.eK.bijective (c.residue_smul_aux v)
  rw [h] at this
  simpa using this.symm

/-- Transport of the finiteness statement. -/
theorem finite_of_compat (c : Compat K F K' F') [BundledFunctionField K F]
    [BundledFunctionField K' F']
    (h0 : 2 ≤ genus K' F' → {w : Place K' F' | Module.rank K' (IsLocalRing.ResidueField w) = 1}.Finite)
    (h : 2 ≤ genus K F) :
    {v : Place K F | Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite := by
  have hfin := h0 (c.genus_eq ▸ h)
  refine Set.Finite.of_finite_image (f := c.mapPlace) (hfin.subset ?_) c.mapPlace_injective.injOn
  rintro _ ⟨v, hv, rfl⟩
  exact c.rank_residue_eq_one v hv

/-- The induced ring map on rational function fields (from the primed to the unprimed side). -/
noncomputable def ratMap (c : Compat K F K' F') : RatFunc K' →+* RatFunc K :=
  RatFunc.mapRingHom (Polynomial.mapRingHom c.eK.symm.toRingHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ c.eK.symm.injective))

theorem ratMap_algebraMap_poly (c : Compat K F K' F') (p : Polynomial K') :
    c.ratMap (algebraMap (Polynomial K') (RatFunc K') p) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.map c.eK.symm.toRingHom p) := by
  have := RatFunc.map_apply_div (Polynomial.mapRingHom c.eK.symm.toRingHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ c.eK.symm.injective)) p 1
  simp only [map_one, div_one] at this
  exact this

theorem ratMap_algebraMap (c : Compat K F K' F') (x : K') :
    c.ratMap (algebraMap K' (RatFunc K') x) = algebraMap K (RatFunc K) (c.eK.symm x) := by
  rw [IsScalarTower.algebraMap_apply K' (Polynomial K') (RatFunc K'), ratMap_algebraMap_poly,
    IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
  simp

theorem ratMap_surjective (c : Compat K F K' F') : Function.Surjective c.ratMap := by
  intro r
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
  refine ⟨algebraMap (Polynomial K') (RatFunc K') (Polynomial.map c.eK.toRingHom a) /
    algebraMap (Polynomial K') (RatFunc K') (Polynomial.map c.eK.toRingHom b), ?_⟩
  rw [map_div₀, ratMap_algebraMap_poly, ratMap_algebraMap_poly, Polynomial.map_map,
    Polynomial.map_map]
  simp

/-- The `RatFunc K'`-algebra structure on `F'`, transported from `F`. -/
noncomputable def algRat (c : Compat K F K' F') [BundledFunctionField K F] :
    Algebra (RatFunc K') F' :=
  RingHom.toAlgebra (c.eF.toRingHom.comp ((algebraMap (RatFunc K) F).comp c.ratMap))

theorem finite_aux (c : Compat K F K' F') [BundledFunctionField K F] :
    letI := c.algRat
    FiniteDimensional (RatFunc K') F' := by
  classical
  letI := c.algRat
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := RatFunc K) (M := F))
  choose g hg using c.ratMap_surjective
  refine ⟨⟨s.image c.eF, ?_⟩⟩
  rw [eq_top_iff]
  intro y' _
  have hy : c.eF.symm y' ∈ Submodule.span (RatFunc K) (s : Set F) := by rw [hs]; trivial
  obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).1 hy
  have key : y' = ∑ i ∈ s, g (f i) • c.eF i := by
    apply c.eF.symm.injective
    rw [← hf.2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rw [RingEquiv.symm_apply_apply]
    congr 1
    show _ = c.eF.symm (c.eF (algebraMap (RatFunc K) F (c.ratMap (g (f i)))))
    rw [hg, RingEquiv.symm_apply_apply]
  rw [key]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)

/-- The transported bundled function field structure. -/
noncomputable def bundled (c : Compat K F K' F') [BundledFunctionField K F] :
    BundledFunctionField K' F' :=
  letI := c.algRat
  haveI : IsScalarTower K' (RatFunc K') F' := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap K' F' x = c.eF (algebraMap (RatFunc K) F (c.ratMap (algebraMap K' (RatFunc K') x)))
    rw [ratMap_algebraMap, ← IsScalarTower.algebraMap_apply, c.comm]
    simp
  haveI : FiniteDimensional (RatFunc K') F' := c.finite_aux
  { }

end Compat
end FaltingsBridge.PartA
end

section
set_option autoImplicit false
open LeanEval.AlgebraicGeometry.Faltings
namespace FaltingsBridge.PartA
universe u v u' v'
variable {K : Type u} {F : Type v} {K' : Type u'} {F' : Type v'}
  [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
/-- The pair `Shrink K ⊆ Shrink F` as an algebra. -/
noncomputable def shrinkAlgebra (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    [Small.{0} K] [Small.{0} F] : Algebra (Shrink.{0} K) (Shrink.{0} F) :=
  RingHom.toAlgebra
    (((Shrink.ringEquiv F).symm : F ≃+* Shrink.{0} F).toRingHom.comp
      ((algebraMap K F).comp (Shrink.ringEquiv K).toRingHom))

noncomputable def shrinkCompat (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    [Small.{0} K] [Small.{0} F] :
    letI := shrinkAlgebra K F
    Compat K F (Shrink.{0} K) (Shrink.{0} F) :=
  letI := shrinkAlgebra K F
  { eK := (Shrink.ringEquiv K).symm
    eF := (Shrink.ringEquiv F).symm
    comm := fun x => by
      show _ = ((Shrink.ringEquiv F).symm : F ≃+* Shrink.{0} F)
        (algebraMap K F ((Shrink.ringEquiv K) ((Shrink.ringEquiv K).symm x)))
      simp }

theorem countable_polynomial (K : Type u) [Field K] [Countable K] : Countable (Polynomial K) := by
  exact Cardinal.mk_le_aleph0_iff.1
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))

theorem countable_ratFunc (K : Type u) [Field K] [Countable K] : Countable (RatFunc K) := by
  haveI := countable_polynomial K
  have h : Function.Surjective (fun p : Polynomial K × Polynomial K =>
      (algebraMap (Polynomial K) (RatFunc K) p.1) / algebraMap (Polynomial K) (RatFunc K) p.2) := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) x
    exact ⟨(a, b), rfl⟩
  exact h.countable

/-- (A) Universe reduction: the statement for `K F : Type` gives it in all universes. -/
theorem faltings_of_type0
    (h0 : ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [NumberField K]
      [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F],
      2 ≤ LeanEval.AlgebraicGeometry.Faltings.genus K F →
      {v : LeanEval.AlgebraicGeometry.Faltings.Place K F |
        Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite)
    (K F : Type*) [Field K] [Field F] [Algebra K F] [NumberField K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F]
    (h : 2 ≤ LeanEval.AlgebraicGeometry.Faltings.genus K F) :
    {v : LeanEval.AlgebraicGeometry.Faltings.Place K F |
      Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite := by
  haveI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI := countable_ratFunc K
  haveI : Countable F := Finsupp.Countable.of_moduleFinite (R := RatFunc K)
  haveI : Small.{0} K := Countable.toSmall K
  haveI : Small.{0} F := Countable.toSmall F
  letI := shrinkAlgebra K F
  let c := shrinkCompat K F
  haveI : CharZero (Shrink.{0} K) :=
    CharZero.of_addMonoidHom c.eK.toAddMonoidHom (by simp) c.eK.injective
  haveI : NumberField (Shrink.{0} K) :=
    { to_charZero := inferInstance
      to_finiteDimensional :=
        (SemilinearEquivClass.semilinearEquiv c.eK : K ≃ₗ[ℚ] Shrink.{0} K).finiteDimensional }
  letI := c.bundled
  exact c.finite_of_compat (h0 _ _) h

end FaltingsBridge.PartA
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
/-!
# Faltings (LeanEval) from strong Bombieri–Lang: Blueprint

Every `sorry` below is a stub for a Part. The final theorem `faltings_dev` is proved from the stubs.
Plan: `p2m-standalone/vojta-bridges/faltings/PLAN.md`.
-/
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
/-! ## Stubs -/
alias faltings_of_type0 := FaltingsBridge.PartA.faltings_of_type0

end FaltingsBridge
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace FaltingsBridge.PartC
open LeanEval.AlgebraicGeometry.Faltings
variable (K F : Type) [Field K] [Field F] [Algebra K F]
/-- `F` is finite over `K(x)`, `x` the image of `RatFunc.X`. -/
theorem finiteDimensional_adjoin_X [BundledFunctionField K F] :
    FiniteDimensional (IntermediateField.adjoin K
      ({algebraMap (RatFunc K) F RatFunc.X} : Set F)) F := by
  classical
  let σ : RatFunc K →ₐ[K] F := IsScalarTower.toAlgHom K (RatFunc K) F
  change FiniteDimensional (IntermediateField.adjoin K ({σ RatFunc.X} : Set F)) F
  set E := IntermediateField.adjoin K ({σ RatFunc.X} : Set F) with hE
  have hmem : ∀ f : RatFunc K, σ f ∈ E := by
    intro f
    have hx : σ RatFunc.X ∈ E := IntermediateField.mem_adjoin_simple_self K _
    have hq : ∀ p : Polynomial K, Polynomial.aeval (σ RatFunc.X) p ∈ E := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa using E.add_mem hp hq
      | monomial n a =>
        simp only [Polynomial.aeval_monomial]
        exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx n)
    have hp : ∀ p : Polynomial K, σ (algebraMap (Polynomial K) (RatFunc K) p) ∈ E := by
      intro p
      have := hq p
      rwa [Polynomial.aeval_algHom_apply, RatFunc.aeval_X_left_eq_algebraMap] at this
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact E.div_mem (hp _) (hp _)
  letI : Algebra (RatFunc K) E :=
    (σ.toRingHom.codRestrict E.toSubfield hmem).toAlgebra
  haveI : IsScalarTower (RatFunc K) E F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite (RatFunc K) F := inferInstance
  exact Module.Finite.of_restrictScalars_finite (RatFunc K) E F

/-- A library place gives a LeanEval place with the same valuation subring. -/
def toLE (w : AlgebraicCurve.Place K F) : Place K F where
  toSubalgebra :=
    { carrier := w.toValuationSubring
      mul_mem' := fun {a b} ha hb => w.toValuationSubring.mul_mem a b ha hb
      add_mem' := fun {a b} ha hb => w.toValuationSubring.add_mem a b ha hb
      algebraMap_mem' := w.algebraMap_mem' }
  mem_or_inv_mem' := w.toValuationSubring.mem_or_inv_mem
  neg_mem' := w.toValuationSubring.neg_mem _
  ne_top := by
    intro h
    apply w.ne_top'
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have : x ∈ (⊤ : Subalgebra K F) := Algebra.mem_top
    rw [← h] at this
    exact this

theorem mem_toLE {w : AlgebraicCurve.Place K F} {x : F} :
    x ∈ toLE K F w ↔ x ∈ w.toValuationSubring := by
  change x ∈ (toLE K F w).carrier ↔ _
  exact Iff.rfl

end FaltingsBridge.PartC
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace FaltingsBridge.PartC
open LeanEval.AlgebraicGeometry.Faltings
variable (K F : Type) [Field K] [Field F] [Algebra K F]
variable [CharZero K] [BundledFunctionField K F]
theorem exists_lib (v : Place K F) :
    ∃ w : AlgebraicCurve.Place K F, ∀ x : F, x ∈ w.toValuationSubring ↔ x ∈ v := by
  haveI := finiteDimensional_adjoin_X K F
  obtain ⟨w, hw⟩ := AlgebraicCurve.Place.exists_of_valuationSubring
    (algebraMap (RatFunc K) F RatFunc.X) v.toValuationSubring
    (fun a => v.toSubalgebra.algebraMap_mem a) (by
      intro h
      apply v.ne_top
      ext x
      simp only [Algebra.mem_top, iff_true]
      have : x ∈ (⊤ : ValuationSubring F) := ValuationSubring.mem_top x
      rw [← h] at this
      exact this)
  exact ⟨w, fun x => by rw [hw]; rfl⟩

theorem le_ext {v v' : Place K F} (h : ∀ x : F, x ∈ v ↔ x ∈ v') : v = v' :=
  SetLike.ext h

/-- The bijection of places. -/
noncomputable def placeEquiv : AlgebraicCurve.Place K F ≃ Place K F :=
  Equiv.ofBijective (toLE K F) ⟨fun w w' h => by
    apply AlgebraicCurve.Place.ext
    ext x
    rw [← mem_toLE, ← mem_toLE, h], fun v => by
    obtain ⟨w, hw⟩ := exists_lib K F v
    exact ⟨w, le_ext K F fun x => (mem_toLE K F).trans (hw x)⟩⟩

theorem mem_placeEquiv {w : AlgebraicCurve.Place K F} {x : F} :
    x ∈ placeEquiv K F w ↔ x ∈ w.toValuationSubring := mem_toLE K F

theorem mem_repartitions_iff {α : AlgebraicCurve.Place K F → F} :
    α ∈ AlgebraicCurve.repartitions K F ↔
      {w : AlgebraicCurve.Place K F | α w ∉ w.toValuationSubring}.Finite := by
  have key : ∀ β : AlgebraicCurve.Place K F → F,
      {w : AlgebraicCurve.Place K F | ¬ w.adicValuation (β w) ≤ 1} =
        {w | β w ∉ w.toValuationSubring} := fun β => by
    ext w
    simp only [Set.mem_ofPred_eq, P2M.Dup.AlgebraicCurve.Place.mem_iff_adicValuation_le_one]
  constructor
  · intro h
    let S : Subalgebra F (AlgebraicCurve.Place K F → F) :=
      { carrier := {β | {w : AlgebraicCurve.Place K F | β w ∉ w.toValuationSubring}.Finite}
        mul_mem' := fun {a b} ha hb => (ha.union hb).subset fun w hw => by
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
          by_contra hc
          push Not at hc
          exact hw (w.toValuationSubring.mul_mem _ _ hc.1 hc.2)
        add_mem' := fun {a b} ha hb => (ha.union hb).subset fun w hw => by
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
          by_contra hc
          push Not at hc
          exact hw (w.toValuationSubring.add_mem _ _ hc.1 hc.2)
        algebraMap_mem' := fun f => by
          have hfin := (finite_setOf_place_notMem K f).preimage
            (f := placeEquiv K F) (placeEquiv K F).injective.injOn
          exact hfin.subset fun w hw => hw }
    have hle : AlgebraicCurve.repartitions K F ≤ S := by
      unfold AlgebraicCurve.repartitions
      refine Algebra.adjoin_le fun β hβ => ?_
      change {w : AlgebraicCurve.Place K F | β w ∉ w.toValuationSubring}.Finite
      rw [← key]
      exact hβ
    exact hle h
  · intro h
    apply AlgebraicCurve.mem_repartitions_of_finite
    rw [key]
    exact h

/-- Adeles to repartitions. -/
noncomputable def adeleEquiv : Adele K F ≃ₗ[K] ↥(AlgebraicCurve.repartitions K F) where
  toFun a := ⟨fun w => a (placeEquiv K F w), by
    rw [mem_repartitions_iff]
    have h : {v : Place K F | a v ∉ v}.Finite := a.2
    exact (h.preimage (placeEquiv K F).injective.injOn).subset fun w hw => hw⟩
  invFun α := ⟨fun v => (α : AlgebraicCurve.Place K F → F) ((placeEquiv K F).symm v), by
    have h := (mem_repartitions_iff K F).1 α.2
    show {v : Place K F | _ ∉ v}.Finite
    refine (h.image (placeEquiv K F)).subset fun v hv => ?_
    refine ⟨(placeEquiv K F).symm v, ?_, by simp⟩
    intro hm
    apply hv
    have h2 := (mem_placeEquiv K F (w := (placeEquiv K F).symm v)).2 hm
    rwa [Equiv.apply_symm_apply] at h2⟩
  map_add' a b := rfl
  map_smul' c a := rfl
  left_inv a := by
    ext v
    simp
  right_inv α := by
    ext w
    simp

theorem adeleEquiv_symm_apply (β : ↥(AlgebraicCurve.repartitions K F)) (v : Place K F) :
    (adeleEquiv K F).symm β v = (β : AlgebraicCurve.Place K F → F) ((placeEquiv K F).symm v) :=
  rfl

theorem map_integralAdele :
    (integralAdele K F).map (adeleEquiv K F : Adele K F →ₗ[K] _) =
      AlgebraicCurve.repartitionsOf (0 : AlgebraicCurve.Divisor K F) := by
  ext β
  rw [Submodule.mem_map_equiv]
  change (∀ v : Place K F, (adeleEquiv K F).symm β v ∈ v) ↔
    ∀ w : AlgebraicCurve.Place K F,
      w.adicValuation ((β : AlgebraicCurve.Place K F → F) w) ≤
        WithZero.exp ((0 : AlgebraicCurve.Divisor K F) w)
  simp only [adeleEquiv_symm_apply, Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero,
    ← P2M.Dup.AlgebraicCurve.Place.mem_iff_adicValuation_le_one]
  constructor
  · intro h w
    have := h (placeEquiv K F w)
    rwa [Equiv.symm_apply_apply, mem_placeEquiv] at this
  · intro h v
    rw [← (placeEquiv K F).apply_symm_apply v, mem_placeEquiv, Equiv.symm_apply_apply]
    exact h _

theorem map_principal :
    (Adele.principal K F).map (adeleEquiv K F : Adele K F →ₗ[K] _) =
      AlgebraicCurve.principalRepartitions K F := by
  ext β
  rw [Submodule.mem_map_equiv, AlgebraicCurve.mem_principalRepartitions_iff]
  change (∀ v w : Place K F, (adeleEquiv K F).symm β v = (adeleEquiv K F).symm β w) ↔ _
  simp only [adeleEquiv_symm_apply]
  constructor
  · intro h
    rcases isEmpty_or_nonempty (AlgebraicCurve.Place K F) with hE | ⟨⟨w₀⟩⟩
    · exact ⟨0, funext fun w => hE.elim w⟩
    · refine ⟨(β : AlgebraicCurve.Place K F → F) w₀, funext fun w => ?_⟩
      have := h (placeEquiv K F w) (placeEquiv K F w₀)
      simpa only [Equiv.symm_apply_apply] using this
  · rintro ⟨f, hf⟩ v w
    rw [hf]

/-- (C) The LeanEval adelic genus is the library's `genusFF`. -/
theorem genus_eq_genusFF (K F : Type) [Field K] [Field F] [Algebra K F] [CharZero K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F] :
    LeanEval.AlgebraicGeometry.Faltings.genus K F = AlgebraicCurve.genusFF K F := by
  unfold LeanEval.AlgebraicGeometry.Faltings.genus AlgebraicCurve.genusFF AlgebraicCurve.H1
  have hmap : (integralAdele K F ⊔ Adele.principal K F).map
      (adeleEquiv K F : Adele K F →ₗ[K] _) =
      AlgebraicCurve.repartitionsOf (0 : AlgebraicCurve.Divisor K F) ⊔
        AlgebraicCurve.principalRepartitions K F := by
    rw [Submodule.map_sup, map_integralAdele, map_principal]
  exact (Submodule.Quotient.equiv _ _ (adeleEquiv K F) hmap).finrank_eq

end FaltingsBridge.PartC
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias genus_eq_genusFF := FaltingsBridge.PartC.genus_eq_genusFF

end FaltingsBridge
end

section
set_option autoImplicit false
namespace FaltingsBridge.PartBDE
open LeanEval.AlgebraicGeometry.Faltings
/-- (D) A function field has a transcendental element over which it is finite. -/
theorem exists_transcendental_finiteDimensional (K F : Type) [Field K] [Field F] [Algebra K F]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F] :
    ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F := by
  classical
  let σ : RatFunc K →ₐ[K] F := IsScalarTower.toAlgHom K (RatFunc K) F
  have hσ : Function.Injective σ := (algebraMap (RatFunc K) F).injective
  refine ⟨σ RatFunc.X, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff hσ).2 RatFunc.transcendental_X
  · set E := IntermediateField.adjoin K ({σ RatFunc.X} : Set F) with hE
    have hmem : ∀ f : RatFunc K, σ f ∈ E := by
      intro f
      have hx : σ RatFunc.X ∈ E := IntermediateField.mem_adjoin_simple_self K _
      have hq : ∀ p : Polynomial K, Polynomial.aeval (σ RatFunc.X) p ∈ E := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simpa using E.add_mem hp hq
        | monomial n a =>
          simp only [Polynomial.aeval_monomial]
          exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx n)
      have hp : ∀ p : Polynomial K, σ (algebraMap (Polynomial K) (RatFunc K) p) ∈ E := by
        intro p
        have := hq p
        rwa [Polynomial.aeval_algHom_apply, RatFunc.aeval_X_left_eq_algebraMap] at this
      rw [← RatFunc.num_div_denom f, map_div₀]
      exact E.div_mem (hp _) (hp _)
    letI : Algebra (RatFunc K) E :=
      (σ.toRingHom.codRestrict E.toSubfield hmem).toAlgebra
    haveI : IsScalarTower (RatFunc K) E F :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Module.Finite (RatFunc K) F := inferInstance
    exact Module.Finite.of_restrictScalars_finite (RatFunc K) E F

end FaltingsBridge.PartBDE
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias exists_transcendental_finiteDimensional := FaltingsBridge.PartBDE.exists_transcendental_finiteDimensional

end FaltingsBridge
end

section
set_option autoImplicit false
namespace FaltingsBridge.PartBDE
open LeanEval.AlgebraicGeometry.Faltings
/-- (E) A degree-one place makes `K` the full constant field. -/
theorem constantsAreBase_of_deg_eq_one (K F : Type) [Field K] [Field F] [Algebra K F] [CharZero K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F]
    (v : AlgebraicCurve.Place K F) (hv : v.deg = 1) :
    AlgebraicCurve.ConstantsAreBase K F := by
  obtain ⟨x, htr, hfd⟩ := exists_transcendental_finiteDimensional K F
  haveI : AlgebraicCurve.IsCurveOver K F :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr hfd
  exact AlgebraicCurve.constantsAreBase_of_deg_eq_one v hv

end FaltingsBridge.PartBDE
end

section
set_option autoImplicit false
namespace FaltingsBridge.PartBDE
open LeanEval.AlgebraicGeometry.Faltings
variable {K F : Type} [Field K] [Field F] [Algebra K F]
/-- The identity on underlying elements, from a library place's valuation subring to a LeanEval
place, when they have the same carrier. -/
noncomputable def subringAlgEquiv (w : AlgebraicCurve.Place K F) (v : Place K F)
    (h : ∀ x : F, x ∈ w.toValuationSubring ↔ x ∈ v) :
    w.toValuationSubring ≃ₐ[K] v :=
  { toFun := fun x => ⟨x.1, (h x.1).1 x.2⟩
    invFun := fun x => ⟨x.1, (h x.1).2 x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

theorem deg_eq_finrank (w : AlgebraicCurve.Place K F) (v : Place K F)
    (h : ∀ x : F, x ∈ w.toValuationSubring ↔ x ∈ v) :
    w.deg = Module.finrank K (IsLocalRing.ResidueField v) :=
  (IsLocalRing.ResidueField.mapAlgEquiv (subringAlgEquiv w v h)).toLinearEquiv.finrank_eq

end FaltingsBridge.PartBDE
end

section
set_option autoImplicit false
namespace FaltingsBridge.PartBDE
open LeanEval.AlgebraicGeometry.Faltings
/-- (B) A LeanEval place with residue rank one is a library place of degree one, injectively. -/
theorem exists_place_of_rank_eq_one (K F : Type) [Field K] [Field F] [Algebra K F] [CharZero K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F] :
    ∃ φ : {v : LeanEval.AlgebraicGeometry.Faltings.Place K F //
        Module.rank K (IsLocalRing.ResidueField v) = 1} → AlgebraicCurve.Place K F,
      Function.Injective φ ∧ ∀ v, (φ v).deg = 1 := by
  classical
  obtain ⟨x, -, hfd⟩ := exists_transcendental_finiteDimensional K F
  haveI := hfd
  have hex : ∀ v : Place K F, ∃ w : AlgebraicCurve.Place K F,
      w.toValuationSubring = v.toValuationSubring := by
    intro v
    refine AlgebraicCurve.Place.exists_of_valuationSubring x v.toValuationSubring
      (fun a => v.algebraMap_mem a) ?_
    intro htop
    apply v.ne_top
    refine Subalgebra.ext fun y => ⟨fun _ => trivial, fun _ => ?_⟩
    have : y ∈ v.toValuationSubring := by rw [htop]; trivial
    exact this
  choose w hw using hex
  have hmem : ∀ (v : Place K F) (y : F), y ∈ (w v).toValuationSubring ↔ y ∈ v := by
    intro v y
    rw [hw v]; rfl
  refine ⟨fun v => w v.1, ?_, ?_⟩
  · intro v₁ v₂ h
    apply Subtype.ext
    apply SetLike.coe_injective
    ext y
    have h1 := hmem v₁.1 y
    have h2 := hmem v₂.1 y
    have : (w v₁.1).toValuationSubring = (w v₂.1).toValuationSubring := congrArg AlgebraicCurve.Place.toValuationSubring h
    rw [this] at h1
    exact (h1.symm.trans h2 : y ∈ v₁.1 ↔ y ∈ v₂.1)
  · intro v
    show (w v.1).deg = 1
    rw [deg_eq_finrank (w v.1) v.1 (hmem v.1)]
    have := v.2
    rw [Module.finrank, this]
    simp

end FaltingsBridge.PartBDE
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias exists_place_of_rank_eq_one := FaltingsBridge.PartBDE.exists_place_of_rank_eq_one

alias constantsAreBase_of_deg_eq_one := FaltingsBridge.PartBDE.constantsAreBase_of_deg_eq_one

end FaltingsBridge
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge.PartF1
/-- The structure map of the Cartier development agrees with the curve-model one. -/
lemma constFn_eq {K : Type} [Field K] {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Spec (.of K)) :
    GlobalTheory.Cartier.constFn c = AlgebraicCurve.baseToFunctionField c := by
  ext a
  simp [GlobalTheory.Cartier.constFn, GlobalTheory.Cartier.fnOf,
    ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.algX, AlgebraicCurve.baseToFunctionField,
    Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

lemma krullDim_eq_one (K F : Type) [Field K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) : topologicalKrullDim M.C = 1 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M.C)
  have h := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq M.toBase 1
    (M.toBase.base x) ⟨x, rfl⟩
  have huniv : M.toBase.base ⁻¹' {M.toBase.base x} = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv] at h
  rw [← (Homeomorph.Set.univ M.C).isHomeomorph.topologicalKrullDim_eq] at *
  simpa using h

lemma mem_valuationSubring_of_isIntegral {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : AlgebraicCurve.Place K F) {b : F} (hb : IsIntegral K b) :
    b ∈ v.toValuationSubring := by
  let : Algebra K v.toValuationSubring :=
    ((algebraMap K F).codRestrict v.toValuationSubring.toSubring v.algebraMap_mem').toAlgebra
  let : IsScalarTower K v.toValuationSubring F :=
    IsScalarTower.of_algebraMap_eq fun f => rfl
  have hx : IsIntegral v.toValuationSubring b := hb.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact hy ▸ y.2

lemma geometricallyConnected_toBase (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) (hC : AlgebraicCurve.ConstantsAreBase K F) :
    GeometricallyConnected M.toBase := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have hproj := GlobalTheory.ProperCurve.isProjOver_of_isProper (C := M.C) M.toBase
    (krullDim_eq_one K F M)
  refine GlobalTheory.GeomConnFn.geometricallyConnected_of_algClosed_in_functionField K M.C
    M.toBase hproj ?_
  rintro a ⟨P, hP, hPa⟩
  rw [constFn_eq] at hPa ⊢
  obtain ⟨b, rfl⟩ := M.ffEquiv.surjective a
  have hφ : AlgebraicCurve.baseToFunctionField M.toBase
      = (M.ffEquiv : F →+* M.C.functionField).comp (algebraMap K F) := by
    ext c
    exact (M.ffEquiv_algebraMap c).symm
  have hb : IsAlgebraic K b := by
    refine ⟨P, hP, M.ffEquiv.injective ?_⟩
    rw [Polynomial.aeval_def, map_zero]
    have := Polynomial.hom_eval₂ P (algebraMap K F) (M.ffEquiv : F →+* M.C.functionField) b
    rw [← hφ] at this
    simpa [hφ] using this.trans hPa
  have hmem : b ∈ AlgebraicCurve.LSpace (0 : AlgebraicCurve.Divisor K F) := by
    rw [AlgebraicCurve.mem_lSpace_iff]
    intro v
    rw [Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero]
    exact v.adicValuation_le_one_of_mem (mem_valuationSubring_of_isIntegral v hb.isIntegral)
  rw [hC] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  rw [hφ]
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom]
  exact congrArg _ hc

theorem geometricallyIntegral_toBase (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) (hC : AlgebraicCurve.ConstantsAreBase K F) :
    GeometricallyIntegral M.toBase := by
  have := geometricallyConnected_toBase K F M hC
  refine AlgebraicGeometry.geometricallyIntegral_of_forall_isAlgClosed_isIntegral_pullback
    M.toBase ?_
  intro k _ _ s
  have hconn : ConnectedSpace ↥(pullback M.toBase s) :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := M.toBase))
      k s
  have : IsProper (pullback.snd M.toBase s) := inferInstance
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : Smooth (pullback.snd M.toBase s) := inferInstance
  have : Surjective (pullback.snd M.toBase s) := inferInstance
  have : LocallyOfFiniteType (pullback.snd M.toBase s) := inferInstance
  have := AlgebraicGeometry.geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace k
    (pullback.snd M.toBase s)
  have : Nonempty ↥(pullback M.toBase s) := by
    obtain ⟨x, _⟩ := (Scheme.Hom.surjective (pullback.snd M.toBase s)) (genericPoint _ )
    exact ⟨x⟩
  have : JacobsonSpace ↥(pullback M.toBase s) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd M.toBase s)
  obtain ⟨x, hx⟩ : (closedPoints ↥(pullback M.toBase s)).Nonempty := by
    have := closure_closedPoints (X := ↥(pullback M.toBase s))
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at this
    exact (Set.univ_nonempty (α := ↥(pullback M.toBase s))).ne_empty this.symm
  exact AlgebraicGeometry.isIntegral_of_smooth_of_geometricallyConnected k (pullback.snd M.toBase s)
    inferInstance inferInstance
    (AlgebraicGeometry.pointOfClosedPoint (pullback.snd M.toBase s) x hx)
    (AlgebraicGeometry.pointOfClosedPoint_comp _ x hx)

end FaltingsBridge.PartF1
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias geometricallyIntegral_toBase := FaltingsBridge.PartF1.geometricallyIntegral_toBase

end FaltingsBridge
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge.PartF2
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace IsProjOver)
/-!
# Faltings bridge, Part F2: the curve model is projective in the Vojta sense

`GlobalTheory.ProperCurve.isProjOver_of_isProper` embeds the curve `X` in `ℙᴺ_K` over `K`.
Composing with the base-change map `ℙᴺ_K → ℙᴺ_ℤ` gives `g`; then `⟨π, g⟩ = i ≫ ⟨str, bc⟩`, and
`⟨str, bc⟩ : ℙᴺ_K → Spec K ⨯ ℙᴺ_ℤ` is an isomorphism (`GlobalTheory.ProjSpace.isPullback_baseChange`
over the terminal `Spec ℤ`).
-/
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
/-- A curve model has dimension one. -/
lemma topologicalKrullDim_C (K F : Type) [Field K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) : topologicalKrullDim M.C = 1 :=
  le_antisymm (by exact_mod_cast SmoothOfRelativeDimension.topologicalKrullDim_le M.toBase 1)
    (by exact_mod_cast SmoothOfRelativeDimension.le_topologicalKrullDim M.toBase 1)

/-- `ℙᴺ_K ≅ Spec K ⨯ ℙᴺ_ℤ` via the structure map and the base-change map. -/
lemma isIso_prodLift (K : Type) [Field K] (N : ℕ) :
    IsIso (prod.lift (PSpace.str K N)
      (GlobalTheory.ProjSpace.baseChange N (Int.castRingHom K))) := by
  have hpb := GlobalTheory.ProjSpace.isPullback_baseChange (R := ℤ) (R' := K) N
    (Int.castRingHom K)
  have H : IsLimit (BinaryFan.mk (PSpace.str K N)
      (GlobalTheory.ProjSpace.baseChange N (Int.castRingHom K))) :=
    isProductOfIsTerminalIsPullback _ _ _ _ specZIsTerminal hpb.flip.isLimit
  have e : prod.lift (PSpace.str K N) (GlobalTheory.ProjSpace.baseChange N (Int.castRingHom K)) =
      (H.conePointUniqueUpToIso (prodIsProd _ _)).hom := by
    apply prod.hom_ext
    · rw [prod.lift_fst]
      exact (H.conePointUniqueUpToIso_hom_comp (prodIsProd _ _) ⟨WalkingPair.left⟩).symm
    · rw [prod.lift_snd]
      exact (H.conePointUniqueUpToIso_hom_comp (prodIsProd _ _) ⟨WalkingPair.right⟩).symm
  rw [e]
  infer_instance

/-- (F2) The curve model is projective in the sense of the Vojta bundle. -/
theorem projective_toBase (K F : Type) [Field K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) :
    OAI.NumberTheory.Vojta.Projective M.toBase := by
  obtain ⟨N, i, hi, hif⟩ :=
    GlobalTheory.ProperCurve.isProjOver_of_isProper M.toBase (topologicalKrullDim_C K F M)
  have := isIso_prodLift K N
  refine ⟨Fin (N + 1), inferInstance,
    i ≫ GlobalTheory.ProjSpace.baseChange N (Int.castRingHom K), ?_⟩
  have e : prod.lift M.toBase (i ≫ GlobalTheory.ProjSpace.baseChange N (Int.castRingHom K)) =
      i ≫ prod.lift (PSpace.str K N) (GlobalTheory.ProjSpace.baseChange N (Int.castRingHom K)) := by
    apply prod.hom_ext <;> simp [hif]
  rw [e]
  infer_instance

end FaltingsBridge.PartF2
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias projective_toBase := FaltingsBridge.PartF2.projective_toBase

end FaltingsBridge
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge.PartF3a
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
attribute [local instance] MvPolynomial.gradedAlgebra
/-!
# Faltings bridge, Part F3a: the geometric fibre is its own resolution

`resolution_geom`: for a curve model `M` over `K` (characteristic zero) that is geometrically
integral, `𝟙` is a resolution of `(geom M.toBase, ∅)` in the sense of the Vojta bundle.
-/
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
/-- Projectivity (closed immersion into `sp k ⨯ ℙ_ℤ`) is stable under base change to `K̄`. -/
theorem projective_geom {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
    (h : Projective π) : Projective (geom π) := by
  obtain ⟨ι, hι, g, hg⟩ := h
  refine ⟨ι, hι, pullback.fst π (barMap k) ≫ g, ?_⟩
  have t := (IsPullback.of_prod_fst_with_id (barMap k)
    (Proj (MvPolynomial.homogeneousSubmodule ι ℤ))).flip
  have s : IsPullback (pullback.fst π (barMap k))
      (prod.lift (pullback.snd π (barMap k)) (pullback.fst π (barMap k) ≫ g) ≫ prod.fst)
      (prod.lift π g ≫ prod.fst) (barMap k) := by
    rw [prod.lift_fst, prod.lift_fst]
    exact IsPullback.of_hasPullback π (barMap k)
  have p : pullback.fst π (barMap k) ≫ prod.lift π g =
      prod.lift (pullback.snd π (barMap k)) (pullback.fst π (barMap k) ≫ g) ≫
        prod.map (barMap k) (𝟙 _) := by
    ext <;> simp [pullback.condition]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_bot s p t) hg

/-- The ideal at a point of the unit ideal sheaf is `⊤`. -/
theorem idealAt_top {X : Scheme.{0}} (x : X) : idealAt (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨_, ⟨V, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  obtain ⟨U, rfl⟩ : ∃ U : X.Opens, U = V := ⟨V, rfl⟩
  apply eq_top_iff.mpr
  have h1 : ((⊤ : X.IdealSheafData).ideal ⟨U, hU⟩).map
      (X.presheaf.germ U x hxU).hom = ⊤ := by
    simp only [Scheme.IdealSheafData.ideal_top]
    exact Ideal.map_top _
  rw [← h1]
  unfold idealAt
  exact le_iSup₂_of_le (f := fun (V : X.affineOpens) (hx : x ∈ V.1) =>
    ((⊤ : X.IdealSheafData).ideal V).map (X.presheaf.germ V x hx).hom) ⟨U, hU⟩ hxU le_rfl

/-- In a regular local ring, the unit ideal is a crossing (empty product). -/
theorem crossing_top_of_isRegularLocalRing (R : Type) [CommRing R] [IsRegularLocalRing R] :
    Crossing (⊤ : Ideal R) := by
  obtain ⟨s, hs, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
  refine ⟨s, inferInstance, Subtype.val, Subtype.val_injective, ?_, ?_, 0, Fin.elim0,
    fun a => a.elim0, ?_⟩
  · rw [Subtype.range_coe_subtype]
    exact hspan.symm
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hs, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  · simp

theorem vanishing_empty {X : Scheme.{0}} : vanishing (∅ : Set X) = ⊤ := by
  unfold vanishing
  have : TopologicalSpace.Closeds.closure (∅ : Set X) = ⊥ :=
    SetLike.coe_injective (by simp)
  rw [this]
  exact Scheme.IdealSheafData.vanishingIdeal_bot

theorem resolution_geom (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase] :
    OAI.NumberTheory.Vojta.Resolution (OAI.NumberTheory.Vojta.geom M.toBase) ∅
      (𝟙 (pullback M.toBase (OAI.NumberTheory.Vojta.barMap K))) := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  · rw [Category.id_comp]
    infer_instance
  · rw [Category.id_comp]
    exact projective_geom _ (FaltingsBridge.projective_toBase K F M)
  · exact ⟨_, 𝟙 _, inferInstance, inferInstance, by rw [Category.id_comp]; infer_instance,
      by rw [Category.id_comp]; infer_instance⟩
  · rw [Set.preimage_empty, vanishing_empty]
    intro x
    rw [idealAt_top]
    have := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk
      (f := OAI.NumberTheory.Vojta.geom M.toBase) x
    exact crossing_top_of_isRegularLocalRing _

end FaltingsBridge.PartF3a
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias resolution_geom := FaltingsBridge.PartF3a.resolution_geom

end FaltingsBridge
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k]
/-!
# Faltings bridge, Part F3b: the log canonical bundle of the geometric fibre is big

Sub-blueprint. `X̄ = pullback M.toBase (barMap K)`, `π̄ = geom M.toBase`, `Ω = π̄.kaehler`.

* (dim) `topologicalKrullDim X̄ = 1`.
* (a) `Ω ⊗ 𝒪` is a log canonical bundle of `(π̄, vanishing ∅)`.
* (b) every log canonical bundle of `(π̄, vanishing ∅)` is isomorphic to `Ω`.
* (c) `n + 1 ≤ h⁰(Ω^{⊗n})` for `n ≥ 1` (two independent differentials, their monomials).
-/
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
/-! ## Generic lemmas on the Vojta bundle's line-bundle vocabulary -/
theorem vanishing_empty : vanishing (∅ : Set X) = ⊤ := by
  unfold vanishing
  have : TopologicalSpace.Closeds.closure (∅ : Set X) = ⊥ :=
    SetLike.coe_injective (by simp)
  rw [this]
  exact Scheme.IdealSheafData.vanishingIdeal_bot

noncomputable def tensorIsoLib (L M : X.Modules) : tensor L M ≅ L ⊗ M :=
  Scheme.Modules.tensorIsoSheafify L M

noncomputable def tensorCongr {L L' M M' : X.Modules} (e : L ≅ L') (f : M ≅ M') :
    tensor L M ≅ tensor L' M' :=
  tensorIsoLib L M ≪≫ (e ⊗ᵢ f) ≪≫ (tensorIsoLib L' M').symm

theorem tensorPow_succ (L : X.Modules) (n : ℕ) :
    tensorPow L (n + 1) = tensor (tensorPow L n) L :=
  Function.iterate_succ_apply' _ _ _

noncomputable def tensorPowIso {L L' : X.Modules} (e : L ≅ L') :
    (n : ℕ) → (tensorPow L n ≅ tensorPow L' n)
  | 0 => Iso.refl _
  | n + 1 => eqToIso (tensorPow_succ L n) ≪≫ tensorCongr (tensorPowIso e n) e ≪≫
      eqToIso (tensorPow_succ L' n).symm

theorem dimensionOfSections_congr (π : X ⟶ sp k) {L L' : X.Modules} (e : L ≅ L') :
    dimensionOfSections π L = dimensionOfSections π L' := by
  unfold dimensionOfSections
  letI := globals π L
  letI := globals π L'
  let f : Γ(L, ⊤) ≃ₗ[k] Γ(L', ⊤) :=
    { toFun := e.hom.app ⊤
      invFun := e.inv.app ⊤
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => Scheme.Modules.Hom.app_smul e.hom _ x
      left_inv := fun x => by
        change (e.hom ≫ e.inv).app ⊤ x = x
        simp
      right_inv := fun x => by
        change (e.inv ≫ e.hom).app ⊤ x = x
        simp }
  exact f.finrank_eq

theorem nonempty_tensor_unit_iso (L : X.Modules) :
    Nonempty (tensor L (SheafOfModules.unit X.ringCatSheaf) ≅ L) :=
  ⟨tensorIsoLib L _ ≪≫ ρ_ L⟩

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k]
variable {S : Scheme.{0}} (f : X ⟶ S)
theorem postcomp_postcomp {M N P : X.Modules}
    (d : PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c)
    (a : M ⟶ N) (b : N ⟶ P) :
    (d.postcomp a.val).postcomp b.val = d.postcomp (a ≫ b).val := by
  ext U x
  rfl

theorem postcomp_id {M : X.Modules}
    (d : PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c) :
    d.postcomp (SheafOfModules.Hom.val (𝟙 M)) = d := by
  ext U x
  rfl

theorem nonempty_iso_of_isKaehler {M M' : X.Modules}
    (hM : IsKaehlerDifferentialSheaf f M) (hM' : IsKaehlerDifferentialSheaf f M') :
    Nonempty (M ≅ M') := by
  obtain ⟨d, hd⟩ := hM
  obtain ⟨d', hd'⟩ := hM'
  obtain ⟨α, hα⟩ := (hd M').2 d'
  obtain ⟨β, hβ⟩ := (hd' M).2 d
  simp only at hα hβ
  refine ⟨⟨α, β, ?_, ?_⟩⟩
  · apply (hd M).1
    simp only
    rw [← postcomp_postcomp, hα, hβ, postcomp_id]
  · apply (hd' M').1
    simp only
    rw [← postcomp_postcomp, hβ, hα, postcomp_id]

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k]
/-- The identity alternating map of degree one. -/
noncomputable def idAlt (M : X.Modules) : Alt M M 1 where
  app U := AlternatingMap.ofSubsingleton Γ(X, U) Γ(M, U) Γ(M, U) (0 : Fin 1) LinearMap.id
  natural i v := by
    simp [AlternatingMap.ofSubsingleton_apply_apply]

/-- The morphism induced by a degree-one alternating map. -/
noncomputable def altDesc {M N : X.Modules} (b : Alt M N 1) : M ⟶ N :=
  ⟨{ app := fun U => ModuleCat.ofHom
        ((AlternatingMap.ofSubsingleton Γ(X, U.unop) Γ(M, U.unop) Γ(N, U.unop) (0 : Fin 1)).symm
          (b.app U.unop))
     naturality := fun {U V} i => by
        ext x
        change b.app V.unop (fun _ => M.presheaf.map i x) = N.presheaf.map i (b.app U.unop (fun _ => x))
        exact (b.natural i.unop (fun _ => x)).symm }⟩

theorem isExteriorPower_self_one (M : X.Modules) : IsExteriorPower M M 1 := by
  refine ⟨idAlt M, fun N b => ⟨altDesc b, fun U v => ?_, fun h hh => ?_⟩⟩
  · change b.app U (fun _ => v 0) = b.app U v
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  · ext U x
    have := hh U (fun _ => x)
    exact this

theorem nonempty_iso_of_isExteriorPower_one {M P : X.Modules} (h : IsExteriorPower M P 1) :
    Nonempty (P ≅ M) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨h₁, hh₁, hu₁⟩ := ha M (idAlt M)
  -- h₁ : P ⟶ M with h₁ (a v) = v 0
  let h₂ : M ⟶ P := altDesc a
  have e₂ : ∀ U (v : Fin 1 → Γ(M, U)), h₂.app U (v 0) = a.app U v := by
    intro U v
    change a.app U (fun _ => v 0) = a.app U v
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  refine ⟨⟨h₁, h₂, ?_, ?_⟩⟩
  · obtain ⟨g, -, hg⟩ := ha P a
    have t1 := hg (h₁ ≫ h₂) (fun U v => by
      rw [Scheme.Modules.Hom.comp_app]
      change h₂.app U (h₁.app U (a.app U v)) = _
      rw [hh₁ U v]
      exact e₂ U v)
    have t2 := hg (𝟙 P) (fun U v => rfl)
    rw [t1, t2]
  · ext U x
    rw [Scheme.Modules.Hom.comp_app]
    change h₁.app U (h₂.app U x) = x
    have := e₂ U (fun _ => x)
    rw [this, hh₁]
    rfl

theorem isInvertible_of_iso {M N : X.Modules} (h : Scheme.Modules.IsInvertible M) (e : M ≅ N) :
    Scheme.Modules.IsInvertible N := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨f⟩⟩ := h.exists_trivialization x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e.symm ≪≫ f⟩⟩

theorem isInvertible_tensorPow {L : X.Modules} (h : Scheme.Modules.IsInvertible L) (n : ℕ) :
    Scheme.Modules.IsInvertible (tensorPow L n) := by
  induction n with
  | zero => exact Scheme.Modules.isInvertible_unit X
  | succ n ih =>
    rw [tensorPow_succ]
    exact isInvertible_of_iso (ih.tensor h) (tensorIsoLib _ _).symm

theorem isInvertible_kaehler (π : X ⟶ sp k) [SmoothOfRelativeDimension 1 π] :
    Scheme.Modules.IsInvertible π.kaehler :=
  (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).1
    (Scheme.Hom.isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension π 1).1

theorem appLE_top_eq (π : X ⟶ sp k) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ ⊤ le_top).hom =
      π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
  ext x
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

theorem finite_globals_of_isInvertible (π : X ⟶ sp k) [IsProper π] {L : X.Modules}
    (h : Scheme.Modules.IsInvertible L) :
    letI := globals π L
    Module.Finite k Γ(L, ⊤) := by
  have h1 := Scheme.Modules.IsInvertible.finite_sections_of_isProper k π L h
  unfold globals
  rw [← appLE_top_eq]
  exact h1

theorem germ_smul' (M : X.Modules) {U : X.Opens} (x : X) (hx : x ∈ U) (r : Γ(X, U))
    (m : Γ(M, U)) :
    germ M (r • m) x hx = (X.presheaf.germ U x hx r : O x) • germ M m x hx :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx r m

noncomputable def stalkFun {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    stalk M x →+ stalk N x :=
  ((TopCat.Presheaf.stalkFunctor Ab x).map φ.mapPresheaf).hom

theorem stalkFun_germ {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} (x : X) (hx : x ∈ U)
    (s : Γ(M, U)) : stalkFun φ x (germ M s x hx) = germ N (φ.app U s) x hx :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.mapPresheaf s

/-- The stalk map of a morphism of module sheaves, as an `O_x`-linear map. -/
noncomputable def stalkLin {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    stalk M x →ₗ[O x] stalk N x where
  toFun := stalkFun φ x
  map_add' a b := map_add _ a b
  map_smul' r m := by
    obtain ⟨U, hxU, r', rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, m', rfl⟩ := M.presheaf.exists_germ_eq m
    have hW : x ∈ U ⊓ V := ⟨hxU, hxV⟩
    rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left) x hW,
      ← M.presheaf.germ_res_apply (homOfLE inf_le_right) x hW]
    change stalkFun φ x (_ • germ M _ x hW) = _ • stalkFun φ x (germ M _ x hW)
    rw [← germ_smul', stalkFun_germ, stalkFun_germ, Scheme.Modules.Hom.app_smul, germ_smul']
    rfl

theorem stalkLin_germ {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} (x : X) (hx : x ∈ U)
    (s : Γ(M, U)) : stalkLin φ x (germ M s x hx) = germ N (φ.app U s) x hx :=
  stalkFun_germ φ x hx s

theorem stalkLin_comp {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) (x : X) (m : stalk M x) :
    stalkLin (φ ≫ ψ) x m = stalkLin ψ x (stalkLin φ x m) := by
  obtain ⟨V, hxV, m', rfl⟩ := M.presheaf.exists_germ_eq m
  change stalkLin (φ ≫ ψ) x (germ M m' x hxV) = stalkLin ψ x (stalkLin φ x (germ M m' x hxV))
  rw [stalkLin_germ, stalkLin_germ, stalkLin_germ, Scheme.Modules.Hom.comp_app]
  rfl

theorem stalkLin_id {M : X.Modules} (x : X) (m : stalk M x) : stalkLin (𝟙 M) x m = m := by
  obtain ⟨V, hxV, m', rfl⟩ := M.presheaf.exists_germ_eq m
  change stalkLin (𝟙 M) x (germ M m' x hxV) = germ M m' x hxV
  rw [stalkLin_germ, Scheme.Modules.Hom.id_app]
  rfl

/-- An isomorphism of module sheaves induces linear equivalences of stalks. -/
noncomputable def stalkEquiv {M N : X.Modules} (e : M ≅ N) (x : X) :
    stalk M x ≃ₗ[O x] stalk N x :=
  LinearEquiv.ofLinearMap (stalkLin e.hom x) (stalkLin e.inv x)
    (by ext m; simp [← stalkLin_comp, stalkLin_id])
    (by ext m; simp [← stalkLin_comp, stalkLin_id])

theorem bijective_smul_germ_of_isFrameOn {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (h : Scheme.Modules.IsFrameOn s U) (y : X) (hy : y ∈ U) :
    Function.Bijective (fun r : O y => r • germ M s y hy) := by
  constructor
  · have hz : ∀ r : O y, r • germ M s y hy = 0 → r = 0 := by
      intro r hr
      obtain ⟨V, hyV, r', rfl⟩ := X.presheaf.exists_germ_eq r
      have hW : y ∈ U ⊓ V := ⟨hy, hyV⟩
      rw [← X.presheaf.germ_res_apply (homOfLE inf_le_right) y hW] at hr ⊢
      have hs : germ M s y hy = germ M (M.presheaf.map (homOfLE inf_le_left).op s) y hW :=
        (M.presheaf.germ_res_apply (homOfLE inf_le_left) y hW s).symm
      rw [hs] at hr
      rw [← germ_smul'] at hr
      have h0 : M.presheaf.germ (U ⊓ V) y hW
          ((X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op r') •
            M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) =
          M.presheaf.germ (U ⊓ V) y hW 0 := hr.trans (map_zero _).symm
      obtain ⟨W, hyW, i1, i2, hW'⟩ := M.presheaf.germ_eq y hW hW _ _ h0
      rw [Scheme.Modules.map_smul, map_zero] at hW'
      have hWU : W ≤ U := (leOfHom i1).trans inf_le_left
      have hb := (h.bijective hWU hWU).1
      have : X.presheaf.map i1.op (X.presheaf.map (homOfLE inf_le_right).op r') = 0 := by
        have hcomp : M.presheaf.map i1.op (M.presheaf.map (homOfLE inf_le_left).op s) =
            M.presheaf.map (homOfLE hWU).op s := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        rw [hcomp] at hW'
        apply hb
        simp only
        rw [hW', zero_smul]
      rw [← X.presheaf.germ_res_apply i1 y hyW, this, map_zero]
    intro r₁ r₂ hr
    have := hz (r₁ - r₂) (by simp only at hr; rw [sub_smul, hr, sub_self])
    exact sub_eq_zero.1 this
  · intro m
    obtain ⟨V, hyV, m', rfl⟩ := M.presheaf.exists_germ_eq m
    have hW : y ∈ U ⊓ V := ⟨hy, hyV⟩
    obtain ⟨g, hg⟩ := (h.bijective (W := U ⊓ V) inf_le_left inf_le_left).2
      (M.presheaf.map (homOfLE inf_le_right).op m')
    refine ⟨X.presheaf.germ _ y hW g, ?_⟩
    simp only at hg ⊢
    have hs : germ M s y hy = germ M (M.presheaf.map (homOfLE inf_le_left).op s) y hW :=
      (M.presheaf.germ_res_apply (homOfLE inf_le_left) y hW s).symm
    rw [hs]
    rw [← germ_smul', hg]
    exact M.presheaf.germ_res_apply (homOfLE inf_le_right) y hW m'

noncomputable def frameBasis {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (h : Scheme.Modules.IsFrameOn s U) (y : X) (hy : y ∈ U) :
    Module.Basis (Fin 1) (O y) (stalk M y) :=
  (Module.Basis.singleton (Fin 1) (O y)).map
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (O y) _ (germ M s y hy))
      (bijective_smul_germ_of_isFrameOn h y hy))

theorem frameBasis_apply {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (h : Scheme.Modules.IsFrameOn s U) (y : X) (hy : y ∈ U) (i : Fin 1) :
    frameBasis h y hy i = germ M s y hy := by
  rw [frameBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact one_smul (O y) _

theorem isLocallyFreeOfRank_one_of_isInvertible {L : X.Modules}
    (h : Scheme.Modules.IsInvertible L) : IsLocallyFreeOfRank L 1 := by
  intro x
  obtain ⟨U, s, hx, hf⟩ := h.exists_isFrameOn x
  exact ⟨U, hx, fun _ => s, fun y hy => ⟨frameBasis hf y hy, fun i => frameBasis_apply hf y hy i⟩⟩

theorem eq_of_isLocallyFreeOfRank {M M' : X.Modules} (e : M ≅ M') {n m : ℕ}
    (h : IsLocallyFreeOfRank M n) (h' : IsLocallyFreeOfRank M' m) [Nonempty X] : n = m := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hx, s, hs⟩ := h x
  obtain ⟨b, -⟩ := hs x hx
  obtain ⟨U', hx', s', hs'⟩ := h' x
  obtain ⟨b', -⟩ := hs' x hx'
  have h1 := Module.finrank_eq_card_basis (b.map (stalkEquiv e x))
  have h2 := Module.finrank_eq_card_basis b'
  simpa using h1.symm.trans h2

theorem isLine_of_isInvertible {L : X.Modules} (h : Scheme.Modules.IsInvertible L) :
    IsLine L := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := h.1 x
  refine ⟨U, hx, ⟨?_⟩⟩
  let F := (Scheme.Modules.overEquiv U).functor
  have e1 : F.obj (SheafOfModules.over L U) ≅
      F.obj (SheafOfModules.over (SheafOfModules.unit X.ringCatSheaf) U) :=
    (Scheme.Modules.overFunctorEquiv U).app L ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app L ≪≫ e ≪≫
      (Scheme.Modules.pullbackUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app _).symm
  exact (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso e1 ≪≫ Iso.refl _

theorem idealAt_top (x : X) : idealAt (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨_, ⟨V, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  obtain ⟨U, rfl⟩ : ∃ U : X.Opens, U = V := ⟨V, rfl⟩
  apply eq_top_iff.mpr
  have h1 : ((⊤ : X.IdealSheafData).ideal ⟨U, hU⟩).map
      (X.presheaf.germ U x hxU).hom = ⊤ := by
    simp only [Scheme.IdealSheafData.ideal_top]
    exact Ideal.map_top _
  rw [← h1]
  unfold idealAt
  exact le_iSup₂_of_le (f := fun (V : X.affineOpens) (hx : x ∈ V.1) =>
    ((⊤ : X.IdealSheafData).ideal V).map (X.presheaf.germ V x hx).hom) ⟨U, hU⟩ hxU le_rfl

theorem lineOf_top_unit : LineOf (⊤ : X.IdealSheafData) (SheafOfModules.unit X.ringCatSheaf) := by
  refine ⟨isLine_of_isInvertible (Scheme.Modules.isInvertible_unit X),
    Scheme.Modules.unitSection ⊤, fun x => ?_⟩
  let b := frameBasis (Scheme.Modules.isFrameOn_unitSection (U := ⊤) ⊤) x trivial
  let e : stalk (𝟙_ X.Modules) x ≃ₗ[O x] O x :=
    b.equivFun.trans (LinearEquiv.funUnique (Fin 1) (O x) (O x))
  have hv : e (germ (𝟙_ X.Modules) (Scheme.Modules.unitSection ⊤) x trivial) = 1 := by
    have hb : germ (𝟙_ X.Modules) (Scheme.Modules.unitSection ⊤) x trivial = b 0 :=
      (frameBasis_apply _ _ _ 0).symm
    rw [hb]
    change b.equivFun (b 0) default = 1
    rw [Module.Basis.equivFun_self]
    simp
  refine ⟨e, ?_⟩
  dsimp only
  erw [hv, idealAt_top]
  exact ⟨Ideal.span_singleton_one.symm, Submonoid.one_mem _⟩

/-- The morphism `𝒪 → B` given by a global section. -/
noncomputable def globalHom {B : X.Modules} (s : Γ(B, ⊤)) : (𝟙_ X.Modules) ⟶ B :=
  (B.unitHomEquiv.symm (PresheafOfModules.sectionsMk (M := B.val)
    (fun U => B.presheaf.map (homOfLE le_top).op s) (fun U V f => by
      change B.presheaf.map f (B.presheaf.map (homOfLE le_top).op s) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl)) :)

theorem nonempty_iso_unit_of_lineOf_top {B : X.Modules} (hB : LineOf ⊤ B) :
    Nonempty (B ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨-, s, hs⟩ := hB
  let φ : (𝟙_ X.Modules) ⟶ B := globalHom s
  have hst : ∀ x, Function.Bijective (stalkLin φ x) := by
    intro x
    obtain ⟨e, he, -⟩ := hs x
    rw [idealAt_top, eq_comm, Ideal.span_singleton_eq_top] at he
    let b := frameBasis (Scheme.Modules.isFrameOn_unitSection (U := ⊤) ⊤) x trivial
    have hb0 : b 0 = germ (𝟙_ X.Modules) (Scheme.Modules.unitSection ⊤) x trivial :=
      frameBasis_apply _ _ _ 0
    have hφ : φ.app ⊤ (Scheme.Modules.unitSection ⊤) = s := by
      change (1 : Γ(X, ⊤)) • B.presheaf.map (homOfLE le_top).op s = s
      rw [one_smul]
      change B.presheaf.map (𝟙 _) s = s
      rw [CategoryTheory.Functor.map_id]; rfl
    have key : (stalkLin φ x) ∘ (fun r : O x => r • b 0) =
        fun r : O x => r • germ B s x trivial := by
      funext r
      rw [Function.comp_apply, map_smul, hb0]
      congr 1
      refine (stalkLin_germ φ x _ _).trans ?_
      rw [hφ]
    have hb : Function.Bijective (fun r : O x => r • b 0) := by
      rw [hb0]
      exact bijective_smul_germ_of_isFrameOn
        (Scheme.Modules.isFrameOn_unitSection (U := ⊤) ⊤) x trivial
    have hc : Function.Bijective (fun r : O x => r • germ B s x trivial) := by
      have : (fun r : O x => r • germ B s x trivial) =
          e.symm ∘ (Units.mulRight he.unit) := by
        funext r
        simp only [Function.comp_apply, Units.mulRight_apply, IsUnit.unit_spec]
        apply e.injective
        rw [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]
      rw [this]
      exact e.symm.bijective.comp (Units.mulRight he.unit).bijective
    rw [← key] at hc
    exact (Function.Bijective.of_comp_iff _ hb).1 hc
  haveI : ∀ x, IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map φ.mapPresheaf) := fun x =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hst x)
  have : IsIso ((Scheme.Modules.toPresheaf X).map φ) := by
    let f : (⟨_, Scheme.Modules.isSheaf (𝟙_ X.Modules)⟩ :
        TopCat.Sheaf Ab X) ⟶ ⟨B.presheaf, Scheme.Modules.isSheaf B⟩ := ⟨φ.mapPresheaf⟩
    have hf : IsIso f := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
    have h' := (sheafToPresheaf (Opens.grothendieckTopology X) Ab).map_isIso (f := f)
    rw [Scheme.Modules.toPresheaf_map]
    exact h'
  haveI := isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)
  exact ⟨(asIso φ).symm⟩

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
/-! ## The Kähler sheaf of a smooth curve over a field -/
instance : Subsingleton (sp k) := inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem opens_sp (V : (sp k).Opens) : V = ⊥ ∨ V = ⊤ := by
  by_cases h : (V : Set (sp k)).Nonempty
  · right
    obtain ⟨p, hp⟩ := h
    ext q
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rwa [Subsingleton.elim q p]
  · left
    ext q
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hq => h ⟨q, hq⟩

theorem exists_const (V : (sp k).Opens) (a : Γ(sp k, V)) :
    ∃ b : k, π.c.app (op V) a =
      π.constToPresheaf.app (op ((TopologicalSpace.Opens.map π.base).obj V)) b := by
  rcases opens_sp V with rfl | rfl
  · haveI : Subsingleton (((TopCat.Presheaf.pushforward CommRingCat π.base).obj X.presheaf).obj
        (op ⊥)) :=
      inferInstanceAs (Subsingleton Γ(X, ⊥))
    exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨(Scheme.ΓSpecIso (.of k)).hom a, ?_⟩
    simp [Scheme.Hom.constToPresheaf, Scheme.Hom.appLE]
    have := (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id_apply a
    exact (congrArg (π.app ⊤) this).symm

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
variable {π}
/-- A derivation relative to `π.c` is one relative to the constants. -/
def toConst {N : X.Modules}
    (d : PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map π.base) N.val π.c) :
    PresheafOfModules.Derivation' N.val π.constToPresheaf where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app {U} b := by
    have h : π.constToPresheaf.app U b = X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op
        (π.c.app (op ⊤) ((Scheme.ΓSpecIso (.of k)).inv b)) := rfl
    erw [h]
    erw [d.d_map]
    exact (congrArg _ (d.d_app ((Scheme.ΓSpecIso (.of k)).inv b))).trans (map_zero _)

def ofConst {N : X.Modules} (d : PresheafOfModules.Derivation' N.val π.constToPresheaf) :
    PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map π.base) N.val π.c where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app {V} a := by
    obtain ⟨b, hb⟩ := exists_const π V.unop a
    erw [hb]
    exact d.d_app b

theorem toConst_injective {N : X.Modules} :
    Function.Injective (toConst (π := π) (N := N)) := by
  intro d₁ d₂ h
  ext U x
  exact PresheafOfModules.Derivation.congr_d h x

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
variable {π}
variable (π)
/-- The unit of sheafification, at the Kähler presheaf. -/
noncomputable def kη : π.kaehlerPresheaf ⟶ π.kaehler.val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app π.kaehlerPresheaf

noncomputable def dΩ :
    PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map π.base) π.kaehler.val π.c :=
  ofConst ((PresheafOfModules.DifferentialsConstruction.derivation' π.constToPresheaf).postcomp
    (kη π))

theorem toConst_postcomp {N : X.Modules} (h : π.kaehler ⟶ N) :
    toConst ((dΩ π).postcomp h.val) =
      (PresheafOfModules.DifferentialsConstruction.derivation' π.constToPresheaf).postcomp
        ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _ h) := by
  ext U x
  rfl

theorem isKaehler_kaehler : IsKaehlerDifferentialSheaf π π.kaehler := by
  refine ⟨dΩ π, fun N => ⟨fun h₁ h₂ hh => ?_, fun D => ?_⟩⟩
  · have := congrArg toConst hh
    simp only [toConst_postcomp] at this
    exact ((PresheafOfModules.sheafificationAdjunction _).homEquiv _ _).injective
      ((PresheafOfModules.DifferentialsConstruction.isUniversal' _).postcomp_injective _ _ this)
  · let g := (PresheafOfModules.DifferentialsConstruction.isUniversal' π.constToPresheaf).desc
      (toConst D)
    refine ⟨((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
      _ _).symm g, ?_⟩
    apply toConst_injective
    refine (toConst_postcomp π _).trans ?_
    refine (congrArg
      (PresheafOfModules.DifferentialsConstruction.derivation' π.constToPresheaf).postcomp
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
        _ _).apply_symm_apply g)).trans ?_
    exact (PresheafOfModules.DifferentialsConstruction.isUniversal' π.constToPresheaf).fac (toConst D)

theorem isLocallyFreeOfRank_kaehler [SmoothOfRelativeDimension 1 π] :
    IsLocallyFreeOfRank π.kaehler 1 :=
  isLocallyFreeOfRank_one_of_isInvertible (isInvertible_kaehler π)

theorem isLine_kaehler [SmoothOfRelativeDimension 1 π] : IsLine π.kaehler :=
  isLine_of_isInvertible (isInvertible_kaehler π)

theorem canonical_kaehler [SmoothOfRelativeDimension 1 π] : Canonical π π.kaehler :=
  ⟨isLine_kaehler π, 1, π.kaehler, isKaehler_kaehler π, isLocallyFreeOfRank_kaehler π,
    isExteriorPower_self_one _⟩

theorem isLogCanonicalBundle_kaehler [SmoothOfRelativeDimension 1 π] :
    IsLogCanonicalBundle π (vanishing (∅ : Set X))
      (tensor π.kaehler (SheafOfModules.unit X.ringCatSheaf)) := by
  rw [vanishing_empty]
  exact ⟨_, _, canonical_kaehler π, lineOf_top_unit, ⟨Iso.refl _⟩⟩

/-- Every log canonical bundle with empty boundary is the Kähler sheaf. -/
theorem nonempty_iso_kaehler_of_isLogCanonicalBundle [SmoothOfRelativeDimension 1 π] [Nonempty X]
    {L : X.Modules} (hL : IsLogCanonicalBundle π (vanishing (∅ : Set X)) L) :
    Nonempty (L ≅ π.kaehler) := by
  rw [vanishing_empty] at hL
  obtain ⟨K', B', ⟨-, n, M', hM', hfree, hext⟩, hB', ⟨e⟩⟩ := hL
  obtain ⟨eM⟩ := nonempty_iso_of_isKaehler π hM' (isKaehler_kaehler π)
  have hn : n = 1 := eq_of_isLocallyFreeOfRank eM hfree (isLocallyFreeOfRank_kaehler π)
  subst hn
  obtain ⟨eK⟩ := nonempty_iso_of_isExteriorPower_one hext
  obtain ⟨eB⟩ := nonempty_iso_unit_of_lineOf_top hB'
  obtain ⟨eU⟩ := nonempty_tensor_unit_iso π.kaehler
  exact ⟨e ≪≫ tensorCongr (eK ≪≫ eM) eB ≪≫ eU⟩

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
/-! ## Sections of tensor powers of the canonical sheaf -/

open Polynomial in
/-- Monomials `g₁^a g₂^(n-a)` are independent when `g₁/g₂` is not a constant. -/
theorem eq_zero_of_sum_mul_pow {k R : Type*} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    (ψ : k →+* R) (g₁ g₂ : R) (h2 : g₂ ≠ 0) (h1 : ∀ t : k, g₁ ≠ ψ t * g₂) (n : ℕ)
    (c : Fin (n + 1) → k)
    (hc : ∑ a : Fin (n + 1), ψ (c a) * (g₁ ^ (a : ℕ) * g₂ ^ (n - a)) = 0) : ∀ a, c a = 0 := by
  classical
  let K' := FractionRing R
  letI : Algebra k K' := ((algebraMap R K').comp ψ).toAlgebra
  have hinj : Function.Injective (algebraMap R K') := IsFractionRing.injective R K'
  have hg2 : algebraMap R K' g₂ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact h2
  set f : K' := algebraMap R K' g₁ / algebraMap R K' g₂
  let P : k[X] := ∑ a : Fin (n + 1), C (c a) * X ^ (a : ℕ)
  have hc' := congrArg (algebraMap R K') hc
  simp only [map_sum, map_zero, map_mul, map_pow] at hc'
  have hP : aeval f P = 0 := by
    have : aeval f P * algebraMap R K' g₂ ^ n = 0 := by
      rw [← hc']
      simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.2
      have e1 : algebraMap k K' (c a) = algebraMap R K' (ψ (c a)) := rfl
      rw [e1, mul_assoc]
      congr 1
      generalize (a : ℕ) = j at ha ⊢
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ha
      rw [hm, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow,
        div_mul_cancel₀ _ hg2]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff'.mp h).1 hg2
  have hP0 : P = 0 := by
    by_contra hne
    have hint : IsIntegral k f := (show IsAlgebraic k f from ⟨P, hne, hP⟩).isIntegral
    haveI := IntermediateField.isAlgebraic_adjoin_simple hint
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {f})
    have hmem : f ∈ IntermediateField.adjoin k {f} := IntermediateField.mem_adjoin_simple_self k f
    rw [hbot, IntermediateField.mem_bot] at hmem
    obtain ⟨t, ht⟩ := hmem
    apply h1 t
    apply hinj
    rw [map_mul]
    have e1 : algebraMap R K' (ψ t) = algebraMap k K' t := rfl
    rw [e1, ht]
    exact (div_mul_cancel₀ _ hg2).symm
  intro a
  have := congrArg (fun p : k[X] => p.coeff a) hP0
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single a] at this
  · simpa using this
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
variable {X : Scheme.{0}}
/-- The monomial `w 0 ⊗ w 1 ⊗ ⋯ ⊗ w (n-1)`. -/
noncomputable def mon {L : X.Modules} {U : X.Opens} (w : ℕ → Γ(L, U)) :
    (n : ℕ) → Γ(L.tensorPow n, U)
  | 0 => Scheme.Modules.unitSection U
  | n + 1 => Scheme.Modules.tensorSections (L := L.tensorPow n) (M := L) (mon w n) (w n)

theorem map_mon {L : X.Modules} {U V : X.Opens} (i : V ⟶ U) (w : ℕ → Γ(L, U)) (n : ℕ) :
    (L.tensorPow n).presheaf.map i.op (mon w n) =
      mon (fun j => L.presheaf.map i.op (w j)) n := by
  induction n with
  | zero => exact Scheme.Modules.map_unitSection i
  | succ n ih =>
    change ((L.tensorPow n) ⊗ L).presheaf.map i.op
        (Scheme.Modules.tensorSections (mon w n) (w n)) = Scheme.Modules.tensorSections _ _
    rw [Scheme.Modules.map_tensorSections, ih]

theorem mon_smul {L : X.Modules} {U : X.Opens} (e : Γ(L, U)) (g : ℕ → Γ(X, U)) (n : ℕ) :
    mon (fun j => g j • e) n =
      (∏ j ∈ Finset.range n, g j) • Scheme.Modules.tensorPowSection e n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_smul]
    rfl
  | succ n ih =>
    change Scheme.Modules.tensorSections (mon _ n) (g n • e) = _
    rw [ih, Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right,
      smul_smul, Finset.prod_range_succ, mul_comm]
    rfl

theorem lmap_lmap (L : X.Modules) {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (s : Γ(L, U)) :
    L.presheaf.map (homOfLE h₁).op (L.presheaf.map (homOfLE h₂).op s) =
      L.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem lmap_refl (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) :
    L.presheaf.map (homOfLE (le_refl U)).op s = s := by
  rw [show (homOfLE (le_refl U)) = 𝟙 U from rfl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- On an integral scheme, a section of an invertible sheaf vanishing on a nonempty open
vanishes. -/
theorem eq_zero_of_restrict_eq_zero [IsIntegral X] {L : X.Modules}
    (hL : Scheme.Modules.IsInvertible L) {U : X.Opens} (hU : (U : Set X).Nonempty)
    (s : Γ(L, ⊤)) (hs : L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = 0) : s = 0 := by
  have hsheaf : TopCat.Presheaf.IsSheaf L.presheaf := L.isSheaf
  apply TopCat.Presheaf.section_ext ⟨L.presheaf, hsheaf⟩ ⊤ s 0
  intro x hx
  obtain ⟨V, e, hxV, he⟩ := hL.exists_isFrameOn x
  obtain ⟨h, hh⟩ := (he (le_refl V) (le_refl V)).2 (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)
  -- `h • e = s|_V`
  have hVU : ((V ⊓ U : X.Opens) : Set X).Nonempty := by
    have := nonempty_preirreducible_inter V.isOpen U.isOpen ⟨x, hxV⟩ hU
    simpa using this
  haveI : Nonempty (V ⊓ U : X.Opens) := hVU.to_subtype
  have h0 : X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op h = 0 := by
    rw [← (he.smul_eq_zero_iff (W := V ⊓ U) inf_le_left inf_le_left)]
    have e1 := congrArg (L.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) hh
    simp only at e1
    rw [Scheme.Modules.map_smul, lmap_lmap, lmap_lmap] at e1
    rw [e1, ← lmap_lmap L (inf_le_right : V ⊓ U ≤ U) le_top, hs, map_zero]
  have hh0 : h = 0 := map_injective_of_isIntegral X (homOfLE (inf_le_left : V ⊓ U ≤ V))
    (h0.trans (map_zero _).symm)
  rw [hh0] at hh
  simp only [zero_smul] at hh
  have := TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE (le_top : V ≤ ⊤)) x hxV s
  change L.presheaf.germ ⊤ x hx s = L.presheaf.germ ⊤ x hx 0
  rw [← this, ← hh, map_zero, map_zero]

theorem prod_ite_lt {R : Type*} [CommMonoid R] (x y : R) {a n : ℕ} (ha : a ≤ n) :
    ∏ j ∈ Finset.range n, (if j < a then x else y) = x ^ a * y ^ (n - a) := by
  rw [← Finset.prod_range_mul_prod_Ico _ ha]
  congr 1
  · rw [Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj)), Finset.prod_const,
      Finset.card_range]
  · rw [Finset.prod_congr rfl (fun j hj => if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1)),
      Finset.prod_const, Nat.card_Ico]

theorem linearIndependent_mon {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
    (π : X ⟶ sp k) {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) (ω₁ ω₂ : Γ(L, ⊤))
    (h2 : ω₂ ≠ 0) (h1 : letI := globals π L; ∀ t : k, t • ω₂ ≠ ω₁) (n : ℕ) :
    letI := globals π (L.tensorPow n)
    LinearIndependent k
      (fun a : Fin (n + 1) => mon (fun j => if j < (a : ℕ) then ω₁ else ω₂) n) := by
  letI := globals π (L.tensorPow n)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, e, hxU, he⟩ := hL.exists_isFrameOn x
  have hUne : (U : Set X).Nonempty := ⟨x, hxU⟩
  haveI : Nonempty U := hUne.to_subtype
  let φ : k →+* Γ(X, ⊤) := π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let ψ : k →+* Γ(X, U) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp φ
  obtain ⟨g₁, hg₁⟩ := (he (le_refl U) (le_refl U)).2
    (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ω₁)
  obtain ⟨g₂, hg₂⟩ := (he (le_refl U) (le_refl U)).2
    (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ω₂)
  simp only [lmap_refl] at hg₁ hg₂
  have hres : ∀ a : Fin (n + 1),
      (L.tensorPow n).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (c a • mon (fun j => if j < (a : ℕ) then ω₁ else ω₂) n) =
      (ψ (c a) * (g₁ ^ (a : ℕ) * g₂ ^ (n - a))) • Scheme.Modules.tensorPowSection e n := by
    intro a
    change (L.tensorPow n).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (φ (c a) • mon (fun j => if j < (a : ℕ) then ω₁ else ω₂) n) = _
    rw [Scheme.Modules.map_smul, map_mon]
    have hw : (fun j => L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (if j < (a : ℕ) then ω₁ else ω₂)) = fun j => (if j < (a : ℕ) then g₁ else g₂) • e := by
      funext j
      split_ifs
      · exact hg₁.symm
      · exact hg₂.symm
    rw [hw, mon_smul, smul_smul, prod_ite_lt _ _ (Nat.lt_succ_iff.mp a.2)]
    rfl
  have key : ∑ a : Fin (n + 1), ψ (c a) * (g₁ ^ (a : ℕ) * g₂ ^ (n - a)) = 0 := by
    have := congrArg ((L.tensorPow n).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) hc
    rw [map_sum, map_zero] at this
    simp only [hres, ← Finset.sum_smul] at this
    have hf := (he.tensorPowSection n).smul_eq_zero_iff (le_refl U) (le_refl U)
      (∑ a : Fin (n + 1), ψ (c a) * (g₁ ^ (a : ℕ) * g₂ ^ (n - a)))
    rw [lmap_refl] at hf
    exact hf.1 this
  apply eq_zero_of_sum_mul_pow ψ g₁ g₂ _ _ n c key
  · rintro rfl
    apply h2
    apply eq_zero_of_restrict_eq_zero hL hUne
    rw [← hg₂, zero_smul]
  · intro t ht
    apply h1 t
    letI := globals π L
    rw [← sub_eq_zero]
    apply eq_zero_of_restrict_eq_zero hL hUne
    rw [map_sub, ← hg₁, ht]
    change L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ t • ω₂) - _ = 0
    rw [Scheme.Modules.map_smul, ← hg₂, mul_smul]
    exact sub_self _

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k)
/-- The Vojta bundle's tensor powers are the library's. -/
noncomputable def libTensorPowIso (L : X.Modules) : (n : ℕ) → (tensorPow L n ≅ L.tensorPow n)
  | 0 => Iso.refl _
  | n + 1 => eqToIso (tensorPow_succ L n) ≪≫ tensorIsoLib _ _ ≪≫
      whiskerRightIso (libTensorPowIso L n) L

/-- Two independent differentials give `n + 1` independent sections of `Ω^{⊗n}`. -/
theorem le_dimensionOfSections_tensorPow_kaehler [IsAlgClosed k] [IsIntegral X] [IsProper π]
    [SmoothOfRelativeDimension 1 π]
    (h2 : 2 ≤ dimensionOfSections π π.kaehler) (n : ℕ) :
    n + 1 ≤ dimensionOfSections π (tensorPow π.kaehler n) := by
  have hΩ := isInvertible_kaehler π
  have hfin := finite_globals_of_isInvertible π hΩ
  -- two independent differentials
  obtain ⟨ω₁, ω₂, h2', h1'⟩ : ∃ ω₁ ω₂ : Γ(π.kaehler, ⊤), ω₂ ≠ 0 ∧
      (letI := globals π π.kaehler; ∀ t : k, t • ω₂ ≠ ω₁) := by
    letI := globals π π.kaehler
    unfold dimensionOfSections at h2
    let b := Module.finBasis k Γ(π.kaehler, ⊤)
    have hli : LinearIndependent k ![b ⟨0, by omega⟩, b ⟨1, by omega⟩] := by
      have : ![b ⟨0, by omega⟩, b ⟨1, by omega⟩] =
          b ∘ ![(⟨0, by omega⟩ : Fin (Module.finrank k Γ(π.kaehler, ⊤))), ⟨1, by omega⟩] := by
        funext i; fin_cases i <;> rfl
      rw [this]
      exact b.linearIndependent.comp _ (by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    exact ⟨_, _, b.ne_zero _, (LinearIndependent.pair_iff' (b.ne_zero _)).1 hli⟩
  rw [dimensionOfSections_congr π (libTensorPowIso π.kaehler n)]
  have hinv : Scheme.Modules.IsInvertible (π.kaehler.tensorPow n) :=
    isInvertible_of_iso (isInvertible_tensorPow hΩ n) (libTensorPowIso π.kaehler n)
  have hfin' := finite_globals_of_isInvertible π hinv
  have hli := linearIndependent_mon π hΩ ω₁ ω₂ h2' h1' n
  unfold dimensionOfSections
  letI := globals π (π.kaehler.tensorPow n)
  simpa using hli.fintype_card_le_finrank

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge.PartF4
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable (K F : Type) [Field K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase]
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
noncomputable abbrev Xbar : Scheme.{0} := pullback M.toBase (OAI.NumberTheory.Vojta.barMap K)

instance : Subsingleton (Spec (CommRingCat.of (AlgebraicClosure K))) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (AlgebraicClosure K)))

instance isIntegral_Xbar : IsIntegral (Xbar K F M) :=
  GeometricallyIntegral.isIntegral_of_subsingleton
    (pullback.snd M.toBase (OAI.NumberTheory.Vojta.barMap K))

instance smooth_snd :
    SmoothOfRelativeDimension 1 (pullback.snd M.toBase (OAI.NumberTheory.Vojta.barMap K)) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback M.toBase (OAI.NumberTheory.Vojta.barMap K)) M.smooth

theorem topologicalKrullDim_Xbar : topologicalKrullDim (Xbar K F M) = 1 := by
  have h := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    (pullback.snd M.toBase (OAI.NumberTheory.Vojta.barMap K)) 1
    (Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure K)))) (by
      obtain ⟨x⟩ := (inferInstance : Nonempty (Xbar K F M))
      exact ⟨x, Subsingleton.elim _ _⟩)
  have hu : (pullback.snd M.toBase (OAI.NumberTheory.Vojta.barMap K)).base ⁻¹'
      {Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure K)))} = Set.univ := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [hu] at h
  rw [Nat.cast_one] at h
  rw [← h]
  exact (Homeomorph.Set.univ (Xbar K F M)).isHomeomorph.topologicalKrullDim_eq.symm

/-- A positive-dimensional integral closed subscheme of `X̄` is everything. -/
theorem range_eq_univ {Y : Scheme.{0}} (i : Y ⟶ Xbar K F M)
    (hi : OAI.NumberTheory.Vojta.IsPositiveDimensionalSubvariety i) :
    Set.range i = Set.univ := by
  obtain ⟨hY, hcl, hpos⟩ := hi
  by_contra hne
  have hY' : IrreducibleSpace Y := inferInstance
  have hclE : Topology.IsClosedEmbedding i := hcl.isClosedEmbedding
  have hZ : IsClosed (Set.range i) := hclE.isClosed_range
  obtain ⟨a, b, hab⟩ := Order.krullDim_pos_iff.mp hpos
  let g : TopologicalSpace.IrreducibleCloseds Y → TopologicalSpace.IrreducibleCloseds (Xbar K F M) :=
    fun A => ⟨i '' A, A.isIrreducible.image _ i.continuous.continuousOn,
      hclE.isClosedMap _ A.isClosed⟩
  have hg : StrictMono g := by
    intro A B hAB
    refine lt_of_le_of_ne ?_ ?_
    · intro x ⟨y, hy, hyx⟩
      exact ⟨y, hAB.le hy, hyx⟩
    · intro h
      have : (i '' A : Set _) = i '' B :=
        congrArg (fun C : TopologicalSpace.IrreducibleCloseds (Xbar K F M) => (C : Set (Xbar K F M))) h
      have := hclE.injective.image_injective this
      exact hAB.ne (SetLike.coe_injective this)
  let T : TopologicalSpace.IrreducibleCloseds (Xbar K F M) :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  have hbT : g b < T := by
    refine lt_of_le_of_ne (fun x _ => Set.mem_univ x) ?_
    intro h
    apply hne
    have h1 : (i '' b : Set _) = Set.univ :=
      congrArg (fun C : TopologicalSpace.IrreducibleCloseds (Xbar K F M) => (C : Set (Xbar K F M))) h
    refine Set.eq_univ_of_univ_subset ?_
    rw [← h1]
    rintro x ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  let s : LTSeries (TopologicalSpace.IrreducibleCloseds (Xbar K F M)) :=
    ((RelSeries.singleton _ (g a)).snoc (g b) (by simpa using hg hab)).snoc T (by simpa using hbT)
  have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Xbar K F M) := by
    have := Order.LTSeries.length_le_krullDim s
    unfold topologicalKrullDim
    simpa [s] using this
  rw [topologicalKrullDim_Xbar K F M] at h2
  norm_num at h2

end FaltingsBridge.PartF4
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge.PartF4
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta in
/-- `GeneralType` with empty divisor transports along an isomorphism. -/
theorem generalType_of_iso {X Y : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ sp k) (i : Y ⟶ X)
    [IsIso i] (h : GeneralType π (∅ : Set X)) :
    GeneralType (i ≫ π) (∅ : Set Y) := by
  obtain ⟨V, f, ⟨hI, hS, hP, hB, hN⟩, hBig⟩ := h
  have e : (f ≫ inv i) ≫ i ≫ π = f ≫ π := by simp
  refine ⟨V, f ≫ inv i, ?_, ?_⟩
  · simp only [Resolution, Set.preimage_empty] at hN ⊢
    rw [e]
    refine ⟨hI, hS, hP, ?_, hN⟩
    obtain ⟨U, j, h1, h2, h3, h4⟩ := hB
    refine ⟨U, j, h1, h2, ?_, ?_⟩
    · rw [← Category.assoc]; infer_instance
    · rw [← Category.assoc]; infer_instance
  · simp only [logK, Set.preimage_empty] at hBig ⊢
    rw [e]
    exact hBig

theorem E_toBase_eq_empty (K F : Type) [Field K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase]
    (hP : OAI.NumberTheory.Vojta.Pair M.toBase ∅) :
    OAI.NumberTheory.Vojta.E M.toBase ∅ = ∅ := by
  unfold OAI.NumberTheory.Vojta.E OAI.NumberTheory.Vojta.exceptionalUnion
  rw [Set.preimage_empty]
  convert Set.image_empty _
  ext x
  simp only [Set.empty_union, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro Y i hi _ hnot hx
  apply hnot
  have hsurj : Surjective i := ⟨fun x => by
    have := range_eq_univ K F M i hi
    exact (Set.eq_univ_iff_forall.mp this x)⟩
  haveI : IsClosedImmersion i := hi.2.1
  haveI : IsReduced (Xbar K F M) := inferInstance
  haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  rw [Set.preimage_empty]
  exact generalType_of_iso _ i hP

end FaltingsBridge.PartF4
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias E_toBase_eq_empty := FaltingsBridge.PartF4.E_toBase_eq_empty

end FaltingsBridge
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite
open scoped TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace FaltingsBridge.PartF3b
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  (M : AlgebraicCurve.CurveModel K F)
/-! # Part F3b, genus: `genusFF K F ≤ h⁰(X̄, Ω)` through two-chart Čech cohomology -/
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
omit [CharZero K] in
theorem genusFF_functionField :
    letI := (baseToFunctionField M.toBase).toAlgebra
    genusFF K M.C.functionField = genusFF K F := by
  letI := (baseToFunctionField M.toBase).toAlgebra
  exact (genusFF_eq_of_algEquiv (AlgEquiv.ofRingEquiv (f := M.ffEquiv) M.ffEquiv_algebraMap)).symm

theorem finrank_H1_eq (𝒱 : M.C.TwoAffineOpenCover) (hg : 1 ≤ genusFF K F) :
    Module.Finite K (𝒱.structureSheafSections M.toBase).H1 ∧
      Module.finrank K (𝒱.structureSheafSections M.toBase).H1 = genusFF K F := by
  letI := (baseToFunctionField M.toBase).toAlgebra
  have hgen := genusFF_functionField M
  haveI : IsCurveOver K M.C.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase (RingEquiv.refl _)
      (fun _ => rfl)
  haveI : Algebra.EssFiniteType K M.C.functionField := essFiniteType_functionField M.toBase
  have hpos : 0 < genusFF K M.C.functionField := by omega
  haveI : Module.Free K (H1 (0 : Divisor K M.C.functionField)) := Module.Free.of_divisionRing K _
  haveI hfin : Module.Finite K (H1 (0 : Divisor K M.C.functionField)) :=
    Module.finite_of_finrank_pos hpos
  haveI : Nonempty (Place K M.C.functionField) := by
    by_contra h
    rw [not_nonempty_iff] at h
    haveI : Subsingleton (H1 (0 : Divisor K M.C.functionField)) := by
      haveI : Subsingleton (repartitions K M.C.functionField) := by
        constructor; intro a b; ext v; exact h.elim v
      infer_instance
    have : genusFF K M.C.functionField = 0 := Module.finrank_zero_of_subsingleton
    omega
  haveI := finiteDimensional_lSpace_zero K M.C.functionField
  obtain ⟨e, -⟩ := exists_linearEquiv_adeleSpaceQuot_H1 (K := K) (F := M.C.functionField) 0
  have hidx : IndexOfSpecialtyFinite K M.C.functionField := ⟨0, Module.Finite.equiv e.symm⟩
  obtain ⟨γ, D₀, hR⟩ := exists_riemannGenusReachedAt_of_bounded
    (riemannGenusBounded_of_indexFinite hidx)
  obtain ⟨-, h1, -, h2⟩ := finite_H0_H1_structureSheaf_of_smoothProperCurve 𝒱 M.toBase
    inferInstance inferInstance ⟨γ, D₀, hR⟩
  exact ⟨h1, h2.trans hgen⟩

omit [CharZero K] in
theorem nonempty_twoAffineOpenCover : Nonempty M.C.TwoAffineOpenCover := by
  obtain ⟨U, V, hU, hV, hUV, h⟩ :=
    exists_isAffineOpen_sup_eq_top M.toBase M.finset_subset_affineOpen
  exact ⟨⟨U, V, hU, hV, h, hUV⟩⟩

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite
open scoped TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace FaltingsBridge.PartF3b
/-- The cokernel of a base-changed map over a field extension. -/
theorem finrank_quot_baseChange {k L V W : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) :
    Module.finrank L ((L ⊗[k] W) ⧸ LinearMap.range (f.baseChange L)) =
      Module.finrank k (W ⧸ LinearMap.range f) := by
  let g : L ⊗[k] W →ₗ[L] L ⊗[k] (W ⧸ LinearMap.range f) := (LinearMap.range f).mkQ.baseChange L
  have hex : Function.Exact f (LinearMap.range f).mkQ :=
    LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have hex' : Function.Exact (f.baseChange L) g :=
    Module.Flat.lTensor_exact L hex
  have hsurj : Function.Surjective g :=
    LinearMap.lTensor_surjective L (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker g = LinearMap.range (f.baseChange L) := by
    ext x
    exact hex' x
  rw [← hker, (g.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_baseChange]

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite
open scoped TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace FaltingsBridge.PartF3b
open OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ Spec (.of k))
theorem kts_map {U V : X.Opens} (h : V ≤ U) (ω : π.kaehlerPresheaf.obj (op U)) :
    π.kaehlerToSections V (π.kaehlerPresheaf.map (homOfLE h).op ω) =
      π.kaehler.presheaf.map (homOfLE h).op (π.kaehlerToSections U ω) :=
  PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      π.kaehlerPresheaf) (homOfLE h).op ω

noncomputable def ηe {U : X.Opens} (hU : IsAffineOpen U) :
    π.kaehlerPresheaf.obj (op U) ≃ₗ[Γ(X, U)] Γ(π.kaehler, U) :=
  LinearEquiv.ofBijective (π.kaehlerToSectionsₗ U)
    (π.kaehlerToSections_bijective_of_isAffineOpen hU)

theorem res_globals_smul {U : X.Opens} (c : k) (s : Γ(π.kaehler, ⊤)) :
    letI := globals π π.kaehler
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    π.kaehler.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (c • s) =
      (algebraMap k Γ(X, U) c) • π.kaehler.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  letI := globals π π.kaehler
  change π.kaehler.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    ((π.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) • s) = _
  rw [Scheme.Modules.map_smul]
  rfl

/-- Restrict a global differential to an affine open and read it in `Ω_{Γ(U)/k}`. -/
noncomputable def resΩ {U : X.Opens} (hU : IsAffineOpen U) :
    letI := globals π π.kaehler
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    Γ(π.kaehler, ⊤) →ₗ[k] Ω[Γ(X, U)⁄k] :=
  letI := globals π π.kaehler
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
  { toFun := fun s => (ηe π hU).symm (π.kaehler.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)
    map_add' := fun s t => by
      simp only [map_add]
      rfl
    map_smul' := fun c s => by
      rw [res_globals_smul]
      erw [LinearEquiv.map_smul]
      exact algebraMap_smul (Γ(X, U)) c _ }

theorem kts_resΩ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(π.kaehler, ⊤)) :
    π.kaehlerToSections U (resΩ π hU s) = π.kaehler.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s :=
  (ηe π hU).apply_symm_apply _

theorem finrank_kaehlerH0_le (𝒲 : X.TwoAffineOpenCover)
    (hfin : letI := globals π π.kaehler; Module.Finite k Γ(π.kaehler, ⊤)) :
    Module.finrank k (𝒲.kaehlerSections π).H0 ≤ dimensionOfSections π π.kaehler := by
  letI := globals π π.kaehler
  let S := 𝒲.kaehlerSections π
  let Φ0 : Γ(π.kaehler, ⊤) →ₗ[k] S.M0 := resΩ π 𝒲.isAffineOpen_U0
  let Φ1 : Γ(π.kaehler, ⊤) →ₗ[k] S.M1 := resΩ π 𝒲.isAffineOpen_U1
  have hr0 : ∀ ω : S.M0, π.kaehlerToSections (𝒲.U0 ⊓ 𝒲.U1) (S.r0 ω) =
      π.kaehler.presheaf.map (homOfLE (inf_le_left : 𝒲.U0 ⊓ 𝒲.U1 ≤ 𝒲.U0)).op
        (π.kaehlerToSections 𝒲.U0 ω) := fun ω => kts_map π inf_le_left ω
  have hr1 : ∀ ω : S.M1, π.kaehlerToSections (𝒲.U0 ⊓ 𝒲.U1) (S.r1 ω) =
      π.kaehler.presheaf.map (homOfLE (inf_le_right : 𝒲.U0 ⊓ 𝒲.U1 ≤ 𝒲.U1)).op
        (π.kaehlerToSections 𝒲.U1 ω) := fun ω => kts_map π inf_le_right ω
  have hinj := (π.kaehlerToSections_bijective_of_isAffineOpen 𝒲.isAffineOpen_inf).1
  have hmem : ∀ s, (Φ0 s, Φ1 s) ∈ S.H0 := by
    intro s
    rw [TwoChartCech.Sections.mem_H0_iff]
    apply hinj
    rw [hr0, hr1]
    change π.kaehler.presheaf.map _ (π.kaehlerToSections 𝒲.U0 (resΩ π 𝒲.isAffineOpen_U0 s)) =
      π.kaehler.presheaf.map _ (π.kaehlerToSections 𝒲.U1 (resΩ π 𝒲.isAffineOpen_U1 s))
    rw [kts_resΩ, kts_resΩ, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  let Φ : Γ(π.kaehler, ⊤) →ₗ[k] S.H0 := LinearMap.codRestrict S.H0 (Φ0.prod Φ1) hmem
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨ω0, ω1⟩, hω⟩
    rw [TwoChartCech.Sections.mem_H0_iff] at hω
    let t0 := π.kaehlerToSections 𝒲.U0 ω0
    let t1 := π.kaehlerToSections 𝒲.U1 ω1
    have hagree : π.kaehler.presheaf.map (homOfLE (inf_le_left : 𝒲.U0 ⊓ 𝒲.U1 ≤ 𝒲.U0)).op t0 =
        π.kaehler.presheaf.map (homOfLE (inf_le_right : 𝒲.U0 ⊓ 𝒲.U1 ≤ 𝒲.U1)).op t1 := by
      rw [← hr0, ← hr1]
      exact congrArg _ hω
    let U : Bool → X.Opens := fun b => match b with | false => 𝒲.U0 | true => 𝒲.U1
    let sf : ∀ b : Bool, ToType (π.kaehler.presheaf.obj (op (U b))) := fun b =>
      match b with | false => t0 | true => t1
    have hcompat : TopCat.Presheaf.IsCompatible π.kaehler.presheaf U sf := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact hagree
      · have e1 := congrArg (π.kaehler.presheaf.map
          (homOfLE (le_of_eq (inf_comm 𝒲.U1 𝒲.U0))).op) hagree
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at e1
        exact e1.symm
      · rfl
    obtain ⟨g, hg, -⟩ := (Scheme.Modules.isSheaf π.kaehler).isSheafUniqueGluing U sf hcompat
    have htop : (⊤ : X.Opens) ≤ iSup U := by
      rw [← 𝒲.sup_eq_top, sup_le_iff]
      exact ⟨le_iSup U false, le_iSup U true⟩
    let t : Γ(π.kaehler, ⊤) := π.kaehler.presheaf.map (homOfLE htop).op g
    have ht : ∀ b : Bool, π.kaehler.presheaf.map (homOfLE (le_top : U b ≤ ⊤)).op t = sf b := by
      intro b
      rw [← hg b]
      change (π.kaehler.presheaf.map _ ≫ π.kaehler.presheaf.map _) g = _
      rw [← Functor.map_comp]
      rfl
    refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (ηe π 𝒲.isAffineOpen_U0).symm (π.kaehler.presheaf.map _ t) = ω0
      rw [ht false]
      exact (ηe π 𝒲.isAffineOpen_U0).symm_apply_apply ω0
    · change (ηe π 𝒲.isAffineOpen_U1).symm (π.kaehler.presheaf.map _ t) = ω1
      rw [ht true]
      exact (ηe π 𝒲.isAffineOpen_U1).symm_apply_apply ω1
  have h := LinearMap.finrank_range_le Φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
  exact h

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite
open scoped TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace FaltingsBridge.PartF3b
variable (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
  (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase]
open OAI.NumberTheory.Vojta
instance : Subsingleton (Spec (CommRingCat.of (AlgebraicClosure K))) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (AlgebraicClosure K)))

instance isIntegral_geom : IsIntegral (pullback M.toBase (barMap K)) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (geom M.toBase)

instance isProper_geom : IsProper (geom M.toBase) := by
  haveI := M.isProper
  infer_instance

instance smoothOfRelativeDimension_geom : SmoothOfRelativeDimension 1 (geom M.toBase) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback M.toBase (barMap K)) M.smooth

omit [CharZero K] in
theorem topologicalKrullDim_geom :
    topologicalKrullDim ↥(pullback M.toBase (barMap K)) = 1 := by
  have h := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    (geom M.toBase) 1
    (Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure K)))) (by
      obtain ⟨x⟩ := (inferInstance : Nonempty ↥(pullback M.toBase (barMap K)))
      exact ⟨x, Subsingleton.elim _ _⟩)
  have hu : (geom M.toBase).base ⁻¹'
      {Classical.arbitrary (Spec (CommRingCat.of (AlgebraicClosure K)))} = Set.univ := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [hu] at h
  rw [Nat.cast_one] at h
  rw [← h]
  exact (Homeomorph.Set.univ ↥(pullback M.toBase (barMap K))).isHomeomorph.topologicalKrullDim_eq.symm

/-- The genus of the geometric fibre is the genus of `F/K`. -/
theorem genusFF_geom (𝒱 : M.C.TwoAffineOpenCover) (hg : 1 ≤ genusFF K F) :
    letI := (baseToFunctionField (geom M.toBase)).toAlgebra
    genusFF (AlgebraicClosure K) (pullback M.toBase (barMap K)).functionField = genusFF K F := by
  obtain ⟨-, -, h⟩ := Scheme.TwoAffineOpenCover.finrank_cechDiff_baseChange_of_isAlgClosed 𝒱
    M.toBase (AlgebraicClosure K)
  rw [← h, finrank_quot_baseChange]
  exact (finrank_H1_eq M 𝒱 hg).2

/-- `h⁰` of the two-chart Kähler complex of `X̄` is the genus of `F/K`. -/
theorem finrank_kaehlerH0_geom (𝒱 : M.C.TwoAffineOpenCover) (hg : 1 ≤ genusFF K F) :
    Module.finrank (AlgebraicClosure K)
      ((𝒱.pullback M.toBase (AlgebraicClosure K)).kaehlerSections (geom M.toBase)).H0 =
      genusFF K F := by
  obtain ⟨-, h⟩ := finite_and_finrank_kaehlerSections_H0_eq_genusFF_of_isAlgClosed
    (𝒱.pullback M.toBase (AlgebraicClosure K)) (geom M.toBase)
  rw [h]
  exact genusFF_geom K F M 𝒱 hg

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
variable (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
  (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase]
/-! ## The geometric fibre of the curve model -/
/-- `h⁰(X̄, Ω) ≥ 2` when the genus is at least two. -/
theorem two_le_dimensionOfSections_kaehler (hg : 2 ≤ AlgebraicCurve.genusFF K F) :
    2 ≤ dimensionOfSections (geom M.toBase) (geom M.toBase).kaehler := by
  obtain ⟨𝒱⟩ := nonempty_twoAffineOpenCover M
  have h1 := finrank_kaehlerH0_geom K F M 𝒱 (by omega)
  have h2 := finrank_kaehlerH0_le (geom M.toBase) (𝒱.pullback M.toBase (AlgebraicClosure K))
    (finite_globals_of_isInvertible _ (isInvertible_kaehler _))
  omega

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
namespace FaltingsBridge.PartF3b
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open OAI.NumberTheory.Vojta
theorem big_geom (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase]
    (hg : 2 ≤ AlgebraicCurve.genusFF K F) :
    OAI.NumberTheory.Vojta.Big
      (𝟙 (pullback M.toBase (OAI.NumberTheory.Vojta.barMap K)) ≫
        OAI.NumberTheory.Vojta.geom M.toBase)
      (OAI.NumberTheory.Vojta.logK (OAI.NumberTheory.Vojta.geom M.toBase) ∅
        (𝟙 (pullback M.toBase (OAI.NumberTheory.Vojta.barMap K)))) := by
  unfold logK
  rw [Set.preimage_empty, Category.id_comp]
  set π := geom M.toBase
  haveI : Nonempty ↥(pullback M.toBase (barMap K)) := inferInstance
  have hex : IsLogCanonicalBundle π (vanishing (∅ : Set _))
      (logCanonicalBundle π (vanishing (∅ : Set _))) := by
    unfold logCanonicalBundle
    exact Classical.epsilon_spec ⟨_, isLogCanonicalBundle_kaehler π⟩
  obtain ⟨e⟩ := nonempty_iso_kaehler_of_isLogCanonicalBundle π hex
  refine ⟨1, by exact_mod_cast topologicalKrullDim_geom K F M, 1, ?_⟩
  refine Filter.Eventually.frequently (Filter.eventually_atTop.2 ⟨1, fun n _ => ?_⟩)
  rw [dimensionOfSections_congr π (tensorPowIso e n), pow_one, one_mul]
  have := le_dimensionOfSections_tensorPow_kaehler π
    (two_le_dimensionOfSections_kaehler K F M hg) n
  omega

end FaltingsBridge.PartF3b
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
alias big_geom := FaltingsBridge.PartF3b.big_geom

/-- (F3) Genus at least two: the geometric fibre is of general type. -/
theorem pair_toBase (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) [GeometricallyIntegral M.toBase]
    (hg : 2 ≤ AlgebraicCurve.genusFF K F) :
    OAI.NumberTheory.Vojta.Pair M.toBase ∅ := by
  unfold OAI.NumberTheory.Vojta.Pair
  rw [Set.preimage_empty]
  exact ⟨_, 𝟙 _, resolution_geom K F M, big_geom K F M hg⟩

/-! ## Assembly -/
theorem faltings_type0 (K F : Type) [Field K] [Field F] [Algebra K F] [NumberField K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F]
    (h : 2 ≤ LeanEval.AlgebraicGeometry.Faltings.genus K F) :
    {v : LeanEval.AlgebraicGeometry.Faltings.Place K F |
      Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite := by
  classical
  obtain ⟨φ, hφinj, hφdeg⟩ := exists_place_of_rank_eq_one K F
  rcases isEmpty_or_nonempty {v : LeanEval.AlgebraicGeometry.Faltings.Place K F //
      Module.rank K (IsLocalRing.ResidueField v) = 1} with hE | hne
  · have : {v : LeanEval.AlgebraicGeometry.Faltings.Place K F |
        Module.rank K (IsLocalRing.ResidueField v) = 1} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hv => hE.false ⟨v, hv⟩
    rw [this]
    exact Set.finite_empty
  obtain ⟨v₀⟩ := hne
  have hC := constantsAreBase_of_deg_eq_one K F (φ v₀) (hφdeg v₀)
  obtain ⟨M⟩ := AlgebraicCurve.CurveModel.nonempty_of_perfectField K F
    (exists_transcendental_finiteDimensional K F)
  haveI := geometricallyIntegral_toBase K F M hC
  have hg : 2 ≤ AlgebraicCurve.genusFF K F := genus_eq_genusFF K F ▸ h
  have hP := pair_toBase K F M hg
  have hEmp := E_toBase_eq_empty K F M hP
  have hproj := projective_toBase K F M
  have hfgQ : (⊤ : IntermediateField ℚ K).FG := IntermediateField.fg_top ℚ K
  have hfgK : (⊤ : IntermediateField K K).FG := IntermediateField.fg_top K K
  have hfin := (OAI.NumberTheory.Vojta.strong_bombieri_lang hfgQ M.toBase hproj ∅ isClosed_empty
    (Set.empty_ne_univ) hP (K' := K) hfgK).1 rfl
  -- each rank-one place gives a section of the model through its closed point
  have hsec : ∀ v : {v : LeanEval.AlgebraicGeometry.Faltings.Place K F //
      Module.rank K (IsLocalRing.ResidueField v) = 1},
      ∃ pt : Spec (CommRingCat.of K) ⟶ M.C, pt ≫ M.toBase = 𝟙 _ ∧
        pt.base (IsLocalRing.closedPoint K) = (M.placeEquiv.symm (φ v)).1 := by
    intro v
    apply AlgebraicCurve.CurveModel.exists_comp_toBase_eq_id_and_base_closedPoint_eq_of_deg_eq_one
    rw [← AlgebraicCurve.CurveModel.placeEquiv_apply, Equiv.apply_symm_apply]
    exact hφdeg v
  choose s hs₁ hs₂ using hsec
  have hinj : Function.Injective s := by
    intro v w hvw
    apply hφinj
    have : M.placeEquiv.symm (φ v) = M.placeEquiv.symm (φ w) :=
      Subtype.ext (by rw [← hs₂ v, ← hs₂ w, hvw])
    exact M.placeEquiv.symm.injective this
  have hmaps : ∀ v, s v ∈ {x : OAI.NumberTheory.Vojta.sp K ⟶ M.C |
      x ≫ M.toBase = OAI.NumberTheory.Vojta.spMap (algebraMap K K) ∧
        Set.range x ⊆ (OAI.NumberTheory.Vojta.E M.toBase ∅)ᶜ} := by
    intro v
    refine ⟨?_, ?_⟩
    · rw [hs₁ v]
      simp [OAI.NumberTheory.Vojta.spMap, Algebra.algebraMap_self]
    · rw [hEmp, Set.compl_empty]
      exact Set.subset_univ _
  have : Finite {v : LeanEval.AlgebraicGeometry.Faltings.Place K F //
      Module.rank K (IsLocalRing.ResidueField v) = 1} :=
    @Finite.of_injective _ (↥{x : OAI.NumberTheory.Vojta.sp K ⟶ M.C |
        x ≫ M.toBase = OAI.NumberTheory.Vojta.spMap (algebraMap K K) ∧
          Set.range x ⊆ (OAI.NumberTheory.Vojta.E M.toBase ∅)ᶜ}) hfin.to_subtype
      (fun v => ⟨s v, hmaps v⟩) (fun v w h => hinj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp this

theorem faltings_dev (K F : Type*) [Field K] [Field F] [Algebra K F] [NumberField K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F]
    (h : 2 ≤ LeanEval.AlgebraicGeometry.Faltings.genus K F) :
    {v : LeanEval.AlgebraicGeometry.Faltings.Place K F |
      Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite :=
  faltings_of_type0 (fun K F _ _ _ _ _ h => faltings_type0 K F h) K F h

end FaltingsBridge
end

section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FaltingsBridge
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
theorem solution (K F : Type*) [Field K] [Field F] [Algebra K F] [NumberField K]
    [LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField K F]
    (h : 2 ≤ LeanEval.AlgebraicGeometry.Faltings.genus K F) :
    {v : LeanEval.AlgebraicGeometry.Faltings.Place K F |
      Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite := by
  exact FaltingsBridge.faltings_dev K F h
end
