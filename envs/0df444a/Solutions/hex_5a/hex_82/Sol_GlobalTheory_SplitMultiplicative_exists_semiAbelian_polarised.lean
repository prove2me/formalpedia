-- Prove2me | solution 1 for GlobalTheory.SplitMultiplicative.exists_semiAbelian_polarised
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:49:53.138243+00:00
-- url     : https://prove2.me/submissions/7fa3f660-1b23-466f-9baf-c0deacdabf7c

import Mathlib
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataUniformisationUnconditiona
import Definitions.hex_1f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianAndSpecialFibre
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Theorems.hex_01.hex_bf.Thm_GlobalTheory_MultiplicativeReduction_add_twoPt
import Theorems.hex_65.hex_fd.Thm_GlobalTheory_MultiplicativeReduction_exists_iso_schemeOver
import Theorems.hex_69.hex_74.Thm_GlobalTheory_MultiplicativeReduction_exists_pol_twoTorsion
import Theorems.hex_86.hex_3c.Thm_GlobalTheory_MultiplicativeReduction_exists_sec_of_iso
import Theorems.hex_d7.hex_f7.Thm_GlobalTheory_MultiplicativeReduction_isClosed_twoPt
import Theorems.hex_73.hex_f1.Thm_GlobalTheory_MultiplicativeReduction_isUnimodularSol_twoPt
import Theorems.hex_4d.hex_03.Thm_GlobalTheory_MultiplicativeReduction_nonsingular_twoPt
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_MultiplicativeReduction_one_pullback_fst
import Theorems.hex_d4.hex_63.Thm_GlobalTheory_PolExtension_exists_cubical_symmetric_extension
import Theorems.hex_48.hex_ed.Thm_GlobalTheory_ProjPoint_ofHom_toSpecZero
import Theorems.hex_0e.hex_e8.Thm_GlobalTheory_SmoothLocusBaseChange_lift_mul_pullback_fst
import Theorems.hex_1c.hex_de.Thm_GlobalTheory_SplitMultiplicative_isElliptic_generic
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_SplitMultiplicative_isSemiAbelian_and_specialFibre
import Theorems.hex_f1.hex_a2.Thm_GlobalTheory_WeierstrassCurve_exists_smoothLocus
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_0a.hex_55.Thm_GlobalTheory_exists_grpObj_smoothLocus
import Theorems.hex_74.hex_e8.Thm_GlobalTheory_exists_sec_generates_specialFibre
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
namespace GlobalTheory
namespace WeierstrassCurve
section Algebra
variable {A : Type*} [CommRing A]
end Algebra
end WeierstrassCurve
end GlobalTheory
end
end
section
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
namespace GlobalTheory
namespace WeierstrassCurve
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
section Injective
variable {A : Type u} [CommRing A]
end Injective
end WeierstrassCurve
end GlobalTheory
end
end
section
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
namespace GlobalTheory
namespace WeierstrassCurve
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
section Injective
variable {A : Type u} [CommRing A]
end Injective
end WeierstrassCurve
end GlobalTheory
end
end
section
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
namespace GlobalTheory
namespace WeierstrassCurve
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
section Injective
variable {A : Type u} [CommRing A]
end Injective
end WeierstrassCurve
end GlobalTheory
end
end
attribute [reassoc] _root_.GlobalTheory.ProjPoint.ofHom_toSpecZero
section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal Limits
universe u
noncomputable section
namespace GlobalTheory
namespace WeierstrassCurve
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
section Points
variable {A B : Type u} [CommRing A] [CommRing B]
section
variable (ρ : R →+* A) (P : Fin 3 → A) (h : IsUnimodularSol (W.map ρ) P)
end
end Points
end WeierstrassCurve
end GlobalTheory
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SplitMultiplicative
open IsLocalRing
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.WeierstrassCurve GlobalTheory.MultiplicativeReduction
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
theorem solution {a : V} (ha : a ∈ maximalIdeal V) (ha0 : a ≠ 0) : ∃ (G : Over (Spec (CommRingCat.of V))) (_ : GrpObj G) (_ : IsCommMonObj G) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (eA : (Over.pullback (jK V)).obj G ≅ A.A) (i : splitTorus (Spec (CommRingCat.of (IsLocalRing.ResidueField V))) ℤ ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)))).obj G), IsSemiAbelian G ∧ IsMonHom eA.hom ∧ IsMonHom i.hom ∧ A.g = 1 ∧ ∃ (LG : RigLB G) (_c : CubicalStr G LG) (s : LB.Gen (LB.LinComb LG.L (K := Fin 2) ![(ι[G]).left, 𝟙 G.left] ![1, -1])), s.IsGen ∧ LB.Gen.Corr LG.L _ _ _ _ (LB.pullGen LG.L _ _ s (eSec G)) (LB.oneGen LG.L) ∧ (∃ w : LB.Iso (A.L.pull eA.hom.left) (LG.L.pull (pullback.fst G.hom (jK V))), w.IsGen) ∧ ∃ θ : H0 LG.L 1, ∀ x : G.left, G.hom x = IsLocalRing.closedPoint V → x ∈ nonzeroLocus θ := by
  have hL := GlobalTheory.allSixLaws.1
  obtain ⟨W, hW⟩ : ∃ W : WeierstrassCurve V, W = ⟨1, 0, 0, a, 0⟩ := ⟨_, rfl⟩
  obtain ⟨U, hU, hsm, hqc, hgi⟩ := exists_smoothLocus _ W
  have hs : Smooth (U.ι ≫ toSpec W) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨_, _, hη, hmul⟩ := GlobalTheory.exists_grpObj_smoothLocus _ W U hU hs hgi
  obtain ⟨hG, i, hi⟩ := isSemiAbelian_and_specialFibre ha W hW U hU hs hgi hqc hmul
  let f := algebraMap V (FractionRing V)
  have : (W.map f).IsElliptic := hW ▸ isElliptic_generic ha ha0
  obtain ⟨φ, hφ⟩ := exists_iso_schemeOver f W U hU
  let G := Over.mk (U.ι ≫ toSpec W)
  let j := pullback.fst G.hom (jK V)
  have hη' : (η[(Over.pullback (jK V)).obj G]).left ≫ j ≫ U.ι = jK _ ≫ zero W := by
    rw [← hη, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ U.ι) (one_pullback_fst _ G)
  have hP : IsUnimodularSol (W.map f) ![0, 0, 1] := hW ▸ isUnimodularSol_twoPt _ _
  have hX : f a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  have hPU := (hU _ f _ hP).2 (hW ▸ (nonsingular_twoPt _ f).2 hX)
  have hr : Set.range (ptHom W f _ hP) ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hPU (Set.mem_univ y)
  have hb := IsOpenImmersion.lift_fac U.ι (ptHom W f _ hP) hr
  have hb' : IsOpenImmersion.lift U.ι (ptHom W f _ hP) hr ≫ U.ι ≫ toSpec W = jK _ := by
    rw [← Category.assoc, hb, ptHom_toSpec]
  let b : Over.mk (jK V) ⟶ G := Over.homMk _ hb'
  let x : 𝟙_ _ ⟶ (Over.pullback (jK V)).obj G :=
    Over.homMk (pullback.lift b.left (𝟙 _) (hb'.trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
  have hxa : x.left ≫ j = b.left := pullback.lift_fst _ _ _
  have hx : x * x = 1 := by
    have h₁ : (1 : 𝟙_ _ ⟶ (Over.pullback (jK V)).obj G) = η[_] := by rw [Hom.one_def]; simp
    rw [h₁]
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    have h₂ := SmoothLocusBaseChange.lift_mul_pullback_fst (jK V) G x x (𝟙 _) b b
      (hxa.symm.trans (Category.id_comp _).symm) (hxa.symm.trans (Category.id_comp _).symm)
    obtain ⟨h, h₃⟩ := hmul _ f b b _ _ hP hP hb hb
    refine (cancel_mono U.ι).1 ?_
    refine Eq.trans ?_ (hη'.symm.trans (Category.assoc _ _ _).symm)
    refine (congrArg (· ≫ U.ι) (h₂.trans (Category.id_comp _))).symm.trans (h₃.trans ?_)
    rw [SpecMap_zero, ptHom_eq_ptHom_iff_minors]
    obtain ⟨h₄, h₅⟩ := add_twoPt a f
    rw [← hW] at h₄ h₅
    intro m l
    fin_cases m <;> fin_cases l <;> simp [h₄, h₅]
  have hz : (η[(Over.pullback (jK V)).obj G]).left ≫ φ.hom.left = zero (W.map f) := by
    apply (isPullback_mapHom W f rfl).hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ).trans (hη'.trans (zero_mapHom W f rfl).symm))
    · exact (Over.w (η[(Over.pullback (jK V)).obj G] ≫ φ.hom)).trans (zero_toSpec _).symm
  obtain ⟨A, eA, θ, heA, hg, hθ⟩ := exists_pol_twoTorsion hL (W.map f) _ φ hz x hx
  obtain ⟨LG, c, s, hs₁, hs₂, w, hw⟩ := PolExtension.exists_cubical_symmetric_extension hL _ G hG A eA heA
  refine ⟨G, inferInstance, inferInstance, A, eA, i, hG, heA, hi, hg, LG, c, s, hs₁, hs₂, ⟨w, hw⟩, ?_⟩
  obtain ⟨t, ht⟩ := exists_sec_of_iso A.isLB (pull_isLB LG.isLB j) eA.hom.left ⟨w, hw⟩ θ
  have ht' : ∀ z, z ∈ nonzeroLocus t ↔ z ∉ Set.range x.left := fun z => (ht z).trans (hθ z)
  refine exists_sec_generates_specialFibre _ G hG LG.L LG.isLB t
    ⟨(η[(Over.pullback (jK V)).obj G]).left (IsLocalRing.closedPoint _), (ht' _).2 ?_⟩ ?_
  · rintro ⟨p, hp⟩
    have h₁ : ptHom W f _ hP p ∈ coordOpen W 2 := (ptHom_preimage_coordOpen W f _ hP 2).ge
      (PrimeSpectrum.basicOpen_one.ge (Set.mem_univ p))
    have h₂ : ptHom W f _ hP p = zero W (jK _ (IsLocalRing.closedPoint _)) :=
      (congrArg (fun q => q p) ((congrArg (· ≫ U.ι) hxa).trans hb)).symm.trans
        ((congrArg (j ≫ U.ι) hp).trans (congrArg (fun q => q (IsLocalRing.closedPoint _)) hη'))
    rw [h₂] at h₁
    exact (zero_preimage_coordOpen_two W).le h₁
  · have e : j '' {z | z ∉ nonzeroLocus t} = Set.range b.left := by
      rw [← hxa]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨p, rfl⟩ := not_not.1 (mt (ht' z).2 hz)
        exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨x.left p, fun h => (ht' _).1 h ⟨p, rfl⟩, rfl⟩
    exact e ▸ isClosed_twoPt ha W hW U hU b.left hP hb
