-- Prove2me | solution 1 for GlobalTheory.torsion_points_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:27.631384+00:00
-- url     : https://prove2.me/submissions/c27ecdcb-57fd-4e83-a819-c3e191b7902b

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Theorems.hex_87.hex_04.Thm_GlobalTheory_TorsionIntegral_exists_finset_extend
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_TorsionIntegral_exists_unit_of_pow
import Theorems.hex_51.hex_da.Thm_GlobalTheory_TorsionIntegral_exists_good_global
import Theorems.hex_8e.hex_e8.Thm_GlobalTheory_TorsionIntegral_val_mem_fracUnits
import Theorems.hex_14.hex_25.Thm_P2M_GlobalTheory_TorsionIntegral_gt__comp_44a8eff960f5
import Theorems.hex_56.hex_d7.Thm_GlobalTheory_TorsionIntegral_exists_torsion_extend
import Theorems.hex_94.hex_64.Thm_GlobalTheory_TorsionIntegral_gm_injective
import Theorems.hex_df.hex_45.Thm_GlobalTheory_TorsionIntegral_toStalkField_surjective
import Theorems.hex_d8.hex_2a.Thm_GlobalTheory_TorsionIntegral_germTop_specMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val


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
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open TorsionIntegral
namespace GlobalTheory
theorem _root_.solution :
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (D : DegPre V) (N : ℕ), 1 ≤ N →
      ∀ s : Finset (GtPtF D (Kbar V)), (∀ g ∈ s, GtTors D N g) →
      ∃ (W : Type) (_ : CommRing W) (_ : IsLocalRing W) (_ : Algebra V W) (φ : TF (R := V) (Kbar V) ⟶ TA V W),
        FinExt V W ∧ ∀ g ∈ s, ∃ g' : GtPt D (TA V W), GtPt.IsPullF (Kbar V) φ.left g' g ∧
          ∃ h, GtPt.IsNsmul N g' h ∧ h.IsZero := by
  classical
  intro V _ _ _ ⟨hV₁, hV₂, hV₃⟩ D N hN s hs
  let F := Kbar V
  have : FaithfulSMul V F := (faithfulSMul_iff_algebraMap_injective V F).2 (by
    rw [IsScalarTower.algebraMap_eq V (FractionRing V) F]
    exact (algebraMap (FractionRing V) F).injective.comp (IsFractionRing.injective V (FractionRing V)))
  have : Algebra.IsAlgebraic V F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := V) (K := FractionRing V) (C := F)).mpr inferInstance
  have := D.P.isAb.proper
  have hT : (TF (R := V) F).hom = Spec.map (CommRingCat.ofHom (algebraMap V F)) := by
    refine (Spec.map_comp _ _).symm.trans (congrArg _ ?_)
    rw [IsScalarTower.algebraMap_eq V (FractionRing V) F]; rfl
  choose P hP using fun g : GtPtF D F => exists_finset_extend D.P.A g.b.left ((Over.w g.b).trans hT)
  let z : Spec (CommRingCat.of F) := IsLocalRing.closedPoint F
  choose J₁ hJ₁ using fun q : (TF (R := V) F).left ⟶ D.P.A.left => exists_chart D.P.isLB (q z)
  choose x hx using fun (g : GtPtF D F) χ => toStalkField_surjective F z (val (g.s χ) (𝟙 _) z J₁).val
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := ℤ) (M := D.X))
  obtain ⟨W, hW, -, hc, hfin, hfree, hloc, hfr, -⟩ :=
    exists_complete_dvr_finite_subalgebra V F (s.biUnion fun g => P g ∪ S.image (x g))
  have hinj : Function.Injective (algebraMap W F) := Subtype.val_injective
  have hfr' : ∀ g ∈ s, ∀ y ∈ P g ∪ S.image (x g), ∃ a b : W, b ≠ 0 ∧ y * algebraMap W F b = algebraMap W F a := by
    intro g hg y hy
    obtain ⟨a, ha, b, hb, h0, e⟩ := hfr y (Finset.mem_biUnion.2 ⟨g, hg, hy⟩)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => h0 (congrArg Subtype.val h), e⟩
  let φ₀ : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of W) := Spec.map (CommRingCat.ofHom (algebraMap W F))
  let φ : TF (R := V) F ⟶ TA V W := Over.homMk φ₀ (((Spec.map_comp _ _).symm.trans (congrArg _ (by
    rw [IsScalarTower.algebraMap_eq V W F]; rfl))).trans hT.symm)
  have hbij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of W)).inv
  have hρ : Function.Injective (germTop φ₀ z) := fun a b e => by
    obtain ⟨a, rfl⟩ := hbij.2 a
    obtain ⟨b, rfl⟩ := hbij.2 b
    exact congrArg _ (hinj ((toStalkField F z).injective
      ((germTop_specMap _ z a).symm.trans (e.trans (germTop_specMap _ z b)))))
  have : PreValuationRing Γ(Spec (CommRingCat.of W), ⊤) :=
    Function.Surjective.preValuationRing (R := W) (Scheme.ΓSpecIso (CommRingCat.of W)).inv.hom hbij.2
  have hd : ∀ (U : (Spec (CommRingCat.of W)).Opens) (y : Spec (CommRingCat.of W)), y ∈ U → φ₀ z ∈ U := fun U y hy => by
    refine Specializes.mem_open ((PrimeSpectrum.le_iff_specializes _ _).1 fun a ha => ?_) U.isOpen hy
    have ha' : algebraMap W F a ∈ IsLocalRing.maximalIdeal F := ha
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, map_eq_zero_iff _ hinj] at ha'
    exact ha' ▸ zero_mem _
  have he : ∀ ψ ψ' : Spec (CommRingCat.of W) ⟶ D.P.A.left, φ₀ ≫ ψ = φ₀ ≫ ψ' → ψ = ψ' := fun ψ ψ' h => by
    have : IsDominant φ₀ := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap W F)).2
      (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)⟩
    have : D.P.A.left.IsSeparated := ⟨by rw [← terminal.comp_from D.P.A.hom]; infer_instance⟩
    exact ext_of_isDominant φ₀ h
  obtain ⟨J₀, hJ₀, h₀⟩ := exists_good_global D.P.isLB φ₀ z (IsLocalRing.closedPoint W)
    (fun U y hy => (IsLocalRing.specializes_closedPoint y).mem_open U.isOpen hy) he
  refine ⟨W, inferInstance, inferInstance, inferInstance, φ, ⟨hfin, hfree, inferInstance, hloc, hc⟩, fun g hg => ?_⟩
  obtain ⟨l, hl₁, hl₂⟩ := hP g W hinj fun y hy => hfr' g hg y (Finset.mem_union_left _ hy)
  let b' : TA V W ⟶ D.P.A := Over.homMk l hl₂
  have hb : φ ≫ b' = g.b := Over.OverMorphism.ext hl₁
  refine exists_torsion_extend φ z hd (gm_injective φ₀ z hρ) he hJ₀ h₀ g (hs g hg) b' hb S hS ?_
  rintro χ hχ ⟨u, hu⟩
  have hfrac : val (g.s χ) (𝟙 _) z J₀ ∈ fracUnits (germTop φ₀ z) := by
    refine val_mem_fracUnits φ₀ z (DegPre.gtφT D (TA V W) b' χ) _ (gtφ_comp φ hb χ) hJ₀ hJ₁ _ (g.isGen χ) ?_
    obtain ⟨a, b, hb0, e⟩ := hfr' g hg (x g χ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hχ))
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of W)).inv.hom a, (Scheme.ΓSpecIso (CommRingCat.of W)).inv.hom b, ?_, ?_⟩
    · rw [germTop_specMap]
      exact (Ne.isUnit ((map_ne_zero_iff _ hinj).2 hb0)).map _
    · rw [germTop_specMap, germTop_specMap, ← e, map_mul, hx]
      rfl
  obtain ⟨u', hu'⟩ := exists_unit_of_pow hρ hfrac hN (u := u)
    ((gm_val φ₀ z ⊤ trivial u).symm.trans (congrArg Units.val hu))
  exact ⟨u', Units.ext ((gm_val φ₀ z ⊤ trivial u').trans hu')⟩
end GlobalTheory
