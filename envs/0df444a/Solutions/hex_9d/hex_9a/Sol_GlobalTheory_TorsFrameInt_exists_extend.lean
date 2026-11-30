-- Prove2me | solution 1 for GlobalTheory.TorsFrameInt.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:47:15.037259+00:00
-- url     : https://prove2.me/submissions/3e015c88-e38d-4a54-ac5c-13db359618a4

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Theorems.hex_5f.hex_da.Thm_GlobalTheory_TorsFrameInt_corr_of_val_eq
import Theorems.hex_6f.hex_64.Thm_GlobalTheory_TorsFrameInt_toStk_surjective
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_TorsFrameInt_gm_scale
import Theorems.hex_a5.hex_e7.Thm_GlobalTheory_TorsFrameInt_scale_isGen
import Theorems.hex_0b.hex_ec.Thm_GlobalTheory_TorsFrameInt_gm_constU
import Theorems.hex_79.hex_87.Thm_GlobalTheory_GenExtend_existsUnique_gen_extend
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {X H : Scheme.{0}} {M : LB H}
  {K : Type} [Fintype K]
namespace GlobalTheory.TorsFrameInt
theorem _root_.solution (hM : M.IsLB) (p : H ⟶ Sp V) (e : Sp V ⟶ H) (hs : Smooth p) (hg : GeometricallyIntegral p)
    (he : e ≫ p = 𝟙 _) (eK : Sp (FractionRing V) ⟶ pullback p (jK V)) (h₁ : eK ≫ pullback.fst p (jK V) = jK V ≫ e)
    (h₂ : eK ≫ pullback.snd p (jK V) = 𝟙 _) (φ : K → (H ⟶ H)) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb M (fun k => pullback.fst p (jK V) ≫ φ k) ε)) (ha : a.IsGen)
    (ρ : LB.Gen (LB.LinComb M (fun k => e ≫ φ k) ε)) (hρ : ρ.IsGen) {J} (hJ : Good M (cpt (FractionRing V)) J) :
    ∃ c : LB.Gen (LB.LinComb M φ ε), ∀ x : Sp (FractionRing V) ⟶ pullback p (jK V),
      x ≫ pullback.snd p (jK V) = 𝟙 _ →
      val c (x ≫ pullback.fst p (jK V)) (cpt _) J * val a eK (cpt _) J = val a x (cpt _) J * val ρ (jK V) (cpt _) J := by
  obtain ⟨u, hu⟩ := toStk_surjective (cpt (FractionRing V)) (val ρ (jK V) (cpt _) J * (val a eK (cpt _) J)⁻¹).val
  have u0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact Units.ne_zero _ hu.symm
  have hs' : gm (𝟙 _) (cpt (FractionRing V)) ⊤ (constU u u0) = _ := Units.ext ((gm_constU u u0 _).trans hu)
  let t := scale a (pullU (pullback.snd p (jK V)) ⊤ (constU u u0))
  have ht : t.IsGen := scale_isGen a ha _
  have hv : ∀ x : Sp (FractionRing V) ⟶ pullback p (jK V), x ≫ pullback.snd p (jK V) = 𝟙 _ →
      val t x (cpt _) J = val ρ (jK V) (cpt _) J * (val a eK (cpt _) J)⁻¹ * val a x (cpt _) J := fun x hx => by
    refine (gm_scale a _ x _ _ (hJ.mem _ x)).trans (congrArg₂ (· * ·) ?_ rfl)
    refine (gm_pull x (pullback.snd p (jK V)) _ ⊤ trivial _).trans ?_
    rw [hx]; exact hs'
  obtain ⟨c, ⟨-, hc⟩, -⟩ := GlobalTheory.GenExtend.existsUnique_gen_extend V (FractionRing V) H H p e hs hg he eK h₁ M hM K φ ε
    t ρ ht hρ (corr_of_val_eq hM (fun U _ k => Finset.prod_congr rfl fun i _ => by
        show k (eK ≫ pullback.fst p (jK V) ≫ φ i) ^ _ = k (jK V ≫ e ≫ φ i) ^ _
        rw [← Category.assoc, h₁, Category.assoc])
      (DVR.pullGen_isGen _ _ _ _ ht _) (DVR.pullGen_isGen _ _ _ _ hρ _) hJ (by
        rw [val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp]
        exact (hv eK h₂).trans (inv_mul_cancel_right _ _)))
  refine ⟨c, fun x hx => ?_⟩
  have : val c (x ≫ pullback.fst p (jK V)) (cpt _) J = val t x (cpt _) J :=
    (val_pull hJ c _ x).symm.trans (congrArg (fun q => val q x (cpt _) J) hc)
  rw [this, hv x hx, mul_right_comm, inv_mul_cancel_right, mul_comm]
end GlobalTheory.TorsFrameInt
