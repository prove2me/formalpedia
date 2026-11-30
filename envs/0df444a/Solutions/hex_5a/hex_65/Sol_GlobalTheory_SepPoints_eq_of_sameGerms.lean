-- Prove2me | solution 1 for GlobalTheory.SepPoints.eq_of_sameGerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:11:58.336882+00:00
-- url     : https://prove2.me/submissions/02508377-b2af-41c6-9e41-0ecab179601d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_4e.hex_27.Thm_GlobalTheory_SepPoints_isLeftRegular_germ
import Theorems.hex_cf.hex_ff.Thm_GlobalTheory_SepPoints_exists_gen_of_associated
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_SepPoints_exists_sec_at
import Theorems.hex_7f.hex_16.Thm_GlobalTheory_SepPoints_meetsFibres_transl
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_26.Thm_GlobalTheory_SepPoints_dvd_of_sameGerms
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_31.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_germ_eq_sval
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
variable {B : Over S} (θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd B G).left) (fun _ => 1)))
namespace GlobalTheory.SepPoints
theorem _root_.solution [Smooth G.hom] [GeometricallyIntegral G.hom] (hL : L.IsLB) (hK : KTriv G L)
    (t : LB.Gen (Theta G L)) (ht : t.IsGen) (hD : MeetsFibres (fst B G).left (nonzeroLocus θ))
    (m : ℕ) [Surjective (mulA G m).left] (R : Type) [CommRing R] [IsNoetherianRing R]
    (b : Spec (CommRingCat.of R) ⟶ S) (v : Over.mk b ⟶ B) (x y : Over.mk b ⟶ G)
    (H : SameGerms L (m + 2) x y) : x = y := by
  let T : Over S := Over.mk b
  let φ : Fin 2 → ((T ⊗ G).left ⟶ G.left) :=
    ![(lift (fst T G ≫ (x * y⁻¹)) (snd T G) ≫ μ[G]).left, (snd T G).left]
  let a : T ⊗ G ⟶ G := (fst T G ≫ y)⁻¹ * snd T G
  have e₀ : a * (fst T G ≫ x) = (fst T G ≫ (x * y⁻¹)) * snd T G := by
    rw [MonObj.comp_mul, GrpObj.comp_inv]; simp only [a]; ac_rfl
  have e₁ : a * (fst T G ≫ y) = snd T G := by
    rw [mul_comm, ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
  obtain ⟨s, hs⟩ := exists_sec_at θ hL (fst T G ≫ v) ((fst T G ≫ (x * y⁻¹)) * snd T G)
  obtain ⟨s', hs'⟩ := exists_sec_at θ hL (fst T G ≫ v) (snd T G)
  have : Flat (fst T G).left := inferInstanceAs (Flat (pullback.fst T.hom G.hom))
  have : GeometricallyIntegral (fst T G).left :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst T.hom G.hom))
  have : IsLocallyNoetherian T.left := inferInstanceAs (IsLocallyNoetherian (Spec (.of R)))
  have : IsLocallyNoetherian (T ⊗ G).left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst T.hom G.hom)
  have : Surjective (𝟙 G : G ⟶ G).left := inferInstanceAs (Surjective (𝟙 G.left))
  have hm := meetsFibres_transl hD v 1 (𝟙 G)
  rw [MonObj.comp_one, _root_.one_mul, Category.comp_id] at hm
  obtain ⟨c, hc⟩ := exists_gen_of_associated hL φ s s' (fun z J hJ => by
      refine isLeftRegular_germ (fst T G).left hm _ _ (fun w hw => ?_) z (hJ.mem _ (𝟙 _))
      obtain ⟨k, hk⟩ := Opens.mem_iSup.1 hw.1
      choose I hI using fun ψ : (T ⊗ G).left ⟶ G.left => exists_chart hL (ψ w)
      have u := isUnit_sval θ _ w hI k hk
      have e := hs' _ (𝟙 _) w I hI
      rw [Category.id_comp, Category.id_comp] at e
      have e' := (germ_eq_sval s' w hI _ hw.2).trans (congrArg _ e)
      exact ((T ⊗ G).left.mem_basicOpen _ w hw.2).2
        ((congrArg IsUnit e').mpr ((Units.isUnit _).mul u)))
    (fun z J hJ => by
      have e := hs _ (𝟙 _) z J hJ
      have e' := hs' _ (𝟙 _) z J hJ
      rw [Category.id_comp, Category.id_comp] at e e'
      have d := dvd_of_sameGerms θ hL t ht hD m (fst T G ≫ v) _ _ a (H.comp (fst T G)) z J hJ
      have d' := dvd_of_sameGerms θ hL t ht hD m (fst T G ≫ v) _ _ a (H.comp (fst T G)).symm z J hJ
      rw [e₀, e₁, ← e, ← e'] at d d'
      exact ⟨d', d⟩)
  refine mul_inv_eq_one.1 (hK R b (x * y⁻¹) fun p => ⟨⊤, trivial, ?_⟩)
  exact gen_chartPull (chartPullOut L φ _ _ _ fun k => rfl) _ (DVR.pullGen_isGen _ _ _ _ hc _)
end GlobalTheory.SepPoints
