-- Prove2me | solution 1 for GlobalTheory.IntegralTorsionImage.exists_unit_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:37:30.812166+00:00
-- url     : https://prove2.me/submissions/e1f836a4-86d5-4e38-bcc5-51b294a729e5

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_0c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIndepCoords
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_e4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsionStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.IntegralTorsionImage
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding pw pw_trans
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.BoxExpansion
variable {X X₁ X₂ Y Y' : Scheme.{0}} {K K' K₃ : Type} [Fintype K] [Fintype K'] [Fintype K₃]
namespace GlobalTheory.IntegralTorsionImage
theorem _root_.solution {L₁ : LB X₁} {L₂ : LB X₂} (hL₁ : L₁.IsLB) (hL₂ : L₂.IsLB) {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)} (hw : w.IsGen) (ψ : K → (Y' ⟶ Y)) {ε : K → ℤ}
    {φ₁ : K → (Y' ⟶ X₁)} {φ₂ : K → (Y' ⟶ X₂)} (h₁ : ∀ k, φ₁ k = ψ k ≫ f₁) (h₂ : ∀ k, φ₂ k = ψ k ≫ f₂)
    {t₁ : LB.Gen (LB.LinComb L₁ φ₁ ε)} {t₂ : LB.Gen (LB.LinComb L₂ φ₂ ε)} (ht₁ : t₁.IsGen) (ht₂ : t₂.IsGen) :
    ∃ u : Γ(Y', ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (J₁ J₂), Good L₁ z J₁ → Good L₂ z J₂ →
      (∏ k, pw w (r ≫ ψ k) z (J₁ ((r ≫ ψ k) ≫ f₁)) (J₂ ((r ≫ ψ k) ≫ f₂)) ^ ε k) * val t₁ r z J₁ =
        gm r z ⊤ u * val t₂ r z J₂ := by
  obtain rfl : φ₁ = fun k => ψ k ≫ f₁ := funext h₁
  obtain rfl : φ₂ = fun k => ψ k ≫ f₂ := funext h₂
  let W : (K → L₁.ι) × (K → L₂.ι) → Y'.Opens := fun p =>
    LB.wchart L₁ (fun k => ψ k ≫ f₁) p.1 ⊓ LB.wchart L₂ (fun k => ψ k ≫ f₂) p.2
  have l : ∀ p k, W p ≤ ψ k ⁻¹ᵁ ((L₂.pull f₂).U (fun _ => p.2 k) ⊓ (L₁.pull f₁).U (fun _ => p.1 k)) :=
    fun p k y hy => ⟨mem_pull.2 (Set.mem_iInter.1 hy.2 k), mem_pull.2 (Set.mem_iInter.1 hy.1 k)⟩
  let θ : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y') (z : Z), (K → L₁.ι) × (K → L₂.ι) → (Z.presheaf.stalk z)ˣ := fun Z r z p =>
    (∏ k, pw w (r ≫ ψ k) z (p.1 k) (p.2 k) ^ ε k) * gm r z (LB.wchart L₁ (fun k => ψ k ≫ f₁) p.1) (t₁.s p.1) *
      (gm r z (LB.wchart L₂ (fun k => ψ k ≫ f₂) p.2) (t₂.s p.2))⁻¹
  obtain ⟨u, hu⟩ : ∃ u : ∀ p, Γ(Y', W p)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) p, r z ∈ W p →
      gm r z (W p) (u p) = θ Z r z p := by
    refine ⟨fun p => (∏ k, res (l p k) (pullU (ψ k) _ (w.s (fun _ => p.2 k, fun _ => p.1 k))) ^ ε k) *
      res inf_le_left (t₁.s p.1) * (res inf_le_right (t₂.s p.2))⁻¹, fun Z r z p hz => ?_⟩
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_prod _ _ _).trans
      (Finset.prod_congr rfl fun k _ => (map_zpow _ _ _).trans
      (congrArg (· ^ ε k) ((gm_res r z _ hz _).trans (gm_pull r (ψ k) z _ (l p k hz) _))))) (gm_res r z _ hz _)))
      ((map_inv _ _).trans (congrArg (·⁻¹) (gm_res r z _ hz _))))
  have hθ : ∀ (y : Y') p q, y ∈ W p → y ∈ W q → θ _ (𝟙 Y') y p = θ _ (𝟙 Y') y q := by
    intro y p q hp hq
    have a := fun k => pw_trans hw (𝟙 Y' ≫ ψ k) y (j₁ := p.1 k) (j₁' := q.1 k) (j₂ := p.2 k) (j₂' := q.2 k)
      (Set.mem_iInter.1 hp.1 k) (Set.mem_iInter.1 hq.1 k) (Set.mem_iInter.1 hp.2 k) (Set.mem_iInter.1 hq.2 k)
    simp only [θ]
    rw [gen_trans ht₁ (𝟙 Y') y hp.1 hq.1, gen_trans ht₂ (𝟙 Y') y hp.2 hq.2,
      Finset.prod_congr rfl fun k _ => congrArg (· ^ ε k) (a k)]
    simp only [Geo.Tor.trF, Category.assoc, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  obtain ⟨s, hs⟩ := glue_unit ⊤ W (fun _ => le_top) (fun y _ => by
      choose a ha using fun k => exists_chart hL₁ ((ψ k ≫ f₁) y)
      choose b hb using fun k => exists_chart hL₂ ((ψ k ≫ f₂) y)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨(a, b), Set.mem_iInter.2 ha, Set.mem_iInter.2 hb⟩) u
    (fun p q y hy => (hu _ _ y p hy.1).trans ((hθ y p q hy.1 hy.2).trans (hu _ _ y q hy.2).symm))
  refine ⟨s, fun Z r z J₁ J₂ hJ₁ hJ₂ => ?_⟩
  have hz : r z ∈ W (fun k => J₁ (r ≫ ψ k ≫ f₁), fun k => J₂ (r ≫ ψ k ≫ f₂)) := ⟨hJ₁.mem _ r, hJ₂.mem _ r⟩
  have := (gm_res r z le_top hz s).symm.trans ((congrArg (gm r z _) (hs _)).trans (hu Z r z _ hz))
  rw [this]
  simp only [Category.assoc]
  exact (inv_mul_cancel_right _ _).symm
end GlobalTheory.IntegralTorsionImage
