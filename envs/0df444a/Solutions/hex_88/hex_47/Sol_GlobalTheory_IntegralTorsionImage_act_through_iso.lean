-- Prove2me | solution 1 for GlobalTheory.IntegralTorsionImage.act_through_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:58.932678+00:00
-- url     : https://prove2.me/submissions/804ded8a-593d-40a2-8334-a70405c77c25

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
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_BoxExpansion_isoRel_val
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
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
variable {F : Type} [CommRing F] {X Y Y' : Scheme.{0}} {L : LB X} {K K₃ : Type} [Fintype K] [Fintype K₃]
variable {X₁ X₂ E T : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
namespace GlobalTheory.IntegralTorsionImage
theorem _root_.solution (hL₁ : L₁.IsLB) {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)} {k : ℕ} {g : E ⟶ X₁} {m : T ⟶ Y}
    {h : T ⟶ E} {τ : E ⟶ E} {τ' : T ⟶ T} (hτ : τ' ≫ h = h ≫ τ) {ψ : Fin 2 → (E ⟶ Y)} (e₀ : h ≫ ψ 0 = m)
    (e₁ : h ≫ ψ 1 = τ' ≫ m) {t t' : LB.Sec (LB.LinComb L₁ (K := Fin 1) (fun _ => g) (fun _ => (k : ℤ)))}
    {s s' : LB.Sec (LB.LinComb L₂ (K := Fin 1) (fun _ => m ≫ f₂) (fun _ => (k : ℤ)))}
    (H : GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g h t (m ≫ f₂) (𝟙 T) s)
    (H' : GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g h t' (m ≫ f₂) (𝟙 T) s') (y : T) {J₂} (hJ₂ : Good L₂ y J₂)
    (v : ((T ⟶ X₁) → L₁.ι) → (T.presheaf.stalk y)ˣ) (v₂ : (T.presheaf.stalk y)ˣ)
    (ha : ∀ J₁, Good L₁ y J₁ → sval t' h y J₁ = (v J₁).val * sval t (h ≫ τ) y J₁)
    (hv : ∀ J₁, Good L₁ y J₁ → (∏ i, pw w (h ≫ ψ i) y (J₁ ((h ≫ ψ i) ≫ f₁)) (J₂ ((h ≫ ψ i) ≫ f₂)) ^
      (![(k : ℤ), -(k : ℤ)] i)) * v J₁ = v₂) :
    sval s' (𝟙 T) y J₂ = sval s τ' y J₂ * v₂.val := by
  choose J hJ using fun χ : T ⟶ X₁ => exists_chart hL₁ (χ y)
  have hJ : Good L₁ y J := hJ
  have a₁ := isoRel_val H τ' y hJ hJ₂
  have a₂ := isoRel_val H' (𝟙 _) y hJ hJ₂
  have a₃ := hv J hJ
  rw [Fin.prod_univ_two, e₀, e₁] at a₃
  simp only [Category.id_comp, Category.comp_id] at a₁ a₂
  rw [a₁, a₂, ha J hJ, hτ, ← a₃]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_natCast]
  generalize pw w (τ' ≫ m) y _ _ ^ k = P
  simp only [Units.val_mul]
  linear_combination (-(pw w m y (J (m ≫ f₁)) (J₂ (m ≫ f₂)) ^ k).val * (v J).val * sval t (h ≫ τ) y J) * P.mul_inv
end GlobalTheory.IntegralTorsionImage
