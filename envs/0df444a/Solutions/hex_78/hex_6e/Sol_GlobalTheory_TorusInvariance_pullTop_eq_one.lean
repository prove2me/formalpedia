-- Prove2me | solution 1 for GlobalTheory.TorusInvariance.pullTop_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:59:45.084565+00:00
-- url     : https://prove2.me/submissions/d0294d6d-464a-46ff-a79c-f0d7255aa857

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_TorusInvariance_pullTop_comp
import Theorems.hex_10.hex_b5.Thm_GlobalTheory_TorusInvariance_exists_char
import Theorems.hex_de.hex_01.Thm_GlobalTheory_SplitTorusHom_appTop_id
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_SplitTorusHom_charUnit_add
import Theorems.hex_6f.hex_c4.Thm_GlobalTheory_SplitTorusHom_charUnit_injective
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {H : Over S}
namespace GlobalTheory.TorusInvariance
theorem _root_.solution [ConnectedSpace S] [ConnectedSpace H.left] [Module.Free ℤ X] [GrpObj H]
    (i : splitTorus S X ⟶ H) (ρ : Γ((splitTorus S X ⊗ H).left, ⊤)ˣ)
    (h₁ : ∀ (Z : Over S) (t t' : Z ⟶ splitTorus S X), pullTop (lift (t * t') 1) ρ =
      pullTop (lift t (t' ≫ i)) ρ * pullTop (lift t' 1) ρ)
    (h₂ : ∀ (Z : Over S) (t t' : Z ⟶ splitTorus S X) (y : Z ⟶ H),
      pullTop (lift (t * t') y) ρ * pullTop (lift t 1) ρ * pullTop (lift t' 1) ρ =
        pullTop (lift t y) ρ * pullTop (lift t' y) ρ * pullTop (lift (t * t') 1) ρ)
    (h₃ : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X), pullTop (lift t⁻¹ 1) ρ = pullTop (lift t 1) ρ)
    (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ H) : pullTop (lift t y) ρ = 1 := by
  have hb : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ H),
      pullTop (lift t y) (ρ * (pullTop (lift (fst (splitTorus S X) H) (1 : _ ⟶ H)) ρ)⁻¹) =
        pullTop (lift t y) ρ * (pullTop (lift t 1) ρ)⁻¹ := fun Z t y => by
    rw [map_mul, map_inv, pullTop_comp, comp_lift, lift_fst, MonObj.comp_one]
  obtain ⟨χ, hχ⟩ := exists_char (ρ * (pullTop (lift (fst (splitTorus S X) H) (1 : _ ⟶ H)) ρ)⁻¹)
    (fun Z t t' y => by
      rw [hb, hb, hb]
      have := congrArg Additive.ofMul (h₂ Z t t' y)
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv] at this ⊢
      linear_combination (norm := abel) this)
  have ind : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ H),
      pullTop (lift t y) ρ = pullTop (lift t 1) ρ := fun Z t y => by
    have := (hχ Z t y).trans (hχ Z t 1).symm
    rw [hb, hb] at this
    exact mul_right_cancel this
  have mul : ∀ (Z : Over S) (t t' : Z ⟶ splitTorus S X) (y : Z ⟶ H),
      pullTop (lift (t * t') y) ρ = pullTop (lift t y) ρ * pullTop (lift t' y) ρ := fun Z t t' y => by
    rw [ind Z _ y, ind Z t y, ind Z t' y, h₁, ind Z t (t' ≫ i)]
  obtain ⟨ψ, hψ⟩ := exists_char ρ mul
  have zero : charUnit S X 0 = 1 := by
    have : charUnit S X (0 + 0) = charUnit S X 0 * charUnit S X 0 :=
      Units.ext (SplitTorusHom.charUnit_add 0 0)
    rw [add_zero] at this
    exact left_eq_mul.1 this
  have one : pullTop (lift (1 : splitTorus S X ⟶ splitTorus S X) 1) ρ = 1 := by
    have := mul _ (1 : splitTorus S X ⟶ splitTorus S X) 1 1
    rw [_root_.mul_one] at this
    exact left_eq_mul.1 this
  have sq := mul _ (𝟙 (splitTorus S X)) (𝟙 (splitTorus S X))⁻¹ 1
  rw [mul_inv_cancel, one, h₃, hψ] at sq
  have e : pullTop (𝟙 (splitTorus S X)) (charUnit S X ψ) = charUnit S X ψ :=
    Units.ext (SplitTorusHom.appTop_id _)
  rw [e] at sq
  have two : ψ + ψ = 0 := SplitTorusHom.charUnit_injective (S := S) (by
    rw [SplitTorusHom.charUnit_add, zero]
    exact (congrArg Units.val sq).symm)
  have hψ0 : ψ = 0 := by
    rw [← two_smul ℤ] at two
    exact (smul_eq_zero.1 two).resolve_left two_ne_zero
  rw [hψ, hψ0, zero, map_one]
end GlobalTheory.TorusInvariance
