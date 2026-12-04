-- Prove2me | solution 1 for GlobalTheory.TwistSplit.exists_weight_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:14.497762+00:00
-- url     : https://prove2.me/submissions/0802c304-566f-438d-add8-2ec2420e5adb

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_72.hex_f1.Thm_GlobalTheory_TwistSplit_pull_ext
import Theorems.hex_00.hex_30.Thm_GlobalTheory_TwistSplit_pv_tr
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_TwistSplit_gs_smul
import Theorems.hex_03.hex_2e.Thm_GlobalTheory_TwistSplit_pv_smul
import Theorems.hex_5c.hex_f8.Thm_GlobalTheory_TwistSplit_pv_add
import Theorems.hex_dd.hex_b2.Thm_GlobalTheory_TwistSplit_exists_mul
import Theorems.hex_58.hex_df.Thm_GlobalTheory_TwistSplit_ext_pull
import Theorems.hex_79.hex_2b.Thm_GlobalTheory_TwistSplit_exists_div
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d2.hex_8c.Thm_GlobalTheory_lbSec_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f4.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
variable {K : Type} [Field K] {Y : Scheme.{0}} {M N : LB Y} {q : Y ⟶ Y} {G : Type} {τ : G → (Y ⟶ Y)}
namespace GlobalTheory.TwistSplit
theorem _root_.solution (hM : M.IsLB) (hN : N.IsLB) (H : Descends q τ) (hτq : ∀ g, τ g ≫ q = q)
    (p : Y ⟶ Sp K) (hq : q ≫ p = p) (u : ∀ l, Γ(Y, q ⁻¹ᵁ N.U l)ˣ)
    (hu : ∀ (y : Y) l l', q y ∈ N.U l → q y ∈ N.U l' → gm (𝟙 Y) y (q ⁻¹ᵁ N.U l) (u l) =
      gm (𝟙 Y ≫ q) y (N.U l ⊓ N.U l') (N.g l l') * gm (𝟙 Y) y (q ⁻¹ᵁ N.U l') (u l')) (χ : G → K)
    (hχ : ∀ g (y : Y) l, q y ∈ N.U l → (gm (𝟙 Y ≫ τ g) y (q ⁻¹ᵁ N.U l) (u l)).val =
      cst (𝟙 Y ≫ p) y (χ g) * (gm (𝟙 Y) y (q ⁻¹ᵁ N.U l) (u l)).val) :
    ∃ F : (LB.div M N).Sec → (M.pull q).Sec, (∀ s t, F (s + t) = F s + F t) ∧
      (∀ a s, F (constHom p a • s) = constHom p a • F s) ∧ Function.Injective F ∧
      ∀ v, (∃ s, F s = v) ↔ ∀ g, tr (hτq g) v = constHom p (χ g) • v := by
  choose F hF using exists_mul hM hN u hu
  refine ⟨F, fun s t => pull_ext fun y i hi => ?_, fun a s => pull_ext fun y i hi => ?_, fun s t h => ?_,
    fun v => ⟨?_, fun hv => ?_⟩⟩
  · obtain ⟨l, hl⟩ := exists_chart hN (q y)
    rw [pv_add _ _ (𝟙 Y) y hi, hF _ (𝟙 Y) y i l hi hl, hF _ (𝟙 Y) y i l hi hl, hF _ (𝟙 Y) y i l hi hl, ← add_mul]
    exact congrArg (· * _) (gs_add (𝟙 Y ≫ q) y (M.U i ⊓ N.U l) ⟨hi, hl⟩ _ _)
  · obtain ⟨l, hl⟩ := exists_chart hN (q y)
    have e : qv (constHom p a • s) (𝟙 Y ≫ q) y i l = cst ((𝟙 Y ≫ q) ≫ p) y a * qv s (𝟙 Y ≫ q) y i l :=
      gs_smul p a s (𝟙 Y ≫ q) y (i, l) ⟨hi, hl⟩
    rw [pv_smul p a _ (𝟙 Y) y hi, hF _ (𝟙 Y) y i l hi hl, hF _ (𝟙 Y) y i l hi hl, e, Category.assoc, hq,
      _root_.mul_assoc]
  · refine lbSec_ext fun a => ext_pull H.1 fun y hy => ?_
    have e := (hF s (𝟙 Y) y a.1 a.2 hy.1 hy.2).symm.trans ((congrArg (fun w => pv w (𝟙 Y) y a.1) h).trans
      (hF t (𝟙 Y) y a.1 a.2 hy.1 hy.2))
    exact (Units.mul_left_inj _).1 e
  · rintro ⟨s, rfl⟩ g
    refine pull_ext fun y i hi => ?_
    obtain ⟨l, hl⟩ := exists_chart hN (q y)
    have hi' : q ((𝟙 Y ≫ τ g) y) ∈ M.U i := (congrArg (fun t => t y ∈ M.U i) (hτq g)).mpr hi
    have hl' : q ((𝟙 Y ≫ τ g) y) ∈ N.U l := (congrArg (fun t => t y ∈ N.U l) (hτq g)).mpr hl
    rw [pv_tr _ _ (𝟙 Y) y hi, pv_smul p _ _ (𝟙 Y) y hi, hF _ (𝟙 Y) y i l hi hl, hF _ (𝟙 Y ≫ τ g) y i l hi' hl',
      hχ g y l hl, Category.assoc, hτq, mul_left_comm]
  · obtain ⟨s, hs⟩ := exists_div H hτq p u hu χ hχ v hv
    refine ⟨s, pull_ext fun y i hi => ?_⟩
    obtain ⟨l, hl⟩ := exists_chart hN (q y)
    exact (hF s (𝟙 Y) y i l hi hl).trans (hs y i l hi hl).symm
end GlobalTheory.TwistSplit
