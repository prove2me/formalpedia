-- Prove2me | solution 1 for GlobalTheory.RestrictRatSec.exists_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:54:40.828074+00:00
-- url     : https://prove2.me/submissions/76b35d3f-0e1a-42a6-9cf4-b766ef95b0a5

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Theorems.hex_22.hex_92.Thm_GlobalTheory_RestrictRatSec_top_le_of_below
import Theorems.hex_12.hex_48.Thm_GlobalTheory_RestrictRatSec_valAt_appLE
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_RestrictRatSec_val_pull_g
import Theorems.hex_1a.hex_ca.Thm_GlobalTheory_RestrictRatSec_exists_lift
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option autoImplicit false
open GlobalTheory GlobalTheory.RestrictRatSec
namespace GlobalTheory.RestrictRatSec
theorem _root_.solution : ∀ (X Y Z : Scheme.{0}) [IsIntegral Y] [IsIntegral Z] (j : Y ⟶ X) [SurjectiveOnStalks j] (i : Z ⟶ X) (x : Y), i (genericPoint Z) = j x → ∀ (B : LB X), B.IsLB → ∀ (r : (B.pull j).ι → Y.functionFieldˣ), IsRatSec (B.pull j) r → ∀ (u : Y.functionFieldˣ), (∀ c, x ∈ (B.pull j).U c → UnitAt x ((u * r c : Y.functionFieldˣ) : Y.functionField)) → ∃ s : (B.pull i).ι → Z.functionFieldˣ, IsRatSec (B.pull i) s ∧ ∀ (K : Type) [Field K] (y : Sp K ⟶ Y) (y' : Sp K ⟶ Z) (c : B.ι), y ≫ j = y' ≫ i → below y = x → below y' = genericPoint Z → j x ∈ B.U c → valAt y' (s (fun _ => c) : Z.functionField) = valAt y ((u * r (fun _ => c) : Y.functionFieldˣ) : Y.functionField) := by
  intro X Y Z _ _ j _ i x hi B hB r hr u hu
  obtain ⟨c₀, hc₀⟩ := exists_chart hB (j x)
  have hx₀ : x ∈ (B.pull j).U (fun _ => c₀) := (mem_pullU B j _ x).2 hc₀
  obtain ⟨W, hW, a, ha, e⟩ := exists_lift j x (hu _ hx₀)
  have hgW : genericPoint Z ∈ i ⁻¹ᵁ W := show i _ ∈ W from hi ▸ hW
  have hg₀ : genericPoint Z ∈ (B.pull i).U (fun _ => c₀) := (mem_pullU B i _ _).2 (hi ▸ hc₀)
  have hne : fnOf (i ⁻¹ᵁ W) hgW ((i.appLE W _ le_rfl).hom a) ≠ 0 := by
    refine UnitAt.ne_zero (x := genericPoint Z) ((unitAt_fnOf_iff hgW _ _).2 ?_)
    rw [← Scheme.Hom.app_eq_appLE, ← Scheme.preimage_basicOpen]
    exact show i _ ∈ X.basicOpen a from hi ▸ ha
  refine ⟨fun c => frameRat (B.pull i) _ hg₀ c * Units.mk0 _ hne, fun c c' h => ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, isRatSec_frameRat (LB.isLB_pull hB i) _ hg₀ c c' h, mul_assoc]
  intro K _ y y' c hy hyx hy' hc
  have hxc : x ∈ (B.pull j).U (fun _ => c) := (mem_pullU B j _ x).2 hc
  have hgc : genericPoint Z ∈ (B.pull i).U (fun _ => c) := (mem_pullU B i _ _).2 (hi ▸ hc)
  have hb : below (y ≫ j) = j x := hyx ▸ rfl
  have h₁ : ⊤ ≤ (y ≫ j) ⁻¹ᵁ (B.U c ⊓ B.U c₀) := top_le_of_below _ (hb ▸ memInf hc hc₀)
  have h₂ : ⊤ ≤ (y ≫ j) ⁻¹ᵁ W := top_le_of_below _ (hb ▸ hW)
  have hxx := memInf hxc hx₀
  have hgg := memInf hgc hg₀
  have e₁ : ((u * r (fun _ => c) : Y.functionFieldˣ) : Y.functionField) =
      fnOf _ (gen_mem hxx) ((B.pull j).g (fun _ => c) (fun _ => c₀)).val *
        ((u * r (fun _ => c₀) : Y.functionFieldˣ) : Y.functionField) := by
    rw [Units.val_mul, Units.val_mul, hr _ _ (gen_mem hxx), mul_left_comm]
  have hxW : x ∈ j ⁻¹ᵁ W := hW
  rw [← hyx] at hxx hxW
  rw [← hy'] at hgg hgW
  have v₁ := valAt_appLE j y _ rfl (inf_le_pull B j (fun _ => c) (fun _ => c₀)) hxx (gen_mem hxx) h₁
    (B.g c c₀).val
  have v₂ := valAt_appLE i y' _ hy (inf_le_pull B i (fun _ => c) (fun _ => c₀)) hgg (gen_mem hgg) h₁
    (B.g c c₀).val
  have w₁ := congrArg (fun t => valAt y (fnOf _ (gen_mem hxx) t)) (val_pull_g B j (fun _ => c) (fun _ => c₀))
  have w₂ := congrArg (fun t => valAt y' (fnOf _ (gen_mem hgg) t)) (val_pull_g B i (fun _ => c) (fun _ => c₀))
  have t₁ := valAt_appLE j y _ rfl le_rfl hxW (gen_mem hxW) h₂ a
  have t₂ := valAt_appLE i y' _ hy le_rfl hgW (gen_mem hgW) h₂ a
  rw [e₁, ← e, OfModel.valAt_mul y (regAt_fnOf hxx _ _) (regAt_fnOf hxW _ _), Units.val_mul, Units.val_mk0]
  refine (congrArg (fun t => valAt y' (t * _)) (val_frameRat _ hg₀ _ hgc)).trans ?_
  refine (OfModel.valAt_mul y' (regAt_fnOf hgg _ _) (regAt_fnOf hgW _ _)).trans ?_
  exact congrArg₂ (· * ·) ((w₂.trans v₂).trans (w₁.trans v₁).symm) (t₂.trans t₁.symm)
end GlobalTheory.RestrictRatSec
