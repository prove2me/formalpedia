-- Prove2me | solution 1 for GlobalTheory.Dict.Lift.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:07.613718+00:00
-- url     : https://prove2.me/submissions/6ff89514-248c-4968-98ba-29f252936a4b

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Theorems.hex_f8.hex_77.Thm_GlobalTheory_Dict_Lift_mem_wchart
import Theorems.hex_bd.hex_ff.Thm_GlobalTheory_Dict_Lift_exists_chart
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_Dict_Lift_val_g_self
import Theorems.hex_f2.hex_7e.Thm_GlobalTheory_Dict_Lift_mem_both
import Theorems.hex_1c.hex_a0.Thm_GlobalTheory_Dict_Lift_wv_ne
import Theorems.hex_15.hex_ab.Thm_GlobalTheory_Dict_Lift_wv_change
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_02.hex_71.Thm_P2M_GlobalTheory_valAt__unit_ne_zero_54a31b83d959
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift
variable {X Y : Scheme.{0}}
namespace GlobalTheory.Dict.Lift
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : LB X} {L' : LB Y} (hL : L.IsLB)
    (hL' : L'.IsLB) {φ : Y ⟶ X} {w : LB.Iso L' (L.pull φ)} (hw : w.IsGen) (e : V → (Sp ℂ ⟶ Y))
    (hol : IsHolTo Set.univ e) (fr : L.ι → V → ℂ)
    (fr_hol : ∀ j, DifferentiableOn ℂ (fr j) {z | ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U j})
    (fr_ne : ∀ j z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U j → fr j z ≠ 0)
    (fr_g : ∀ j j' z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ (L.U j ⊓ L.U j') →
      fr j z = valAt' (e z ≫ φ) (L.U j ⊓ L.U j') (L.g j j').val * fr j' z) :
    ∃ fr' : L'.ι → V → ℂ, (∀ j, DifferentiableOn ℂ (fr' j) {z | ⊤ ≤ e z ⁻¹ᵁ L'.U j}) ∧
      (∀ j z, ⊤ ≤ e z ⁻¹ᵁ L'.U j → fr' j z ≠ 0) ∧
      (∀ j j' z, ⊤ ≤ e z ⁻¹ᵁ (L'.U j ⊓ L'.U j') →
        fr' j z = valAt' (e z) (L'.U j ⊓ L'.U j') (L'.g j j').val * fr' j' z) ∧
      ∀ a j z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U a → ⊤ ≤ e z ⁻¹ᵁ L'.U j → fr a z = wv w (e z) a j * fr' j z := by
  choose ch hch using fun z => exists_chart (e z ≫ φ) L hL
  have key : ∀ a j z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U a → ⊤ ≤ e z ⁻¹ᵁ L'.U j →
      fr a z = wv w (e z) a j * (fr (ch z) z / wv w (e z) (ch z) j) := by
    intro a j z ha hj
    have h1 := wv_ne w (hch z) hj
    rw [wv_change hw ha (hch z) hj hj, val_g_self _ L' hL' j hj,
      fr_g a (ch z) z ((top_le_preimage_inf _ _ _).2 ⟨ha, hch z⟩)]
    field_simp
  refine ⟨fun j z => fr (ch z) z / wv w (e z) (ch z) j, fun j z₀ hz₀ => ?_, fun j z hj => ?_,
    fun j j' z h => ?_, key⟩
  · have hN := (hol ((L.pull φ).U (fun _ => ch z₀) ⊓ L'.U j) (w.s (fun _ => ch z₀, j)).val)
    have hm := hN.1.mem_nhds (x := z₀) ⟨trivial, mem_both (hch z₀) hz₀⟩
    have hsub : ∀ z, ⊤ ≤ e z ⁻¹ᵁ ((L.pull φ).U (fun _ => ch z₀) ⊓ L'.U j) →
        ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U (ch z₀) ∧ ⊤ ≤ e z ⁻¹ᵁ L'.U j := fun z hz =>
      ⟨(mem_wchart (e z) L _ _).1 ((top_le_preimage_inf _ _ _).1 hz).1 ⟨⟩, ((top_le_preimage_inf _ _ _).1 hz).2⟩
    have d1 : DifferentiableAt ℂ (fr (ch z₀)) z₀ :=
      (fr_hol (ch z₀)).differentiableAt (Filter.mem_of_superset hm fun z hz => (hsub z hz.2).1)
    have d2 : DifferentiableAt ℂ (fun z => wv w (e z) (ch z₀) j) z₀ := hN.2.differentiableAt hm
    refine ((d1.mul (d2.inv (wv_ne w (hch z₀) hz₀))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hm] with z hz
    have h1 := wv_ne w (hsub z hz.2).1 (hsub z hz.2).2
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [key (ch z₀) j z (hsub z hz.2).1 (hsub z hz.2).2, mul_comm (wv w (e z) (ch z₀) j), mul_inv_cancel_right₀ h1]
  · exact div_ne_zero (fr_ne _ z (hch z)) (wv_ne w (hch z) hj)
  · obtain ⟨hj, hj'⟩ := (top_le_preimage_inf _ _ _).1 h
    have h1 := wv_ne w (hch z) hj'
    have h2 := valAt'_unit_ne_zero (e z) h (L'.g j j')
    simp only []
    rw [wv_change hw (hch z) (hch z) hj hj', val_g_self _ L hL _ (hch z)]
    field_simp
end GlobalTheory.Dict.Lift
