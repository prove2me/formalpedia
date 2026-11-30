-- Prove2me | solution 1 for GlobalTheory.ThetaValueCont.isHolTo_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:13.263129+00:00
-- url     : https://prove2.me/submissions/9e5543b1-042a-4f49-b445-d2e85258dcba

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LatContMapContinuous
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_HolLieFrame_exists_fraction
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.LocLift GlobalTheory.TangentOrigin
namespace GlobalTheory.ThetaValueCont
theorem _root_.solution {V A : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing A] {B : Set V} (hB : IsOpen B)
    (ev : V → (A →+* ℂ)) (h : ∀ a, DifferentiableOn ℂ (fun b => ev b a) B) : IsHolTo B fun b => spMap (ev b) := by
  intro U f
  have key : ∀ b₀ ∈ B, ⊤ ≤ spMap (ev b₀) ⁻¹ᵁ U → (∀ᶠ b in 𝓝 b₀, b ∈ B ∧ ⊤ ≤ spMap (ev b) ⁻¹ᵁ U) ∧
      DifferentiableAt ℂ (fun b => valAt' (spMap (ev b)) U f) b₀ := by
    intro b₀ hb₀ h₀
    obtain ⟨r, a, hr, H⟩ := HolLieFrame.exists_fraction (𝟙 (Sp A)) U f (ev b₀) (by rwa [Category.comp_id])
    have d := fun a => (h a).differentiableAt (hB.mem_nhds hb₀)
    have hev : ∀ᶠ b in 𝓝 b₀, ⊤ ≤ spMap (ev b) ⁻¹ᵁ U ∧ valAt' (spMap (ev b)) U f = ev b a * (ev b r)⁻¹ := by
      filter_upwards [(d r).continuousAt.eventually_ne hr] with b hb
      obtain ⟨h₁, h₂⟩ := H ℂ (ev b) hb.isUnit
      rw [← valAt'_eq_evalPt] at h₂
      rw [Category.comp_id] at h₁ h₂
      exact ⟨h₁, (eq_mul_inv_iff_mul_eq₀ hb).2 h₂⟩
    exact ⟨(hev.mono fun b hb => hb.1).and (hB.mem_nhds hb₀) |>.mono fun b hb => ⟨hb.2, hb.1⟩,
      ((d a).mul ((d r).inv hr)).congr_of_eventuallyEq (hev.mono fun b hb => hb.2)⟩
  exact ⟨isOpen_iff_mem_nhds.2 fun b hb => (key b hb.1 hb.2).1,
    fun b hb => (key b hb.1 hb.2).2.differentiableWithinAt⟩
end GlobalTheory.ThetaValueCont
