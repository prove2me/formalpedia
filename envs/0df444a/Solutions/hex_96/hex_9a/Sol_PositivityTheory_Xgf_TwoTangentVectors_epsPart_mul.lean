-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.epsPart_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:23:23.696177+00:00
-- url     : https://prove2.me/submissions/eedcbb92-06f7-4df7-98b1-e2c5432c7f5c

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
import Theorems.hex_a0.hex_95.Thm_PositivityTheory_Xgf_TwoTangentVectors_preimage_open_eq_top_of_closed_point
import Theorems.hex_3b.hex_62.Thm_PositivityTheory_Xgf_TwoTangentVectors_epsPart_comp
import Theorems.hex_63.hex_42.Thm_PositivityTheory_Xgf_TwoTangentVectors_q_snd
import Theorems.hex_0e.hex_39.Thm_PositivityTheory_Xgf_TwoTangentVectors_quotient_tangent_product
import Theorems.hex_e6.hex_93.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_one_tangent_sum
import Theorems.hex_14.hex_82.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_two_tangent_sum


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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
namespace PositivityTheory.Xgf.TwoTangentVectors
theorem _root_.solution {v v' : epsAt x ⟶ G} (hv : IsTanAt G x v) (hv' : IsTanAt G x v') (U : G.left.Opens)
    (h : ⊤ ≤ (v * v').left ⁻¹ᵁ U) (h1 : ⊤ ≤ v.left ⁻¹ᵁ U) (h2 : ⊤ ≤ v'.left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
    epsPart (v * v').left U h f = epsPart v.left U h1 f + epsPart v'.left U h2 f := by
  obtain ⟨F, hF0⟩ : ∃ F : Spec (CommRingCat.of D2) ⟶ G.left, F = (V2 x v v').left := ⟨_, rfl⟩
  have eQ : (v * v').left = spMap q ≫ F := by rw [hF0, ← quotient_tangent_product x v v']; rfl
  have e1 : v.left = spMap r1 ≫ F := by
    rw [hF0]
    conv_lhs => rw [← retraction_one_tangent_sum x (v := v) hv']
    rfl
  have e2 : v'.left = spMap r2 ≫ F := by
    rw [hF0]
    conv_lhs => rw [← retraction_two_tangent_sum x (v' := v') hv]
    rfl
  have hF : ⊤ ≤ F ⁻¹ᵁ U := by
    apply preimage_open_eq_top_of_closed_point
    have hm : IsLocalRing.closedPoint (DualNumber ℂ) ∈ (spMap q ≫ F) ⁻¹ᵁ U :=
      eQ ▸ h (show IsLocalRing.closedPoint (DualNumber ℂ) ∈ (⊤ : (Sp (DualNumber ℂ)).Opens) from trivial)
    have hm2 : (spMap q) (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ F ⁻¹ᵁ U := hm
    rw [spMap, Spec_closedPoint] at hm2
    exact hm2
  rw [epsPart_comp q F U hF f _ eQ h, epsPart_comp r1 F U hF f _ e1 h1, epsPart_comp r2 F U hF f _ e2 h2, q_snd]
end PositivityTheory.Xgf.TwoTangentVectors
