-- Prove2me | solution 1 for GlobalTheory.Reg.NormalCharts.family_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:55:46.006798+00:00
-- url     : https://prove2.me/submissions/54de3138-f63e-4fcd-b388-a57c3c65b739

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_58.hex_c7.Thm_GlobalTheory_Reg_NormalCharts_mem_range_of_mem_B
import Theorems.hex_ec.hex_7f.Thm_GlobalTheory_Reg_NormalCharts_regular_bdry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.NormalCharts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} (P : PChart Xo c β)
  {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [IsDomain A]
  [Algebra O A] (io : c.F →+* FractionRing O) (α : P.Ω →+* FractionRing A)
variable (hβ : ∀ a, io (β a) ∈ Set.range (algebraMap O (FractionRing O)))
  (hK : ∀ (k : c.F) (a b : O), io k * algebraMap O _ b = algebraMap O _ a →
    α (algebraMap c.F P.Ω k) * algebraMap A _ (algebraMap O A b) = algebraMap A _ (algebraMap O A a))
  (hg : ∀ g ∈ P.gens, α g ∈ Set.range (algebraMap A (FractionRing A)))
include hK hg
namespace GlobalTheory.Reg.NormalCharts
theorem _root_.solution {m : ℕ} {ws : Fin m → Rul Xo c}
    (hβ : ∀ a, io (β a) ∈ Set.range (algebraMap O (FractionRing O))) (h : P.Fam ws) :
    ∃ k, α (evR Xo c (ws k) P.yg) ≠ 0 ∧
      (∀ i, ∃ x : A, α (evR Xo c (ws i) P.yg) = algebraMap A _ x * α (evR Xo c (ws k) P.yg)) ∧
      ∀ e ∈ bdry P α, ∀ ϖ : O, Irreducible ϖ → ∃ (x : A) (t : ℕ),
        (α (evR Xo c (ws k) P.yg))⁻¹ * algebraMap A _ ((algebraMap O A ϖ * e) ^ t) =
          algebraMap A _ x := by
  obtain ⟨k, h0, h1, h2⟩ := h
  refine ⟨k, (map_ne_zero α).2 h0, fun i => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := mem_range_of_mem_B P io α hβ hK hg (h1 i)
    exact ⟨x, by rw [hx, ← map_mul, div_mul_cancel₀ _ h0]⟩
  · rw [← map_inv₀]
    exact regular_bdry P io α hK hg h2
end GlobalTheory.Reg.NormalCharts
