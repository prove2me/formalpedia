-- Prove2me | solution 1 for PositivityTheory.jumpWindows.unit_chart_operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:09.284207+00:00
-- url     : https://prove2.me/submissions/202b5ae7-5cd4-4f11-95b7-1237593504a5

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_75.hex_a9.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_zero
import Theorems.hex_06.hex_5d.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_add
import Theorems.hex_b6.hex_d7.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_smul
import Theorems.hex_bc.hex_6b.Thm_PositivityTheory_jumpWindows_UnitChartOperator_integrable_of_rap
import Theorems.hex_29.hex_29.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rap_rho
import Theorems.hex_bd.hex_51.Thm_PositivityTheory_jumpWindows_UnitChartOperator_mem_mult
import Theorems.hex_be.hex_fa.Thm_PositivityTheory_jumpWindows_UnitChartOperator_mult_mul
import Theorems.hex_71.hex_0e.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rapidFam_mult
import Theorems.hex_82.hex_de.Thm_PositivityTheory_jumpWindows_UnitChartOperator_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
namespace PositivityTheory.jumpWindows
theorem _root_.solution : S1 → S3 := by
  intro hS1 ι _ a X _ _ _ ρ hρ V _ _ _ _ _ μ _ u L hu hu' 𝒢 h𝒢 G hG
  have h1 : RapidFam ρ (UnitChartOperator.Mult 𝒢) := UnitChartOperator.rapidFam_mult h𝒢
  have hint : ∀ H ∈ UnitChartOperator.Mult 𝒢, Integrable (fun y => ρ (u y) (H y)) μ := by
    intro H hH
    obtain ⟨hc, hr, D, -, hD⟩ := h1 H hH
    refine UnitChartOperator.integrable_of_rap μ (UnitChartOperator.rap_rho hρ hu hu' ⟨hc, hr⟩ fun y => ?_)
    obtain ⟨D', -, h⟩ := hD y
    exact ⟨D', h⟩
  refine ⟨hint G (UnitChartOperator.mem_mult hG), ?_⟩
  let S0 : Set X := {x | ∃ H ∈ UnitChartOperator.Mult 𝒢, x = ∫ y, ρ (u y) (H y) ∂μ}
  refine hS1 ι a X ρ hρ (Submodule.span ℂ S0) ?_ _ (Submodule.subset_span ⟨G, UnitChartOperator.mem_mult hG, rfl⟩)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨Dv, hDv, hZ⟩ := UnitChartOperator.key μ hρ hu hu' h1 (fun H hH m hm => UnitChartOperator.mult_mul hH hm) hH
    refine ⟨Dv, hDv, fun Z => ?_⟩
    obtain ⟨H', hH', e⟩ := hZ Z
    exact Submodule.subset_span ⟨H', hH', e⟩
  | zero =>
    refine ⟨0, ?_, fun Z => Submodule.zero_mem _⟩
    rw [UnitChartOperator.orb_zero]
    exact hasFDerivAt_const _ _
  | add x y _ _ hx hy =>
    obtain ⟨Dx, hx1, hx2⟩ := hx
    obtain ⟨Dy, hy1, hy2⟩ := hy
    refine ⟨Dx + Dy, ?_, fun Z => Submodule.add_mem _ (hx2 Z) (hy2 Z)⟩
    rw [UnitChartOperator.orb_add]
    exact hx1.add hy1
  | smul c x _ hx =>
    obtain ⟨Dx, hx1, hx2⟩ := hx
    refine ⟨c • Dx, ?_, fun Z => Submodule.smul_mem _ c (hx2 Z)⟩
    rw [UnitChartOperator.orb_smul]
    exact hx1.const_smul c
end PositivityTheory.jumpWindows
