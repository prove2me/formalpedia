-- Prove2me | solution 1 for MetricConjugation.GlobalTheory.CompanionTheory.MetConj.metWeight_isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:21.565477+00:00
-- url     : https://prove2.me/submissions/d27a1636-c50f-4328-8374-6f15eba5afa6

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsConjOfConjNorms
import Theorems.hex_a0.hex_f8.Thm_MetricConjugation_GlobalTheory_CompanionTheory_MetConj_pn_eq_of_generatesAt
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_97.hex_3f.Thm_GlobalTheory_Mean4O_norm_ratVal_of_conj
import Theorems.hex_02.hex_08.Thm_GlobalTheory_TrueGeo_HtIndep_below_spMap_comp
import Theorems.hex_c4.hex_22.Thm_P2M_GlobalTheory_Mean4O_CombForm_metWeight___9a67babae3ab
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MetricConjugation
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open MetricConjugation.GlobalTheory MetricConjugation.GlobalTheory.CompanionTheory MetricConjugation.GlobalTheory.CompanionTheory.MetConj
namespace MetricConjugation.GlobalTheory.CompanionTheory.MetConj
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (Δ : Y.Dv) (m : ∀ σ, C.Met Y σ Δ) (hm : ∀ σ y, PosAt (m σ) y), (∀ (σ σ' : F →+* ℂ) (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → C.pn Y σ' Δ (m σ') (C.cx Y σ' (genAt Δ (under y'))) y' = C.pn Y σ Δ (m σ) (C.cx Y σ (genAt Δ (under y))) y) → ∀ σ σ', (metWeight Δ (m σ) (hm σ)).IsConj (metWeight Δ (m σ') (hm σ')) := by
  intro F _ _ C Y Δ m hm hc σ σ' i y y' hy hi
  have hu : under y' = under y := by
    show below y'.1 = below y.1
    rw [hy]
    exact HtIndep.below_spMap_comp _ _
  have hi' : under y ∈ i.1.1 := mem_ptsIn.1 hi
  have hg : Δ.GeneratesAt (under y) ((i.1.2 : Y.Fn))⁻¹ := CartierDiv.isEqn_iff_generatesAt_inv.1 (i.2.2 _ hi')
  have hg' : Δ.GeneratesAt (under y') ((i.1.2 : Y.Fn))⁻¹ := hu ▸ hg
  rw [metWeight_φ, metWeight_φ, pn_eq_of_generatesAt hg (m σ), pn_eq_of_generatesAt hg' (m σ'), hc σ σ' y y' hy, hu,
    norm_ratVal_of_conj hy]
end MetricConjugation.GlobalTheory.CompanionTheory.MetConj
