-- Prove2me | solution 1 for GlobalTheory.DetEqv.Transl.map_eq_zero_of_fiber_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:46.54317+00:00
-- url     : https://prove2.me/submissions/a6971605-1a8a-4370-aa5f-b86bca41bf10

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Theorems.hex_c2.hex_a6.Thm_P2M_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber__4365e03fa7db
import Theorems.hex_dd.hex_da.Thm_GlobalTheory_SplitWeil_FourierPi_exists_box_subset
import Theorems.hex_31.hex_a0.Thm_GlobalTheory_SplitWeil_FourierPi_isCompact_box
import Theorems.hex_11.hex_a8.Thm_GlobalTheory_SplitWeil_FourierPi_isOpen_box
import Theorems.hex_4a.hex_87.Thm_GlobalTheory_SplitWeil_HaarFactor_coe_boxSub
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
namespace GlobalTheory.DetEqv.Transl
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : MeasureTheory.Measure k) [ν.IsAddHaarMeasure]
    (Z : Type) [TopologicalSpace Z] (p : ℕ) (L : GlobalTheory.SplitWeil.SB ((Fin p → k) × Z) →ₗ[ℂ] ℂ),
      (∀ (c : Fin p → k) (Φ Φ' : GlobalTheory.SplitWeil.SB ((Fin p → k) × Z)),
        (∀ (u : Fin p → k) (z : Z), (Φ' : (Fin p → k) × Z → ℂ) (u, z) = (Φ : (Fin p → k) × Z → ℂ) (u + c, z)) → L Φ' = L Φ) →
      ∀ Φ : GlobalTheory.SplitWeil.SB ((Fin p → k) × Z),
        (∀ z : Z, ∫ u, (Φ : (Fin p → k) × Z → ℂ) (u, z) ∂(MeasureTheory.Measure.pi fun _ : Fin p => ν) = 0) → L Φ = 0 := by
  intro k _ _ _ _ _ _ ν _ Z _ p L hL Φ hΦ
  haveI := secondCountable k
  haveI := t2Space k
  haveI : LocallyCompactSpace k := inferInstance
  haveI : SigmaFinite ν := inferInstance
  haveI : (Measure.pi fun _ : Fin p => ν).IsAddHaarMeasure := inferInstance
  refine map_eq_zero_of_fiber' (Measure.pi fun _ : Fin p => ν) (fun V hV => ?_) L hL Φ hΦ
  obtain ⟨s, hs⟩ := FourierPi.exists_box_subset hV
  refine ⟨boxSub (Fin p) s, ?_, ?_, ?_⟩ <;> rw [coe_boxSub]
  · exact FourierPi.isOpen_box s
  · exact FourierPi.isCompact_box s
  · exact hs
end GlobalTheory.DetEqv.Transl
