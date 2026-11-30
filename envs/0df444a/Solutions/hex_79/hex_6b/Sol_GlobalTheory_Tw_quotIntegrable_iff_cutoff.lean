-- Prove2me | solution 1 for GlobalTheory.Tw.quotIntegrable_iff_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T22:54:10.475794+00:00
-- url     : https://prove2.me/submissions/3c49640f-c514-46a9-a295-2df5516c1010

import Mathlib
import Definitions.hex_50.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BruhatFunctionExistsClosedSubgroup
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Theorems.hex_9c.hex_53.Thm_GlobalTheory_Tw_apply_out_mk
import Theorems.hex_bf.hex_cd.Thm_GlobalTheory_Tw_measurable_comp_out
import Theorems.hex_2c.hex_02.Thm_GlobalTheory_Tw_IsQuotMeasure_eq_map
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_Tw_isQuotMeasure_quotMeas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Tw
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {T : Subgroup G} {μ : Measure G} {μT : Measure T}
variable [LocallyCompactSpace G] [T2Space G] [SFinite μ] [μ.IsMulLeftInvariant] [μT.IsHaarMeasure] [μT.IsInvInvariant]
namespace GlobalTheory.Tw
theorem _root_.solution (hT : IsClosed (T : Set G)) {β : G → NNReal} (hβ : IsCosetCutoff T μT β) {F : G → ℂ}
    (hm : Measurable F) (hF : ∀ t ∈ T, ∀ x, F (t * x) = F x) :
    QuotIntegrable T μ μT F ↔ Integrable (fun x => (β x : ℝ) • F x) μ := by
  rw [QuotIntegrable, (isQuotMeasure_quotMeas hT).eq_map hβ,
    integrable_map_measure (measurable_comp_out hm hF).aestronglyMeasurable measurable_quotient_mk''.aemeasurable,
    integrable_withDensity_iff_integrable_smul hβ.1]
  exact integrable_congr (Filter.Eventually.of_forall fun x => by simp only [Function.comp, apply_out_mk hF]; rfl)
end GlobalTheory.Tw
