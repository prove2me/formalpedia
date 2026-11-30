-- Prove2me | solution 1 for GlobalTheory.ThetaMetSmooth.analyticOnNhd_of_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:52.796127+00:00
-- url     : https://prove2.me/submissions/e02485ec-ee02-4aa5-85c9-bde32ab50468

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth
namespace GlobalTheory.ThetaMetSmooth
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hd : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' U) :=
    hf.comp e.symm.differentiableOn (fun _ h => h)
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e z) :=
    ReciprocityTheory.AnForm.Osgood.osgood _ _ _ hU' hd (e z) (by simpa using hz)
  have : f = (f ∘ e.symm) ∘ e := by ext y; simp
  rw [this]
  exact ha.comp ((e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).analyticAt z)
end GlobalTheory.ThetaMetSmooth
