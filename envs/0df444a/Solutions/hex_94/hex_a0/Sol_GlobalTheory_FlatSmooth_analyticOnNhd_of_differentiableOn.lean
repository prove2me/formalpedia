-- Prove2me | solution 1 for GlobalTheory.FlatSmooth.analyticOnNhd_of_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:34:35.923612+00:00
-- url     : https://prove2.me/submissions/9bf99cb2-4468-4c2b-8ab6-5301b975ce4f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.FlatSmooth
theorem _root_.solution {f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have h1 : AnalyticOnNhd ℂ (f ∘ e.symm) (e.symm ⁻¹' U) :=
    ReciprocityTheory.AnForm.Osgood.osgood _ _ _ (hU.preimage e.symm.continuous)
      (hf.comp e.symm.differentiable.differentiableOn (Set.mapsTo_preimage _ _))
  intro v hv
  have h3 : AnalyticAt ℂ e v := e.toContinuousLinearMap.analyticAt v
  have h2 := (h1 (e v) (by simpa using hv)).comp h3
  convert h2 using 1
  funext w
  simp
end GlobalTheory.FlatSmooth
