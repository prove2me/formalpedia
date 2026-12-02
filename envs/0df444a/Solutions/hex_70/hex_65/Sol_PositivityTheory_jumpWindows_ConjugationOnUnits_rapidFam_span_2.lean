-- Prove2me | solution 2 for PositivityTheory.jumpWindows.ConjugationOnUnits.rapidFam_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:52.25004+00:00
-- url     : https://prove2.me/submissions/6a8a4491-3d1a-43c6-a69c-84ad0b2d29ef

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Theorems.hex_1b.hex_bf.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_zero
import Theorems.hex_f2.hex_72.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_add
import Theorems.hex_a9.hex_e1.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
variable {ρ} {𝒢 : Submodule ℂ (V → X)}
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
theorem _root_.solution {s : Set (V → X)} (h : ∀ G ∈ s, Good ρ (Submodule.span ℂ s) G) :
    RapidFam ρ (Submodule.span ℂ s) := by
  intro G hG
  induction hG using Submodule.span_induction with
  | mem G hG => exact h G hG
  | zero => exact good_zero
  | add G1 G2 _ _ h1 h2 => exact good_add h1 h2
  | smul c G _ h => exact good_smul c h
end PositivityTheory.jumpWindows.ConjugationOnUnits
