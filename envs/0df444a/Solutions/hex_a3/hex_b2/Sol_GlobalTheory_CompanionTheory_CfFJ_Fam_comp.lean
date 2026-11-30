-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CfFJ.Fam.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:59.683961+00:00
-- url     : https://prove2.me/submissions/dbc8df3c-7a7f-4350-8b2d-1d34c8de4071

import Mathlib
import Definitions.hex_52.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CircleZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CfFJ
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {U : Set ℂ}
namespace GlobalTheory.CompanionTheory.CfFJ
namespace Fam
theorem _root_.solution {f : ℂ → X → ℂ} (h : Fam U f) {φ : Z → X} (hφ : Continuous φ) : Fam U (fun w z => f w (φ z)) where
  cont := h.cont.comp (continuous_fst.prodMk (hφ.comp continuous_snd)).continuousOn (fun q hq => ⟨hq.1, mem_univ _⟩)
  hol z := h.hol (φ z)
  bd K hK hc := by
    obtain ⟨B, hB⟩ := h.bd K hK hc
    exact ⟨B, fun w hw z => hB w hw _⟩
end Fam
end GlobalTheory.CompanionTheory.CfFJ
