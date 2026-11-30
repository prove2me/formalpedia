-- Prove2me | solution 1 for GlobalTheory.BddAlg.bdd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:04:27.070357+00:00
-- url     : https://prove2.me/submissions/a3e4b82e-b5b4-4f69-9e5b-3e865cff4783

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_BddAlg_Le_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
theorem _root_.solution {S T : MvPowerSeries σ K} (h : Bdd S) (h' : Bdd T) : Bdd (S + T) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, h'⟩ := h'
  exact ⟨_, Le.add h h'⟩
end GlobalTheory.BddAlg
