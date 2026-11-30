-- Prove2me | solution 1 for GlobalTheory.ProductChart.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:28:35.663448+00:00
-- url     : https://prove2.me/submissions/bf13327a-24ed-46be-8e24-20d464255f60

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open Filter Topology
namespace GlobalTheory.ProductChart
theorem _root_.solution {N : ℕ} {δ a K : ℝ} (ha : a < 1) (hK : 1 ≤ K * (1 - δ) ^ N) (hδ : δ < 1) :
    ∃ lam, 0 < lam ∧ lam < 1 - δ ∧ a < K * lam ^ N := by
  have h1 : Tendsto (fun l : ℝ => K * l ^ N) (𝓝[<] (1 - δ)) (𝓝 (K * (1 - δ) ^ N)) :=
    (by fun_prop : Continuous fun l : ℝ => K * l ^ N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := h1.eventually (lt_mem_nhds (ha.trans_le hK))
  have h3 : ∀ᶠ l in 𝓝[<] (1 - δ), 0 < l :=
    (lt_mem_nhds (sub_pos.2 hδ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨l, a1, a2, a3⟩ := (h3.and ((eventually_mem_nhdsWithin (a := 1 - δ) (s := Set.Iio (1 - δ))).and h2)).exists
  exact ⟨l, a1, a2, a3⟩
end GlobalTheory.ProductChart
