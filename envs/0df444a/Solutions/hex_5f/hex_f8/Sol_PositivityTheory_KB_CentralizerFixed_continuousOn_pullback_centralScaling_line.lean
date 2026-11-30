-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.continuousOn_pullback_centralScaling_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:49:03.870083+00:00
-- url     : https://prove2.me/submissions/3d1f20df-3cec-4b90-a589-7b4fd130c175

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (hcont : Continuous fun t : InfinitePlace L → ℝ => actL (sc t : Gp L N))
    (hc : ContinuousOn ω (Pos L N)) :
    ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N) := by
  have hA : Continuous fun p : ℝ × HS L N => actL (sc (p.1 • v) : Gp L N) :=
    hcont.comp (by fun_prop : Continuous fun p : ℝ × HS L N => p.1 • v)
  have hpt : ContinuousOn (fun p : ℝ × HS L N => ω (actL (sc (p.1 • v) : Gp L N) p.2)) (Set.univ ×ˢ Pos L N) :=
    hc.comp (hA.clm_apply continuous_snd).continuousOn
      (fun p hp => ((sc (p.1 • v) : Gp L N) • (⟨p.2, hp.2⟩ : Pos L N)).2)
  have hB := ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)).comp hA).continuousOn.clm_apply hpt
  unfold pb
  exact hB
end PositivityTheory.KB.CentralizerFixed
