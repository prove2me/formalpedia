-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.continuous_pullback_centralScaling_line_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:40:49.103714+00:00
-- url     : https://prove2.me/submissions/3a270aae-ff74-4eeb-a21a-212448b85905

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
variable {v ω}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    {h : HS L N} (hh : h ∈ Pos L N) : Continuous fun τ : ℝ => pb (sc (τ • v)) ω h := by
  have hcomp := F1.comp (s := Set.univ) (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ => (τ, h)))
    (fun τ _ => ⟨trivial, hh⟩)
  exact continuousOn_univ.mp hcomp
end PositivityTheory.KB.CentralizerFixed
