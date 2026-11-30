-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.av_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:36.388581+00:00
-- url     : https://prove2.me/submissions/f4343366-b530-48c2-96a2-97fed1783dd7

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
theorem _root_.solution (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N)) :
    ContinuousOn (av v ω) (Pos L N) := by
  rw [continuousOn_iff_continuous_restrict]
  have hg : Continuous fun p : Pos L N × ℝ => ((p.2, (p.1 : HS L N)) : ℝ × HS L N) := by fun_prop
  have hm : ∀ p : Pos L N × ℝ, ((p.2, (p.1 : HS L N)) : ℝ × HS L N) ∈ Set.univ ×ˢ Pos L N :=
    fun p => Set.mk_mem_prod trivial p.1.2
  have h0 := F1.comp_continuous hg hm
  rw [Function.comp_def] at h0
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : Pos L N) (τ : ℝ) => pb (sc (τ • v)) ω x.1) (μ := volume) h0 0 1
  exact h1
end PositivityTheory.KB.CentralizerFixed
