-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.av_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:41.29215+00:00
-- url     : https://prove2.me/submissions/80d3a9ae-c84f-4687-842b-27a81e10cdd1

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Theorems.hex_ba.hex_8f.Thm_PositivityTheory_KB_CentralizerFixed_continuous_pullback_centralScaling_line_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
section One
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}
private theorem pb_pb_apply_eq_pb_mul {q : ℕ} (g k : Gp L N) (ω : Form (HS L N) q) (h : HS L N) :
    pb g (pb k ω) h = pb (k * g) ω h := by
  unfold pb
  ext u
  simp [actL_mul, Function.comp_def]
end One
end PositivityTheory.KB.CentralizerFixed
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    (g : Gp L N) (hg : ∀ t, sc t * g = g * sc t) (h : HS L N) (hh : h ∈ Pos L N) :
    pb g (av v ω) h = av v (pb g ω) h := by
  have hgh : actL g h ∈ Pos L N := (g • (⟨h, hh⟩ : Pos L N)).2
  have hint : IntervalIntegrable (fun τ : ℝ => pb (sc (τ • v)) ω (actL g h)) volume 0 1 :=
    (continuous_pullback_centralScaling_line_apply F1 hgh).intervalIntegrable 0 1
  have e1 : pb g (av v ω) h =
      ContinuousAlternatingMap.compContinuousLinearMapCLM (actL g) (av v ω (actL g h)) := rfl
  have e2 : av v ω (actL g h) = ∫ τ in (0:ℝ)..1, pb (sc (τ • v)) ω (actL g h) := rfl
  have e3 : av v (pb g ω) h = ∫ τ in (0:ℝ)..1, pb (sc (τ • v)) (pb g ω) h := rfl
  rw [e1, e2, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint, e3]
  congr 1
  funext τ
  show pb g (pb (sc (τ • v)) ω) h = pb (sc (τ • v)) (pb g ω) h
  rw [pb_pb_apply_eq_pb_mul, pb_pb_apply_eq_pb_mul, hg]
end PositivityTheory.KB.CentralizerFixed
