-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.av_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:03:11.167134+00:00
-- url     : https://prove2.me/submissions/bce502f9-8383-495e-bba7-ff01a9a1d408

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Theorems.hex_23.hex_ff.Thm_PositivityTheory_KB_CentralizerFixed_smp_closed
import Theorems.hex_ba.hex_e3.Thm_PositivityTheory_KB_CentralizerFixed_fubini_smp
import Theorems.hex_ba.hex_8f.Thm_PositivityTheory_KB_CentralizerFixed_continuous_pullback_centralScaling_line_apply
import Theorems.hex_2b.hex_84.Thm_PositivityTheory_KB_CentralizerFixed_simplexIntegral_centralScaling_smul_eq_param
import Theorems.hex_26.hex_ae.Thm_PositivityTheory_KB_CentralizerFixed_continuousOn_pullback_centralScaling_simplexParam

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
theorem _root_.solution (hmem : ∀ (y : Fin (q + 1) → Pos L N) (t : Fin q → ℝ), (∀ j, 0 ≤ t j) → ∑ j, t j ≤ 1 →
      (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1) ∈ Pos L N)
    (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    (y : Fin (q + 1) → Pos L N) :
    intP (av v ω) y = ∫ τ in (0 : ℝ)..1, intP ω fun j => (sc (τ • v) : Gp L N) • y j := by
  show ∫ t in Smp q, av v ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1)) (fun j => (y j.succ).1 - (y 0).1) = _
  have e : ∀ t ∈ Smp q, av v ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1)) (fun j => (y j.succ).1 - (y 0).1)
      = ∫ τ in (0:ℝ)..1, pb (sc (τ • v)) ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1))
          (fun j => (y j.succ).1 - (y 0).1) := by
    intro t ht
    have hint := (continuous_pullback_centralScaling_line_apply F1 (hmem y t ht.1 ht.2)).intervalIntegrable (μ := volume) 0 1
    exact (ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousAlternatingMap.apply ℝ (HS L N) ℝ (fun j => (y j.succ).1 - (y 0).1)) hint).symm
  rw [setIntegral_congr_fun (smp_closed q).measurableSet e, fubini_smp (continuousOn_pullback_centralScaling_simplexParam hmem F1 y)]
  congr 1
  funext τ
  rw [simplexIntegral_centralScaling_smul_eq_param]
end PositivityTheory.KB.CentralizerFixed
