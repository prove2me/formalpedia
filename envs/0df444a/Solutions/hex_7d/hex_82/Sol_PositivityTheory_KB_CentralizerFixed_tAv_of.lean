-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.tAv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:10:46.340308+00:00
-- url     : https://prove2.me/submissions/5b17747a-2447-4629-afc8-b4827283d836

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
import Theorems.hex_23.hex_ff.Thm_PositivityTheory_KB_CentralizerFixed_smp_closed
import Theorems.hex_f4.hex_4a.Thm_PositivityTheory_KB_CentralizerFixed_smp_compact
import Theorems.hex_71.hex_87.Thm_PositivityTheory_KB_CentralizerFixed_cont_param
import Theorems.hex_5f.hex_f8.Thm_PositivityTheory_KB_CentralizerFixed_continuousOn_pullback_centralScaling_line
import Theorems.hex_67.hex_2e.Thm_PositivityTheory_KB_CentralizerFixed_av_cont
import Theorems.hex_61.hex_b8.Thm_PositivityTheory_KB_CentralizerFixed_av_comm
import Theorems.hex_3e.hex_47.Thm_PositivityTheory_KB_CentralizerFixed_av_per
import Theorems.hex_2b.hex_84.Thm_PositivityTheory_KB_CentralizerFixed_simplexIntegral_centralScaling_smul_eq_param
import Theorems.hex_26.hex_ae.Thm_PositivityTheory_KB_CentralizerFixed_continuousOn_pullback_centralScaling_simplexParam
import Theorems.hex_73.hex_95.Thm_PositivityTheory_KB_CentralizerFixed_av_int
import Theorems.hex_d4.hex_81.Thm_PositivityTheory_KB_CentralizerFixed_av_fr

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
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (hSc : TScal) (hSi : TSimp) : TAv := by
  unfold TScal at hSc
  unfold TSimp at hSi
  unfold TAv
  intro L _ _ N q v ω hc
  obtain ⟨hadd, hcomm, -, -, hcont⟩ := hSc L N
  obtain ⟨hmem, -⟩ := hSi L N q
  have F1 := continuousOn_pullback_centralScaling_line v ω hcont hc
  refine ⟨av_cont F1, fun g hg h hh => av_comm F1 g hg h hh, fun hv σ => av_per hadd hcomm F1 hv σ,
    fun y => ?_, fun y => av_int hmem F1 y, fun x => av_fr F1 x⟩
  have e : (fun τ : ℝ => intP ω fun j => (sc (τ • v) : Gp L N) • y j) = fun τ =>
      ∫ t in Smp q, pb (sc (τ • v)) ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1))
        (fun j => (y j.succ).1 - (y 0).1) := funext fun τ => simplexIntegral_centralScaling_smul_eq_param y τ
  rw [e]
  exact cont_param (smp_compact q) (smp_closed q).measurableSet (continuousOn_pullback_centralScaling_simplexParam hmem F1 y)
end PositivityTheory.KB.CentralizerFixed
