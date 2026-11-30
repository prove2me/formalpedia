-- Prove2me | solution 1 for AvramDividend.Classical.levy_isSemimartingale_rightCont_stochlean
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:05:10.433418+00:00
-- url     : https://prove2.me/submissions/2d28ed55-26e2-41e6-b29a-dc0acafdad49
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
import Theorems.hex_df.hex_55.Thm_AvramDividend_Classical_levy_compensated_exponential_martingale_rightCont
import Theorems.hex_48.hex_e7.Thm_AvramDividend_Classical_levy_isSemimartingale_of_compensated_exponential_stochlean
import Definitions.hex_ad.hex_4f.Def_SourceProof_5be316bda063706d2135fb14
import Theorems.hex_2d.hex_d3.Thm_AvramDividend_Classical_levy_bounded_stopping_increment_exp_memLp_two
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    [SigmaFiniteFiltration P F.rightCont]
    (X : SpectrallyNegativeLevy P F) (hF : F.rightCont.IsUsual P) :
    IsSemimartingale X.X F.rightCont P := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (X.X t ω - (t : ℝ) * X.ψ 1)
  have hm : Martingale M F.rightCont P := by
    simpa [M] using levy_compensated_exponential_martingale_rightCont X 1 zero_le_one
  have htime : Continuous (fun t : ℝ≥0 => (t : ℝ) * X.ψ 1) := by fun_prop
  have hc : HasCadlagPaths M P := by
    apply ae_of_all P
    intro ω
    refine ⟨?_, ?_⟩
    · intro t
      exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
        ((X.rightCont ω t).sub htime.continuousWithinAt)
    · intro t ht
      obtain ⟨l, hl⟩ := X.leftLim ω t (bot_lt_iff_ne_bot.mpr ht)
      refine ⟨Real.exp (l - (t : ℝ) * X.ψ 1), ?_⟩
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (hl.sub htime.continuousWithinAt)
  have hlp (t : ℝ≥0) : MemLp (M t) 2 P := by
    have he : MemLp (fun ω => Real.exp (X.X t ω)) 2 P := by
      simpa only [zero_add, X.X_zero, sub_zero, one_mul] using
        levy_bounded_stopping_increment_exp_memLp_two X (fun _ => 0)
          (isStoppingTime_const F 0) 0 (fun _ => le_rfl) t 1 zero_le_one
    simpa only [M, sub_eq_add_neg, Real.exp_add] using
      he.mul_const (Real.exp (-((t : ℝ) * X.ψ 1)))
  exact levy_isSemimartingale_of_compensated_exponential_stochlean X hF
    (fun t => (X.adapted t).mono (F.le_rightCont t) le_rfl)
    (Prove2MeSourceProof.h_5be316bda063706d2135fb14 hm hF hc hlp)
