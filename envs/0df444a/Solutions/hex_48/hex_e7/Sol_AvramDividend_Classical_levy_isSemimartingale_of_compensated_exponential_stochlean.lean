-- Prove2me | solution 1 for AvramDividend.Classical.levy_isSemimartingale_of_compensated_exponential_stochlean
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:54:54.819435+00:00
-- url     : https://prove2.me/submissions/76c814c5-c437-4c95-977b-611633fd3a9e

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
import Theorems.hex_cd.hex_3f.Thm_AvramDividend_Classical_isSemimartingale_of_horizon_agreement_off_small_sets
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_d1.hex_1a.Thm_AvramDividend_Classical_levy_running_infimum_measurable
import Definitions.hex_9a.hex_7d.Def_SourceProof_5fba6145a988c3f8a6970ab9
import Definitions.hex_c7.hex_4a.Def_SourceProof_00a8a291a5ec377d57feab0f
import Definitions.hex_ff.hex_62.Def_SourceProof_31d0de13ef1656df97c05a7d
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F G : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (hG : G.IsUsual P)
    (ha : Adapted G X.X)
    (hExp : IsSemimartingale
      (fun t ω => Real.exp (X.X t ω - (t : ℝ) * X.ψ 1)) G P) :
    IsSemimartingale X.X G P := by
  classical
  let Z := fun (t : ℝ≥0) (ω : Ω) => Real.exp (X.X t ω - (t : ℝ) * X.ψ 1)
  let time := fun (t : ℝ≥0) (_ : Ω) => (t : ℝ)
  have htFV : HasFiniteVariationPaths time P := by
    apply Filter.Eventually.of_forall
    intro ω
    have h : Monotone (fun t : ℝ≥0 => (t : ℝ)) := fun _ _ hab => hab
    exact (h.monotoneOn Set.univ).locallyBoundedVariationOn
  have htCad : HasCadlagPaths time P := by
    apply Filter.Eventually.of_forall
    intro ω
    exact ⟨fun _ => NNReal.continuous_coe.continuousWithinAt, fun t _ => ⟨(t : ℝ), NNReal.continuous_coe.continuousWithinAt⟩⟩
  have htAdapt : Adapted G time := fun _ => measurable_const
  have htSemi := Prove2MeSourceProof.h_00a8a291a5ec377d57feab0f htFV htAdapt hG htCad
  have hd := Prove2MeSourceProof.h_5fba6145a988c3f8a6970ab9 htSemi hG (show ContDiff ℝ 2 (fun u : ℝ => u * X.ψ 1) by fun_prop)
  apply isSemimartingale_of_horizon_agreement_off_small_sets X.X ha
  · apply Filter.Eventually.of_forall
    intro ω
    exact ⟨X.rightCont ω, fun t ht => X.leftLim ω t (bot_lt_iff_ne_bot.mpr ht)⟩
  intro T
  let L := fun ω : Ω => -sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ y = X.X s ω}
  let E := fun n : ℕ => {ω : Ω | (n : ℝ) < L ω}
  let a := fun n : ℕ => Real.exp (-(n : ℝ) - (T : ℝ) * |X.ψ 1|) / 2
  have ha0 (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let g := fun n (v : ℝ) => a n + (v - a n) * Real.smoothTransition ((v - a n) / a n)
  have hgpos (n : ℕ) (v : ℝ) : 0 < g n v := by
    dsimp [g]
    by_cases hl : v ≤ a n
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (ha0 n).le), mul_zero, add_zero]
      exact ha0 n
    · exact add_pos_of_pos_of_nonneg (ha0 n) (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hl)) (Real.smoothTransition.nonneg _))
  have hg (n : ℕ) : ContDiff ℝ 2 (fun v => Real.log (g n v)) := by
    apply ContDiff.log _ (fun v => (hgpos n v).ne')
    dsimp [g]
    fun_prop
  let Y := fun n (t : ℝ≥0) (ω : Ω) => Real.log (g n (Z t ω)) + (t : ℝ) * X.ψ 1
  refine ⟨Y, E, ?_, ?_, ?_⟩
  · intro n
    exact Prove2MeSourceProof.h_31d0de13ef1656df97c05a7d (Prove2MeSourceProof.h_5fba6145a988c3f8a6970ab9 (X := Z) (f := fun v => Real.log (g n v)) hExp hG (hg n)) hd
  · intro n ω hω t ht
    have hl : L ω ≤ (n : ℝ) := le_of_not_gt hω
    have hlow := csInf_le (levy_path_bddBelow_finite_horizon X T ω) (show X.X t ω ∈ {y : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ y = X.X s ω} from ⟨t, ht, rfl⟩)
    change -sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ y = X.X s ω} ≤ (n : ℝ) at hl
    have hdrift : (t : ℝ) * X.ψ 1 ≤ (T : ℝ) * |X.ψ 1| := (mul_le_mul_of_nonneg_left (le_abs_self _) t.2).trans (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht) (abs_nonneg _))
    have hthr : 2 * a n ≤ Z t ω := by
      dsimp [a, Z]
      calc
        2 * (Real.exp (-(n : ℝ) - (T : ℝ) * |X.ψ 1|) / 2) = Real.exp (-(n : ℝ) - (T : ℝ) * |X.ψ 1|) := by ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hcut : 1 ≤ (Z t ω - a n) / a n := (le_div_iff₀ (ha0 n)).mpr (by linarith)
    change X.X t ω = Real.log (a n + (Z t ω - a n) * Real.smoothTransition ((Z t ω - a n) / a n)) + (t : ℝ) * X.ψ 1
    rw [Real.smoothTransition.one_of_one_le hcut, mul_one, show a n + (Z t ω - a n) = Z t ω by ring]
    dsimp [Z]
    rw [Real.log_exp]
    ring
  · have hm : ∀ n, MeasurableSet (E n) := fun _ => measurableSet_lt measurable_const (levy_running_infimum_measurable X T)
    have hanti : Antitone E := by
      intro i j hij ω hω
      change (i : ℝ) < L ω
      change (j : ℝ) < L ω at hω
      exact lt_of_le_of_lt (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)) hω
    have hemp : (⋂ n, E n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hall
      obtain ⟨n, hn⟩ := exists_nat_gt (L ω)
      exact (not_lt_of_ge hn.le) (Set.mem_iInter.mp hall n)
    simpa only [hemp, measure_empty, Function.comp_def] using tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
