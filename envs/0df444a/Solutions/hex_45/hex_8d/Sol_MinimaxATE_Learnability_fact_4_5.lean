-- Prove2me | solution 1 for MinimaxATE.Learnability.fact_4_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:51:42.538168+00:00
-- url     : https://prove2.me/submissions/d27910e9-9d2e-4188-b367-3d71d6066e10

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
namespace MinimaxATE.Learnability

universe u

theorem _root_.solution : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (J : ℕ) (Z : Fin J → Ω → ℝ), (∀ j, Measurable (Z j)) → iIndepFun Z μ →
      (∀ j ω, 0 ≤ Z j ω) →
      (∀ j, ∀ z : ℝ, 0 ≤ z → μ {ω | z < Z j ω} ≤ ENNReal.ofReal (Real.exp (-z))) →
    ∀ (η : ℝ), 0 < η → η < 1 →
      μ {ω | C * ((J : ℝ) + Real.log (2 / η)) < ∑ j, Z j ω} ≤ ENNReal.ofReal η  := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro Ω _ μ hμ J Z hZm hind hZ0 htail η hη hη1
  haveI := hμ
  have hlint : ∀ j, ∫⁻ ω, ENNReal.ofReal (Real.exp (Z j ω / 2)) ∂μ ≤ 2 := by
    intro j
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))
      ((Real.continuous_exp.measurable.comp ((hZm j).div_const 2)).aemeasurable)]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Set.disjoint_left.2 (fun x hx hx' => not_lt.2 hx.2 hx'))]
    have h1 : ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {a | t < Real.exp (Z j a / 2)} ≤ 1 := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {a | t < Real.exp (Z j a / 2)} ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, 1 :=
            lintegral_mono (fun t => prob_le_one)
        _ = 1 := by simp
    have h2 : ∫⁻ t in Set.Ioi (1 : ℝ), μ {a | t < Real.exp (Z j a / 2)} ≤ 1 := by
      have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
      have hval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) = 1 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]
        norm_num
      calc ∫⁻ t in Set.Ioi (1 : ℝ), μ {a | t < Real.exp (Z j a / 2)}
          ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
            have ht1 : (1 : ℝ) < t := ht
            have htp : 0 < t := by linarith
            have hsub : {a | t < Real.exp (Z j a / 2)} = {a | 2 * Real.log t < Z j a} := by
              ext a
              simp only [Set.mem_setOf_eq]
              rw [← Real.log_lt_log_iff htp (Real.exp_pos _), Real.log_exp]
              constructor <;> intro h <;> linarith
            rw [hsub]
            refine (htail j (2 * Real.log t) (by have := Real.log_pos ht1; linarith)).trans ?_
            apply le_of_eq
            congr 1
            rw [Real.rpow_def_of_pos htp]
            congr 1
            ring
        _ = ENNReal.ofReal (∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ)) :=
            (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
              (fun t ht => Real.rpow_nonneg (by linarith [show (1 : ℝ) < t from ht]) _))).symm
        _ = 1 := by rw [hval]; simp
    calc _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hZi : ∀ j, Integrable (fun ω => Real.exp ((1 / 2 : ℝ) * Z j ω)) μ := by
    intro j
    have hm : AEStronglyMeasurable (fun ω => Real.exp ((1 / 2 : ℝ) * Z j ω)) μ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        (hZm j).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    unfold HasFiniteIntegral
    have e : ∫⁻ ω, ‖Real.exp ((1 / 2 : ℝ) * Z j ω)‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Real.exp (Z j ω / 2)) ∂μ := by
      refine lintegral_congr (fun ω => ?_)
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      congr 2
      ring
    rw [e]
    exact lt_of_le_of_lt (hlint j) (by simp)
  have hmgf : ∀ j, mgf (Z j) μ (1 / 2) ≤ 2 := by
    intro j
    unfold mgf
    have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp ((1 / 2 : ℝ) * Z j ω) := ae_of_all _ (fun ω => (Real.exp_pos _).le)
    rw [integral_eq_lintegral_of_nonneg_ae hnn (hZi j).aestronglyMeasurable]
    have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * Z j ω)) ∂μ ≤ 2 := by
      refine le_trans (le_of_eq ?_) (hlint j)
      refine lintegral_congr (fun ω => ?_)
      congr 2
      ring
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h2)
  have hint : Integrable (fun ω => Real.exp ((1 / 2 : ℝ) * (∑ j, Z j) ω)) μ :=
    hind.integrable_exp_mul_sum hZm (s := Finset.univ) (fun j _ => hZi j)
  have hmg : mgf (∑ j, Z j) μ (1 / 2) ≤ 2 ^ J := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ j, mgf (Z j) μ (1 / 2) ≤ ∏ j : Fin J, (2 : ℝ) :=
          Finset.prod_le_prod (fun j _ => mgf_nonneg) (fun j _ => hmgf j)
      _ = 2 ^ J := by simp
  set a : ℝ := 2 * ((J : ℝ) + Real.log (2 / η)) with ha
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ j, Z j) a (t := 1 / 2) (by norm_num) hint
  have hnum : Real.exp (-(1 / 2 : ℝ) * a) * 2 ^ J ≤ η := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have e2 : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e2, ← Real.exp_add]
    calc Real.exp (-(1 / 2 : ℝ) * a + (J : ℝ) * Real.log 2) ≤ Real.exp (Real.log η) := by
          apply Real.exp_le_exp.2
          have : Real.log (2 / η) = Real.log 2 - Real.log η := Real.log_div (by norm_num) hη.ne'
          simp only [ha]
          rw [this]
          have hJ : (0 : ℝ) ≤ J := by positivity
          nlinarith
      _ = η := Real.exp_log hη
  have hsub : {ω | 2 * ((J : ℝ) + Real.log (2 / η)) < ∑ j, Z j ω} ⊆ {ω | a ≤ (∑ j, Z j) ω} := by
    intro ω hω
    have h' : 2 * ((J : ℝ) + Real.log (2 / η)) < ∑ j, Z j ω := hω
    show a ≤ (∑ j, Z j) ω
    rw [Finset.sum_apply]
    exact h'.le
  calc μ {ω | 2 * ((J : ℝ) + Real.log (2 / η)) < ∑ j, Z j ω} ≤ μ {ω | a ≤ (∑ j, Z j) ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | a ≤ (∑ j, Z j) ω}) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        calc μ.real {ω | a ≤ (∑ j, Z j) ω} ≤ Real.exp (-(1 / 2 : ℝ) * a) * mgf (∑ j, Z j) μ (1 / 2) := hch
          _ ≤ Real.exp (-(1 / 2 : ℝ) * a) * 2 ^ J := mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
          _ ≤ η := hnum


end MinimaxATE.Learnability

