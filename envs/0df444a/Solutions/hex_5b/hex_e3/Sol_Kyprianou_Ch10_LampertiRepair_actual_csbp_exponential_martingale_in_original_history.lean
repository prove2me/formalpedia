-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_csbp_exponential_martingale_in_original_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:05:41.400046+00:00
-- url     : https://prove2.me/submissions/c8c27dd6-bb15-48c8-a9d7-97176aa164fe

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_f3.hex_03.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_martingale_from_history_reward_identity
import Theorems.hex_18.hex_8b.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_laplace_path_reward_martingale_identity
import Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch10_LampertiRepair_branching_generator_kernel_continuous_bounded
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x q : Time) (hq : 0 < q) :
    ∃ (F : Filtration Time m) (M : Time → Ω → ℝ) (C : ℝ),
      (∀ a, F a = naturalPast Y a) ∧ Martingale M F (Y.law x) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time,
        M a w = (expNegMass q (Y.process a w)).toReal -
          ∫ r in Ioc (0 : ℝ) (a : ℝ), (Y.process r.toNNReal w).toReal *
            (Mechanism.psi T q * Real.exp (-((q : ℝ) * (Y.process r.toNNReal w).toReal)))) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time, ContinuousWithinAt (fun t => M t w) (Ici a) a) ∧
      (∀ (a b : Time), a ≤ b → ∀ w, ‖M a w‖ ≤ 1 + C * b) := by
  obtain ⟨H0,hH0,hV0⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  let H (p : ℝ × Ω) := H0 (p.1.toNNReal,p.2)
  have hH : Measurable H := hH0.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hV : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w :=
    (hV0 x).mono (fun w h s => h s.toNNReal)
  let E (z : Mass) := (expNegMass q z).toReal
  let K (z : Mass) := Mechanism.psi T q * (z.toReal * Real.exp (-((q : ℝ) * z.toReal)))
  have hE : Continuous E := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous q hq).2
  have hEb (z : Mass) : ‖E z‖ ≤ 1 := by
    change ‖(expNegMass q z).toReal‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hz : z = ⊤
    · simp [expNegMass,hz]
    · simp only [expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg NNReal.zero_le_coe ENNReal.toReal_nonneg))
  obtain ⟨hK,C,hCb⟩ :=
    Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded (Mechanism.psi T q) (q : ℝ) (NNReal.coe_pos.mpr hq)
  have hI (a b : Time) (hab : a ≤ b) (A : Set Ω)
      (hA : MeasurableSet[naturalPast Y a] A) :
      (∫ w in A, E (Y.process b w) ∂Y.law x) -
        (∫ w in A, E (Y.process a w) ∂Y.law x) =
        ∫ w in A, (∫ t in (a : ℝ)..(b : ℝ), K (H (t,w))) ∂Y.law x := by
    have hAN : MeasurableSet[naturalPast Y ((a : ℝ).toNNReal)] A := by
      change @MeasurableSet Ω (naturalPast Y ((a : ℝ).toNNReal)) A
      rw [Real.toNNReal_coe]
      exact hA
    simpa only [Real.toNNReal_coe] using
      Kyprianou.Ch10.LampertiRepair.actual_population_laplace_path_reward_martingale_identity Y hB hM hY T u hu hLap x q hq
        (a : ℝ) (b : ℝ) NNReal.zero_le_coe (NNReal.coe_le_coe.mpr hab) A
        hAN H hH hV
  obtain ⟨F,M,hF,hMa,hRep,hRc,hBnd⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_population_martingale_from_history_reward_identity Y hY x E K hE hK.measurable
      1 C hEb hCb H hH hV hI
  refine ⟨F,M,C,hF,hMa,?_,hRc,hBnd⟩
  filter_upwards [hRep,hV] with w hw hv
  intro t
  rw [hw t,intervalIntegral.integral_of_le NNReal.zero_le_coe]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  change K (H (r,w)) = _
  rw [hv r]
  dsimp [K]
  ring
