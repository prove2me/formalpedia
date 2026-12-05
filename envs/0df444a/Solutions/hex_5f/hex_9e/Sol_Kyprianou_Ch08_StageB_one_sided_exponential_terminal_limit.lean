-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.one_sided_exponential_terminal_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:36.607175+00:00
-- url     : https://prove2.me/submissions/23b121ba-ac56-4eca-b74b-5c8023500200

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Topology

/-- A finite-ruin payoff plus a deterministic-time survival term. No almost-sure
    finiteness assumption on the ruin clock is needed. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ≥0) (ht : Measurable τ) (V : ℝ≥0 → Ω → ℝ)
    (hV : ∀ s, Integrable (V s) P) (hVn : ∀ s w, 0 ≤ V s w)
    (hVT : Tendsto (fun n : ℕ => ∫ w, V n w ∂P) atTop (𝓝 0))
    (T : Ω → ℝ) (hT : Integrable T P)
    (hTval : ∀ w, τ w ≠ ⊤ → T w = V ((τ w).untopD 0) w)
    (hTtop : ∀ w, τ w = ⊤ → T w = 0) :
    Tendsto (fun n : ℕ => ∫ w, V ((min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w ∂P)
      atTop (𝓝 (∫ w, T w ∂P)) := by
  classical
  let A (n : ℕ) : Set Ω := {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  let L (n : ℕ) := (A n).indicator T
  let R (n : ℕ) := ((A n)ᶜ).indicator (V n)
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_le ht measurable_const
  have hL (n : ℕ) : Integrable (L n) P := hT.indicator (hm n)
  have hR (n : ℕ) : Integrable (R n) P := (hV n).indicator (hm n).compl
  have hLe (n : ℕ) (w : Ω) : ‖L n w‖ ≤ ‖T w‖ := by
    by_cases hw : w ∈ A n <;> simp [L,hw,norm_nonneg]
  have hLimL : Tendsto (fun n => ∫ w, L n w ∂P) atTop (𝓝 (∫ w, T w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => ‖T w‖)
      (fun n => (hL n).aestronglyMeasurable) hT.norm
      (fun n => ae_of_all P (hLe n)) ?_
    apply ae_of_all P
    intro w
    by_cases hw : τ w = ⊤
    · have he : (fun n => L n w) = fun _ => (0 : ℝ) := by
        funext n
        have hz : w ∉ A n := by
          change ¬ τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
          rw [hw]
          exact not_le.mpr (WithTop.coe_lt_top _)
        simp [L,hz]
      rw [he,hTtop w hw]
      exact tendsto_const_nhds
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
      obtain ⟨N,hN⟩ := exists_nat_ge t
      apply (tendsto_const_nhds (x := T w)).congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hmem : w ∈ A n := by
        change τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
        rw [← ht,WithTop.coe_le_coe]
        exact hN.trans (by exact_mod_cast hn)
      simp [L,hmem]
  have hR0 (n : ℕ) (w : Ω) : 0 ≤ R n w ∧ R n w ≤ V n w := by
    by_cases hw : w ∈ A n <;> simp [R,hw,hVn]
  have hLimR : Tendsto (fun n => ∫ w, R n w ∂P) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun n => integral_nonneg (fun w => (hR0 n w).1)) ?_ hVT
    exact fun n => integral_mono (hR n) (hV n) (fun w => (hR0 n w).2)
  have h := hLimL.add hLimR
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [] with n
  rw [← integral_add (hL n) (hR n)]
  apply integral_congr_ae
  apply ae_of_all P
  intro w
  by_cases hw : w ∈ A n
  · have hw' : τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := hw
    have hf : τ w ≠ ⊤ := (hw'.trans_lt (WithTop.coe_lt_top _)).ne
    have he : min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0) = τ w := min_eq_left hw'
    simp only [L,R,indicator_of_mem hw,mem_compl_iff,not_not,indicator_of_notMem (show w ∉ (A n)ᶜ from fun hn => hn hw),add_zero,hTval w hf]
    change V ((τ w).untopD 0) w = V ((min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w
    rw [he]
  · have hw' : ((n : ℝ≥0) : WithTop ℝ≥0) ≤ τ w := le_of_not_ge hw
    have he : min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0) = ((n : ℝ≥0) : WithTop ℝ≥0) := min_eq_right hw'
    simp only [L,R,indicator_of_notMem hw,indicator_of_mem (show w ∈ (A n)ᶜ from hw),zero_add]
    change V (n : ℝ≥0) w = V ((min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w
    rw [he, WithTop.untopD_coe]
