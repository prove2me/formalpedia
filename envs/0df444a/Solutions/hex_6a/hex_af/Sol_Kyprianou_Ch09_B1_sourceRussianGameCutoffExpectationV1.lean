-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameCutoffExpectationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:25:29.329293+00:00
-- url     : https://prove2.me/submissions/e914181f-43ca-4b04-9f51-2a65cd51c9ae

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology

/-- A uniformly dominated, vanishing finite-time state reward can be
sampled at unbounded extended stops by deterministic cutoffs. Unlike
ordinary optional sampling this uses only terminal behaviour. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0)
    (D : Ω → ℝ) (hD : Integrable D P)
    (hBound : ∀ᵐ w ∂P, (∀ t, ‖G t w‖ ≤ D w) ∧
      Tendsto (fun t => G t w) atTop (𝓝 0)) :
    let Ginf := fun w => match ρ w with
      | ⊤ => 0
      | (t : ℝ≥0) => G t w
    let Gn := fun (n : ℕ) w => G ((min (ρ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w
    (∀ n, AEStronglyMeasurable (Gn n) P) →
    Integrable Ginf P ∧
      Tendsto (fun n => ∫ w, Gn n w ∂P) atTop (𝓝 (∫ w, Ginf w ∂P)) := by
  intro Ginf Gn hGn
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => Gn n w) atTop (𝓝 (Ginf w)) := by
    filter_upwards [hBound] with w hw
    by_cases hρ : ρ w = ⊤
    · have he : (fun n : ℕ => Gn n w) = fun n : ℕ => G (n : ℝ≥0) w := by
        funext n
        change G ((min (ρ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w = G (n : ℝ≥0) w
        rw [hρ,min_eq_right le_top]
        rfl
      rw [he]
      simpa [Ginf,hρ,Function.comp_def] using
        hw.2.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hρ
      obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
      have he : (fun n : ℕ => Ginf w) =ᶠ[atTop] (fun n : ℕ => Gn n w) := by
        filter_upwards [eventually_ge_atTop n] with m hm
        have hb : t ≤ (m : ℝ≥0) := by exact_mod_cast hn.trans (Nat.cast_le.mpr hm)
        change (match ρ w with | ⊤ => 0 | (s : ℝ≥0) => G s w) =
          G ((min (ρ w) (↑(m : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w
        rw [← ht, min_eq_left (WithTop.coe_le_coe.mpr hb)]
        rfl
      exact tendsto_const_nhds.congr' he
  refine ⟨Integrable.mono' hD (aestronglyMeasurable_of_tendsto_ae _ hGn hLim) ?_,
    tendsto_integral_of_dominated_convergence D hGn hD (fun _ => hBound.mono (fun w hw => hw.1 _)) hLim⟩
  filter_upwards [hBound] with w hw
  unfold Ginf
  split
  · simpa using (norm_nonneg (G 0 w)).trans (hw.1 0)
  · exact hw.1 _
