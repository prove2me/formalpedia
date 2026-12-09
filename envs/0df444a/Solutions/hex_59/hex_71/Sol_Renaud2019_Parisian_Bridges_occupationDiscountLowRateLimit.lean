-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationDiscountLowRateLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:52:58.253535+00:00
-- url     : https://prove2.me/submissions/c05365cd-fa53-45cd-8bdb-1ae301501d6e

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem solution {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Ω → Measure T) (A B : Ω → T → ℝ)
    (hA : ∀ ω t, 0 ≤ A ω t)
    (hmA : ∀ ω, Measurable (A ω)) (hmB : ∀ ω, Measurable (B ω))
    (hm : ∀ (p : ℝ), AEMeasurable (fun ω =>
      ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω) P) :
    Tendsto (fun p : ℝ => ∫⁻ ω, ∫⁻ t,
      ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω ∂P)
      (𝓝[>] 0) (𝓝 (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω ∂P)) := by
  let e (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have he (n : ℕ) : 0 < e n := by
    change 0 < ((n : ℝ) + 1)⁻¹
    positivity
  have heanti : Antitone e := by
    intro m n hmn
    change ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact add_le_add_left (by exact_mod_cast hmn) 1
  have helim : Tendsto e atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hc
  let F (p : ℝ) (ω : Ω) (t : T) := ENNReal.ofReal (Real.exp (B ω t-p*A ω t))
  let J (p : ℝ) (ω : Ω) := ∫⁻ t, F p ω t ∂ν ω
  let K (p : ℝ) := ∫⁻ ω, J p ω ∂P
  let M := ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω ∂P
  have hanti : ∀ ω t, Antitone (fun p => F p ω t) := by
    intro ω t p r hpr
    dsimp [F]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hpr (hA ω t)) _))
  have hseq : Monotone (fun n ω t => F (e n) ω t) := by
    intro n m hnm ω t
    exact hanti ω t (heanti hnm)
  have hsup (ω : Ω) (t : T) :
      (⨆ n, F (e n) ω t) = ENNReal.ofReal (Real.exp (B ω t)) := by
    apply tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => hseq h ω t))
    have hc : Continuous (fun p : ℝ => F p ω t) := ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [F, Function.comp_def] using hc.continuousAt.tendsto.comp helim
  have hJ (ω : Ω) : (⨆ n, J (e n) ω) =
      ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω := by
    unfold J
    rw [← lintegral_iSup]
    · exact lintegral_congr (hsup ω)
    · intro n
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp ((hmB ω).sub ((hmA ω).const_mul (e n))))
    · intro n m hnm t
      exact hseq hnm ω t
  have hK : (⨆ n, K (e n)) = M := by
    unfold K M
    rw [← lintegral_iSup']
    · exact lintegral_congr hJ
    · exact fun n => hm (e n)
    · exact Eventually.of_forall (fun ω n m hnm => lintegral_mono (hseq hnm ω))
  change Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 M)
  apply tendsto_order.2
  constructor
  · intro l hl
    have hn : ∃ n, l < K (e n) := by
      by_contra hn
      have hh : ∀ n : ℕ, K (e n) ≤ l := fun n => le_of_not_gt (fun h => hn ⟨n,h⟩)
      exact (not_le_of_gt hl) (hK ▸ iSup_le hh)
    obtain ⟨n, hn⟩ := hn
    have hev : ∀ᶠ p : ℝ in 𝓝[>] 0, p < e n :=
      (eventually_lt_nhds (he n)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev] with p hp
    exact hn.trans_le (lintegral_mono (fun ω => lintegral_mono (fun t => hanti ω t hp.le)))
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with p hp
    refine lt_of_le_of_lt ?_ hl
    change 0 < p at hp
    exact lintegral_mono (fun ω => lintegral_mono (fun t => by
      simpa [F] using hanti ω t hp.le))
