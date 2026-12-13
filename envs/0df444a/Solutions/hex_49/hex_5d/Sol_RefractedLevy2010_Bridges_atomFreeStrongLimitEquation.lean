-- Prove2me | solution 1 for RefractedLevy2010.Bridges.atomFreeStrongLimitEquation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:21:13.064833+00:00
-- url     : https://prove2.me/submissions/6224ff14-4a61-4d9f-920e-2c86f1da3ecf

import Theorems.hex_8c.hex_6a.Thm_RefractedLevy2010_Bridges_thresholdIntegralLimit
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U)
    (hatom : NoOccupationAtom P U b) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0 := by
  letI := X.isProbability
  have hm (V : ℝ≥0 → Ω → ℝ) (hV : Regular V) :
      Measurable (fun z : ℝ × Ω => V z.1.toNNReal z.2) :=
    hV.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hr : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ ω ∂P, U s.toNNReal ω ≠ b :=
    hatom.mono fun s hs => ae_iff.mpr (by simpa only [not_ne_iff] using hs)
  have hz : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), U s.toNNReal ω ≠ b :=
    (Measure.ae_ae_comm ((measurableSet_eq_fun (hm U hregular) measurable_const).compl)).mp hr
  have hA : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ n ≥ N, ∀ t ≤ (k : ℝ≥0), |(Xn n).X t ω - X.X t ω| < ε :=
    ae_all_iff.mpr fun k => happrox.2.1 (k : ℝ≥0)
  have hB : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ n ≥ N, ∀ t ≤ (k : ℝ≥0), |Un n t ω - U t ω| < ε :=
    ae_all_iff.mpr fun k => hlimit (k : ℝ≥0)
  filter_upwards [hz, hA, hB, ae_all_iff.mpr (fun n => (hUn n).2.2)] with ω hω ha hu he
  have limitAt (F : ℕ → ℝ≥0 → ℝ) (f : ℝ≥0 → ℝ)
      (H : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ (k : ℝ≥0),
        |F n t - f t| < ε) (t : ℝ≥0) :
      Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge t
    obtain ⟨N,hN⟩ := H k ε hε
    exact eventually_atTop.mpr ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn t hk⟩
  intro t
  have hUs := limitAt (fun n s => Un n s ω) (fun s => U s ω) hu
  have hXs := limitAt (fun n s => (Xn n).X s ω) (fun s => X.X s ω) ha
  have hi := RefractedLevy2010.Bridges.thresholdIntegralLimit
    (fun n s => Un n s.toNNReal ω) (fun s => U s.toNNReal ω) b (t : ℝ)
    (fun n => (hm (Un n) (hUn n).2.1).comp (measurable_id.prodMk measurable_const))
    (Eventually.of_forall fun s => hUs s.toNNReal) ?_
  · have hR := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add (hXs t)).sub (tendsto_const_nhds.mul hi :
        Tendsto (fun n => δ * ∫ s in (0 : ℝ)..(t : ℝ), if b < Un n s.toNNReal ω then (1 : ℝ) else 0)
          atTop (𝓝 (δ * ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0)))
    exact tendsto_nhds_unique (hUs t) (hR.congr fun n => (he n t).symm)
  · apply ae_mono (Measure.restrict_mono ?_ le_rfl) hω
    rw [uIoc_of_le t.coe_nonneg]
    intro s hs
    exact hs.1
