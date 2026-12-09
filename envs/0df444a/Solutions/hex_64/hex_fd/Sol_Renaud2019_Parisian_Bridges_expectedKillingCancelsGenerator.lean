-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedKillingCancelsGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:38.465302+00:00
-- url     : https://prove2.me/submissions/fd0bc18c-e6ba-4826-98c4-3201befdf52c

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℝ → Set Ω) (hS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) (T : ℝ)
    (F J : ℝ → Ω → ℝ)
    (hFm : Measurable (Function.uncurry F)) (hJm : Measurable (Function.uncurry J))
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hF : ∀ s ω, ω ∈ S s → ‖F s ω‖ ≤ M)
    (hJ : ∀ s ω, ω ∈ S s → ‖J s ω‖ ≤ N)
    (hHJB : ∀ s ω, ω ∈ S s → F s ω+J s ω ≤ 0) :
    (IntegrableOn (fun s => ∫ ω in S s, F s ω ∂P) (Ioo (0:ℝ) T)) ∧
    ((∫ s in Ioo (0:ℝ) T, ∫ ω in S s,F s ω ∂P)+
      (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,J s ω ∂P) ≤ 0) := by
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) T)
  let A : Set (ℝ × Ω) := {z | z.2 ∈ S z.1}
  letI : IsFiniteMeasure V := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have H (G : ℝ → Ω → ℝ) (hmG : Measurable (Function.uncurry G)) (B : ℝ) (hB : 0 ≤ B)
      (hG : ∀ s ω, ω ∈ S s → ‖G s ω‖ ≤ B) :
      (∀ s, IntegrableOn (G s) (S s) P) ∧ Integrable (fun s => ∫ ω in S s,G s ω ∂P) V := by
    have H₀ (s : ℝ) : MeasurableSet (S s) := (measurable_const.prodMk measurable_id) hS
    have hV (z : ℝ × Ω) : ‖A.indicator (Function.uncurry G) z‖ ≤ B := by
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact hG z.1 z.2 hz
      · simpa only [indicator_of_notMem hz,norm_zero] using hB
    have hi (s : ℝ) : IntegrableOn (G s) (S s) P := by
      apply (integrable_const B).mono (((hmG.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := P) (H₀ s)] with ω hω
      exact (hG s ω hω).trans (le_abs_self _)
    refine ⟨hi,?_⟩
    have hm : StronglyMeasurable (Function.uncurry
      (fun s ω => A.indicator (Function.uncurry G) (s,ω))) :=
      (hmG.indicator hS).stronglyMeasurable
    have he (s : ℝ) : (∫ ω in S s,G s ω ∂P) =
        ∫ ω,A.indicator (Function.uncurry G) (s,ω) ∂P := by
      rw [← integral_indicator (H₀ s)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => rfl)
    simp_rw [he]
    apply (integrable_const B).mono hm.integral_prod_right.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI : Integrable (fun ω => A.indicator (Function.uncurry G) (s,ω)) P := by
      apply (integrable_const B).mono
        (((hmG.indicator hS).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      exact Eventually.of_forall fun ω => (hV (s,ω)).trans (le_abs_self _)
    exact (integral_mono hI.norm (integrable_const B) (fun ω => hV (s,ω))).trans
      (by simp [abs_of_nonneg hB])
  obtain ⟨hIF,hIF'⟩ := H F hFm M hM hF
  obtain ⟨hIJ,hIJ'⟩ := H J hJm N hN hJ
  refine ⟨hIF',?_⟩
  rw [← integral_add hIF' hIJ']
  apply integral_nonpos
  intro s
  change (∫ ω in S s,F s ω ∂P) + (∫ ω in S s,J s ω ∂P) ≤ (0:ℝ)
  rw [← integral_add (hIF s) (hIJ s)]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (μ := P) ((measurable_const.prodMk measurable_id) hS)] with ω hω
  exact hHJB s ω hω
