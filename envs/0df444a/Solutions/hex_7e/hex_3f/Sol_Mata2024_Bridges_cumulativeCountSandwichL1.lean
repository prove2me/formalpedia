-- Prove2me | solution 1 for Mata2024.Bridges.cumulativeCountSandwichL1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:43:31.721017+00:00
-- url     : https://prove2.me/submissions/5dad8548-ef2e-448f-a8fd-c93ef9ddd9b3

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A)
    (U V : A → ℝ) (hU : Integrable U μ) (hV : Integrable V μ)
    (X Y L R : ℝ → A → ℝ)
    (hX : ∀ ε > 0, Integrable (X ε) μ)
    (hY : ∀ ε > 0, Integrable (Y ε) μ)
    (hL : ∀ ε > 0, AEStronglyMeasurable (L ε) μ)
    (hR : ∀ ε > 0, AEStronglyMeasurable (R ε) μ)
    (hB : ∀ ε > 0, ∀ᵐ a ∂μ, X ε a ≤ L ε a ∧ L ε a ≤ U a ∧
        Y ε a ≤ R ε a ∧ R ε a ≤ V a)
    (hUX : Tendsto (fun ε : ℝ => ∫ a,X ε a ∂μ) (𝓝[>] 0) (𝓝 (∫ a,U a ∂μ)))
    (hVY : Tendsto (fun ε : ℝ => ∫ a,Y ε a ∂μ) (𝓝[>] 0) (𝓝 (∫ a,V a ∂μ))) :
    Tendsto (fun ε : ℝ => ∫ a, |(L ε a-R ε a)-(U a-V a)| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let G (ε : ℝ) (a : A) := U a-X ε a+(V a-Y ε a)
  let H (ε : ℝ) (a : A) := |(L ε a-R ε a)-(U a-V a)|
  have h (ε : ℝ) (he : 0<ε) : ∀ᵐ a ∂μ, H ε a ≤ G ε a := by
    filter_upwards [hB ε he] with a ha
    change |(L ε a-R ε a)-(U a-V a)| ≤ U a-X ε a+(V a-Y ε a)
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2]
  have hG (ε : ℝ) (he : 0<ε) : Integrable (G ε) μ :=
    (hU.sub (hX ε he)).add (hV.sub (hY ε he))
  have hH (ε : ℝ) (he : 0<ε) : Integrable (H ε) μ := by
    apply (hG ε he).mono' ((((hL ε he).sub (hR ε he)).sub
      (hU.sub hV).aestronglyMeasurable).norm)
    filter_upwards [h ε he] with a ha
    change ‖H ε a‖ ≤ G ε a
    rwa [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  have up : Tendsto (fun ε : ℝ => ∫ a,G ε a ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have H₀ : Tendsto (fun ε : ℝ => ((∫ a,U a ∂μ)-(∫ a,X ε a ∂μ))+
        ((∫ a,V a ∂μ)-(∫ a,Y ε a ∂μ))) (𝓝[>] 0)
          (𝓝 (((∫ a,U a ∂μ)-(∫ a,U a ∂μ))+((∫ a,V a ∂μ)-(∫ a,V a ∂μ)))) :=
      (tendsto_const_nhds.sub hUX).add (tendsto_const_nhds.sub hVY)
    have H₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ a,G ε a ∂μ) =
        ((∫ a,U a ∂μ)-(∫ a,X ε a ∂μ))+((∫ a,V a ∂μ)-(∫ a,Y ε a ∂μ)) := by
      filter_upwards [hp] with ε he
      change (∫ a,(U a-X ε a)+(V a-Y ε a) ∂μ) = _
      rw [integral_add (f:=fun a => U a-X ε a) (g:=fun a => V a-Y ε a)
        (hU.sub (hX ε he)) (hV.sub (hY ε he)),
        integral_sub hU (hX ε he),integral_sub hV (hY ε he)]
    exact (by simpa only [sub_self,add_zero] using H₀.congr' (H₁.mono (fun _ h => h.symm)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall (fun ε => integral_nonneg (fun _ => abs_nonneg _)))
    (hp.mono (fun ε he => integral_mono_ae (hH ε he) (hG ε he) (h ε he)))
