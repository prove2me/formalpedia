-- Prove2me | solution 1 for RefractedLevy2010.Bridges.zeroPhysicalJumpWitness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:55:35.83233+00:00
-- url     : https://prove2.me/submissions/c8bf7499-9df0-46e3-802a-6867dae2af81

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_eb.hex_35.Thm_AvramDividend_Classical_avram_wave5_02a_actual_source_intrinsic_sfinite_kernel

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (H : Ω → (ℝ≥0 × ℝ) → ℝ≥0∞) (hH : Measurable (Function.uncurry H))
    (hΔ : ∀ ω, Measurable (fun t : ℝ≥0 => X.X t ω-Function.leftLim (fun s => X.X s ω) t))
    (h0 : (∫⁻ ω, ∫⁻ p, H ω p ∂((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧
          X.X t ω-Function.leftLim (fun s => X.X s ω) t ≠ 0}).map
        (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s => X.X s ω) t))) ∂P) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      X.X t ω-Function.leftLim (fun s => X.X s ω) t ≠ 0 →
      H ω (t,X.X t ω-Function.leftLim (fun s => X.X s ω) t) = 0 := by
  obtain ⟨κ,hκfin,hκ⟩ := avram_wave5_02a_actual_source_intrinsic_sfinite_kernel X
  letI := hκfin
  have hm := hH.lintegral_kernel_prod_right' (κ := κ)
  have hB : ∀ᵐ ω ∂P, (∫⁻ p, H ω p ∂κ ω) = 0 :=
    (lintegral_eq_zero_iff hm).mp (by simpa only [hκ,Function.uncurry] using h0)
  filter_upwards [hB] with ω hω
  intro t ht hneq
  let Δ (s : ℝ≥0) := X.X s ω-Function.leftLim (fun v => X.X v ω) s
  let D : Set ℝ≥0 := {s | 0 < s ∧ Δ s ≠ 0}
  let Z (s : ℝ≥0) := (s,Δ s)
  have hZ : Measurable Z := measurable_id.prodMk (hΔ ω)
  have hmH : Measurable (H ω) := hH.comp (measurable_const.prodMk measurable_id)
  rw [hκ ω,lintegral_map hmH hZ] at hω
  have hsub : ({t} : Set ℝ≥0) ⊆ D := singleton_subset_iff.mpr ⟨ht,hneq⟩
  have hI := lintegral_mono_set (μ := Measure.count) (f := fun s => H ω (Z s)) hsub
  change (∫⁻ s in ({t} : Set ℝ≥0), H ω (Z s) ∂Measure.count) ≤
    ∫⁻ s in D,H ω (Z s) ∂Measure.count at hI
  rw [Measure.restrict_singleton,Measure.count_singleton,one_smul,lintegral_dirac _ _] at hI
  exact bot_unique (hI.trans_eq hω)
