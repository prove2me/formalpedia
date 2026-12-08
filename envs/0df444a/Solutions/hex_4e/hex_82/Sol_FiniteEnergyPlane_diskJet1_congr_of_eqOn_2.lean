-- Prove2me | solution 2 for FiniteEnergyPlane.diskJet1_congr_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:39:44.7122+00:00
-- url     : https://prove2.me/submissions/7c79b85a-0c13-467e-80d6-517debedcdb4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

open MeasureTheory Metric FiniteEnergyPlane Topology
open scoped ContDiff ENNReal

theorem solution (f g : ℂ → V 1) (h : Set.EqOn f g (ball 0 1)) :
    diskJet1 f = diskJet1 g := by
  have hae : f =ᵐ[diskMeasure] g := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact h hx
  have hae1 : iteratedFDeriv ℝ 1 f =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 g := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hev : f =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact h hy
    ext m
    simp only [iteratedFDeriv_one_apply]
    rw [hev.fderiv_eq]
  have congr_of_ae : ∀ {X : Type} [NormedAddCommGroup X] {φ ψ : ℂ → X},
      φ =ᵐ[diskMeasure] ψ → diskLpOrZero φ = diskLpOrZero ψ := by
    intro X _ φ ψ hφψ
    by_cases hφ : MemLp φ 4 diskMeasure
    · have hψ : MemLp ψ 4 diskMeasure := (memLp_congr_ae hφψ).mp hφ
      simp only [diskLpOrZero, dif_pos hφ, dif_pos hψ]
      exact hφ.toLp_congr hψ hφψ
    · have hψ : ¬ MemLp ψ 4 diskMeasure := fun hψ => hφ ((memLp_congr_ae hφψ).mpr hψ)
      simp only [diskLpOrZero, dif_neg hφ, dif_neg hψ]
  have h0 : diskLpOrZero f = diskLpOrZero g := congr_of_ae hae
  have h1 : diskLpOrZero (iteratedFDeriv ℝ 1 f) =
      diskLpOrZero (iteratedFDeriv ℝ 1 g) := congr_of_ae hae1
  show (diskLpOrZero f, diskLpOrZero (iteratedFDeriv ℝ 1 f)) =
    (diskLpOrZero g, diskLpOrZero (iteratedFDeriv ℝ 1 g))
  exact congrArg₂ Prod.mk h0 h1
