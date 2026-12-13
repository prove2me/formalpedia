-- Prove2me | solution 1 for KLP2012.Bridges.zeroRateProfileDifferentiable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:40.546644+00:00
-- url     : https://prove2.me/submissions/d36fe6ee-71b5-4922-bc28-dc80b7251c38

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_31.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_standing
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ q p φ : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hp : IsRoot X.ψ q p) (hφ : IsRoot (fun θ=>X.ψ θ-δ*θ) q φ)
    (hν : X.ν ≪ volume) :
    ContDiffOn ℝ 1 (refractionValue V W q δ φ 0) (Ioi 0) := by
  obtain ⟨Y,hPath,hσY,hνY,hψY,hdY⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
  have hVB : Y.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσY,hνY]
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ hQ
    simpa only [hψY,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψY] using hQ)
  have hYN : ¬Y.HasMonotonePaths := by
    rintro ⟨hy,hn|hn⟩
    · rw [hdY] at hn
      linarith [hδ.2 (hVB.mp hy)]
    · exact hX.1 ⟨hVB.mp hy,Or.inr (hνY.symm.trans hn)⟩
  haveI := X.isProbability
  have hYS : Y.Standing := by
    refine ⟨hYN,?_,Or.inr (Or.inr (hνY.symm ▸ hν))⟩
    have he : Y.X 1 = (fun (w : Ω) => X.X 1 w - δ) := by
      funext w
      simpa only [NNReal.coe_one,mul_one] using hPath 1 w
    rw [he]
    exact hX.2.1.sub (integrable_const _)
  have hVC := AvramDividend.Classical.scaleFunction_contDiff_one_of_standing Y hYS q hq V hVY
  obtain ⟨_,hP,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hPc : ContDiffOn ℝ 1 (Noba2018.Periodic.Wbar V) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=0) isOpen_Ioi).2
    refine ⟨fun x hx=>(hP x (mem_Ioi.mp hx).ne').differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (hV.2.2.1.mono Ioi_subset_Ici_self).congr (fun x hx=>(hP x (mem_Ioi.mp hx).ne').deriv)
  rw [KLP2012.Bridges.zeroThresholdValueGlobal X δ q p φ hδ hq W V hW hV hp hφ]
  exact ((contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ=>δ/φ) (Ioi 0)).mul hVC).add
    ((contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ=>-δ) (Ioi 0)).mul hPc)
