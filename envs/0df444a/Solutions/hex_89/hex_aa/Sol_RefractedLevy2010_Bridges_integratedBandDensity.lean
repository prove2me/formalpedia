-- Prove2me | solution 1 for RefractedLevy2010.Bridges.integratedBandDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:53:06.911625+00:00
-- url     : https://prove2.me/submissions/c4017de4-090f-4cf2-84b7-d4f02463217d

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_32.hex_3f.Thm_RefractedLevy2010_Bridges_bandKernelSplitIntegral
import Theorems.hex_f2.hex_95.Thm_RefractedLevy2010_Bridges_integratedRefractedKernel

open MeasureTheory Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    Integrable (bandDensity W V δ b a x) volume ∧
    q * (∫ y, bandDensity W V δ b a x y) =
      w W V δ b x 0 / w W V δ b a 0 * (z W V q δ b a-1)-(z W V q δ b x-1) := by
  let K := fun u => kernel W V δ b u
  let r := w W V δ b x 0 / w W V δ b a 0
  have hXN : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H =>
    (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hI (u : ℝ) (hu : u ∈ Icc 0 a) : IntegrableOn (K u) (Icc 0 a) := by
    simpa only [univ_inter,K] using
      (Bridges.bandKernelSplitIntegral X hXN q δ b a hq hδ.1.le hb hba W V hW hV
        univ MeasurableSet.univ u hu).1
  have hEq : bandDensity W V δ b a x =
      (Icc 0 a).indicator (fun y => r*K a y-K x y) := by
    funext y
    by_cases hy : y ∈ Icc (0 : ℝ) a
    · simp [bandDensity,r,K,hy,hy.1,hy.2]
    · have H : ¬ (0 ≤ y ∧ y ≤ a) := hy
      simp [bandDensity,H,hy]
  have hI' : IntegrableOn (fun y => r*K a y-K x y) (Icc 0 a) :=
    ((hI a ⟨hx.trans hxa,le_rfl⟩).const_mul r).sub (hI x ⟨hx,hxa⟩)
  refine ⟨hEq ▸ (integrable_indicator_iff measurableSet_Icc).2 hI',?_⟩
  rw [hEq,integral_indicator measurableSet_Icc,
    integral_sub ((hI a ⟨hx.trans hxa,le_rfl⟩).const_mul r) (hI x ⟨hx,hxa⟩),integral_const_mul]
  change q*(r*(∫ y in Icc 0 a,kernel W V δ b a y)-(∫ y in Icc 0 a,kernel W V δ b x y)) = _
  rw [Bridges.integratedRefractedKernel X δ b q a a hδ hq (hx.trans hxa) le_rfl hb hba W V hW hV,
    Bridges.integratedRefractedKernel X δ b q a x hδ hq hx hxa hb hba W V hW hV]
  simp only [z,Z]
  ring
