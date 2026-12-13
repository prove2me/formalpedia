-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bandAtStableClocksFromStrongApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:16.754347+00:00
-- url     : https://prove2.me/submissions/c8e6645a-1903-4e02-8914-97b65084e61c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_6c.hex_d5.Thm_RefractedLevy2010_lemma12
import Theorems.hex_70.hex_16.Thm_RefractedLevy2010_lemma21
import Theorems.hex_82.hex_67.Thm_RefractedLevy2010_prop15
import Theorems.hex_0f.hex_2d.Thm_RefractedLevy2010_prop18
import Theorems.hex_c8.hex_54.Thm_RefractedLevy2010_cor22
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_11.hex_e4.Thm_RefractedLevy2010_Bridges_bandDensityStrongApproxConvergence
import Theorems.hex_b3.hex_ed.Thm_RefractedLevy2010_Bridges_killedDensityLimitFromIntervals
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (hUBV : ¬ X.BoundedVariation) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) [∀ n,(𝓕n n).IsRightContinuous]
    (hCn : ∀ n (A : Set Ω),P A=0 → MeasurableSet[𝓕n n 0] A)
    (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n)) (hA : StrongApprox X Xn δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n,IsSolution (Xn n) δ b x (Un n))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hClock : ∀ᵐ ω ∂P,Tendsto (fun n => min (lower (Un n) 0 ω) (upper (Un n) a ω)) atTop
      (𝓝 (min (lower U 0 ω) (upper U a ω)))) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ b a x) := by
  letI := X.isProbability
  obtain ⟨U',hreg,hlim⟩ := RefractedLevy2010.lemma12 X hcomplete δ hδ 𝓕n Xn hA b x Un hUn
  have hnA := RefractedLevy2010.lemma21 X hcomplete δ hδ hUBV 𝓕n Xn hA b x Un hUn U' hreg hlim
  have hSame := (RefractedLevy2010.prop15 X hcomplete δ hδ 𝓕n Xn hA b x Un hUn
    U' hreg hlim (hnA b)).2 U hU
  have hUlim : UniformOnCompacts P Un U := by
    intro T
    filter_upwards [hlim T,hSame] with ω hω hs
    intro ε hε
    obtain ⟨N,hN⟩ := hω ε hε
    exact ⟨N,fun n hn t ht => hs t ▸ hN n hn t ht⟩
  have hAtom := RefractedLevy2010.cor22 X hcomplete δ hδ b x U hU
  have H (n : ℕ) := RefractedLevy2010.scalePair (Xn n) δ (hA.1 n).2 q hq.le
  choose Wn Vn pn rn hWn hVn hpon hron hpos using H
  have hDen (n : ℕ) := RefractedLevy2010.prop18 (Xn n) (hCn n) δ (hA.1 n).2 (hA.1 n).1 b x
    (Un n) (hUn n) q hq.le (Wn n) (Vn n) (hWn n) (hVn n) a ha hx hxa hb hba
  have hm {𝒢 : Filtration ℝ≥0 mΩ} [𝒢.IsRightContinuous] (Y : ℝ≥0 → Ω → ℝ)
      (hy : Adapted 𝒢 Y) (hr : Regular Y) : Measurable (fun ω => min (lower Y 0 ω) (upper Y a ω)) := by
    have hs := (Bridges.refractedStrictPassageStoppingTimes 𝒢 Y hy hr 0).2.min
      (Bridges.refractedStrictPassageStoppingTimes 𝒢 Y hy hr a).1
    apply measurable_of_Iic
    intro t
    induction t using ENNReal.recTopCoe with
    | top => simp
    | coe t => exact (𝒢.le t) _ (hs t)
  obtain ⟨hConv,C,hC,hBound⟩ := Bridges.bandDensityStrongApproxConvergence X δ b a x q hδ hq hUBV
    𝓕n Xn hA ha hb hba hx hxa W V hW hV Wn Vn hWn hVn
  exact Bridges.killedDensityLimitFromIntervals P U Un hU.2.1 (fun n => (hUn n).2.1) hUlim hAtom
    _ _ (hm U hU.1 hU.2.1) (fun n => hm (Un n) (hUn n).1 (hUn n).2.1)
    hClock q hq _ _ hDen hConv (fun _ _ => ⟨C,hC,hBound.mono fun n h y _ => h y⟩)
