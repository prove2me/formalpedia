-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperAtStableClocksFromStrongApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:59:41.407142+00:00
-- url     : https://prove2.me/submissions/d14ec15e-70fb-48fc-a61f-30f78f6076e2

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_6c.hex_d5.Thm_RefractedLevy2010_lemma12
import Theorems.hex_70.hex_16.Thm_RefractedLevy2010_lemma21
import Theorems.hex_82.hex_67.Thm_RefractedLevy2010_prop15
import Theorems.hex_f7.hex_53.Thm_RefractedLevy2010_Bridges_bvTwoSidedUpperExit
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_c3.hex_ad.Thm_RefractedLevy2010_Bridges_upperRatioStrongApproxConvergence
import Theorems.hex_3d.hex_86.Thm_RefractedLevy2010_Bridges_twoClockUpperPayoffLimit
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
    (hClock : ∀ᵐ ω ∂P,
      Tendsto (fun n => lower (Un n) 0 ω) atTop (𝓝 (lower U 0 ω)) ∧
      Tendsto (fun n => upper (Un n) a ω) atTop (𝓝 (upper U a ω))) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0/w W V δ b a 0 := by
  letI := X.isProbability
  have H (n : ℕ) := RefractedLevy2010.scalePair (Xn n) δ (hA.1 n).2 q hq.le
  choose Wn Vn pn rn hWn hVn hpon hron hpos using H
  have hEx (n : ℕ) := Bridges.bvTwoSidedUpperExit (Xn n) (hCn n) δ b q a x
    (hA.1 n).2 (hA.1 n).1 hq.le ha hx hxa hb hba (Wn n) (Vn n) (hWn n) (hVn n) (Un n) (hUn n)
  have hMeas {𝒢 : Filtration ℝ≥0 mΩ} [𝒢.IsRightContinuous]
      (Y : ℝ≥0 → Ω → ℝ) (hy : Adapted 𝒢 Y) (hr : Regular Y) (r : ℝ) :
      Measurable (upper Y r) ∧ Measurable (lower Y r) := by
    obtain ⟨h₁,h₂⟩ := Bridges.refractedStrictPassageStoppingTimes 𝒢 Y hy hr r
    have H (T : Ω → ℝ≥0∞) (h : IsStoppingTime 𝒢 (fun ω => (T ω : WithTop ℝ≥0))) :
        Measurable T := by
      apply measurable_of_Iic
      intro t
      induction t using ENNReal.recTopCoe with
      | top => simp
      | coe t => exact (𝒢.le t) _ (h t)
    exact ⟨H _ h₁,H _ h₂⟩
  have hT : ∀ᵐ ω ∂P, upper U a ω=lower U 0 ω → upper U a ω=⊤ := by
    filter_upwards [hU.2.2] with ω hw he
    have hInit : U 0 ω=x := by simpa only [X.X_zero,NNReal.coe_zero,add_zero,
      intervalIntegral.integral_same,mul_zero,sub_zero] using hw 0
    exact Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) a 0
      (hInit.symm ▸ hx) (hInit.symm ▸ hxa) ha he.symm
  have hO := Bridges.twoClockUpperPayoffLimit P q hq (upper U a) (lower U 0)
    (fun n => upper (Un n) a) (fun n => lower (Un n) 0)
    (hMeas U hU.1 hU.2.1 a).1 (hMeas U hU.1 hU.2.1 0).2
    (fun n => (hMeas (Un n) (hUn n).1 (hUn n).2.1 a).1)
    (fun n => (hMeas (Un n) (hUn n).1 (hUn n).2.1 0).2)
    (hClock.mono fun _ h => h.2) (hClock.mono fun _ h => h.1) hT
  simp_rw [hEx] at hO
  exact tendsto_nhds_unique hO (Bridges.upperRatioStrongApproxConvergence X δ b a x q hδ hq hUBV
    𝓕n Xn hA ha hb hba hx hxa W V hW hV Wn Vn hWn hVn)
