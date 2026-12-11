-- Prove2me | solution 1 for Mata2024.Bridges.regularLowerCandidateSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.933734+00:00
-- url     : https://prove2.me/submissions/3e2c0caf-8b18-433c-ab4d-c4a0b314321a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7f.hex_59.Thm_Mata2024_lemma3_3
import Theorems.hex_4a.hex_a9.Thm_Mata2024_Bridges_exitOccupationConstantDiscount
import Theorems.hex_d2.hex_bb.Thm_Mata2024_Bridges_exitOccupationCongrOnNonnegative
import Theorems.hex_58.hex_ce.Thm_Mata2024_Bridges_mataClineToNoba
import Theorems.hex_0d.hex_cb.Thm_Mata2024_Bridges_exitOccupationBoundedByConstant
import Theorems.hex_6a.hex_b6.Thm_Noba2021_Bridges_regularLowerExitRightLimits
import Theorems.hex_38.hex_00.Thm_Noba2021_Bridges_rightPrimitiveSlopeAtZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β C : ℝ) (hq : 0<q) (hr : 0<r) (hβ : 1<β) (hb : 0<b) (hC : 0≤C)
    (w : ℝ→ℝ) (hw : Payoff w (q+r) r β) (hm : Measurable (fun y => rightSlope w (max 0 y)))
    (hBound : ∀ y, ‖rightSlope w (max 0 y)‖≤C) (hDown : downRegular M)
    (d : ℝ→ℝ) (hd : Measurable d) (h₁ : Cline1 (fun x => barrierValue M q r β b x w) d) :
    Tendsto (fun x => (barrierValue M q r β b x w-barrierValue M q r β b 0 w)/x)
      (𝓝[>] (0:ℝ)) (𝓝 β) := by
  let α := q+r
  let f (x : ℝ) := barrierValue M q r β b x w
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have ha : 0<α := add_pos hq hr
  obtain ⟨hU,hD⟩ := Noba2021.Bridges.regularLowerExitRightLimits N α b ha hb hDown
  change Tendsto (phiUp M α b) _ _ at hU
  change Tendsto (phiDown M α b) _ _ at hD
  have hI : Ioo (0:ℝ) b ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with x hx hx'
    exact ⟨hx,hx'⟩
  let c (x : ℝ) := exitOccupation M α b x (fun _ => 1)
  have hc : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have H := (((tendsto_const_nhds (x := (1:ℝ))).sub hU).sub hD).div_const α
    simp only [sub_zero,sub_self,zero_div] at H
    refine H.congr' ?_
    filter_upwards [hI] with x hx
    have H := Mata2024.Bridges.exitOccupationConstantDiscount M α b x ha hx
    change phiDown M α b x=1-phiUp M α b x-α*c x at H
    apply (div_eq_iff ha.ne').mpr
    linarith
  let R (y : ℝ) := rightSlope w (max 0 y)
  let E (x : ℝ) := exitOccupation M α b x R
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hHi : Tendsto (fun x => C*c x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hc.const_mul C
    have hLo : Tendsto (fun x => -(C*c x)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero] using hHi.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
    · exact Eventually.of_forall (fun x =>
        (abs_le.mp (Mata2024.Bridges.exitOccupationBoundedByConstant M α b x C ha hC
          R hm hBound)).1)
    · exact Eventually.of_forall (fun x =>
        (abs_le.mp (Mata2024.Bridges.exitOccupationBoundedByConstant M α b x C ha hC
          R hm hBound)).2)
  have hlim : Tendsto d (𝓝[>] 0) (𝓝 β) := by
    have H := (hU.add (hD.const_mul β)).add (hE.const_mul r)
    simp only [mul_one,mul_zero,zero_add,add_zero] at H
    obtain ⟨_,_,_,hD',_⟩ := Mata2024.lemma3_3 P F M hM q r β hq hr hβ w hw b (Or.inl hb)
    refine H.congr' ?_
    filter_upwards [hI] with x hx
    have H := Mata2024.Bridges.exitOccupationCongrOnNonnegative M α b x hx.1.le
      R (rightSlope w) (fun y hy => by dsimp [R]; rw [max_eq_right (mem_Ici.mp hy)])
    change phiUp M α b x+β*phiDown M α b x+r*E x=d x
    rw [show E x=exitOccupation M α b x (rightSlope w) from H]
    exact (hD' x hx).1.deriv.symm.trans (h₁.2.2.1 x hx.1).deriv
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H := (Metric.tendsto_nhds.mp hlim) ε hε
  obtain ⟨S,hS,hOk⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp hS
  have Hδ : ∀ᶠ x in 𝓝[>] (0:ℝ), x<δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [Hδ,self_mem_nhdsWithin] with x hx hx₀
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope f d hx₀ h₁.1.continuousOn
    (fun z hz => h₁.2.2.1 z hz.1)
  have hyS : y∈S := hSub (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy.1]
    exact hy.2.trans hx)
  have H' := hOk ⟨hyS,hy.1⟩
  change dist (d y) β < ε at H'
  rw [hy',sub_zero] at H'
  exact H'
