-- Prove2me | solution 1 for Mata2024.Bridges.bvBarrierLowerCashPureJumpFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:18.464822+00:00
-- url     : https://prove2.me/submissions/7d0830fd-b6d4-4944-8ad8-e73de4b0ad1d

import Theorems.hex_1c.hex_cf.Thm_Mata2024_Bridges_bvActualEffectiveDriftWithoutNonmonotone__1ccf27
import Theorems.hex_a5.hex_32.Thm_Noba2021_Bridges_negativeJumpMeasureDominatesDrop
import Theorems.hex_d9.hex_d8.Thm_Noba2021_Bridges_positiveBarrierActualCanonicalPaths
import Theorems.hex_c0.hex_9c.Thm_Noba2021_Bridges_runningLowerRegulatorAtomicBound
import Theorems.hex_76.hex_3f.Thm_Noba2021_Bridges_stieltjesLowerPureJumpOnCompact
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν)
    (hDrift : 0 ≤ M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν))
    (a x : ℝ) (ha : 0 ≤ a) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ S : Set ℝ, S.Countable ∧
      ((pathMeasure (fun t => (barrier M a x).R t ω)).restrict (Ioc 0 (T:ℝ))) Sᶜ=0 := by
  let π := barrier M a x
  let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
  let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
  have he : Eligible M a := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr ⟨h.symm,hBV⟩
    · exact Or.inl h
  have hh := (Noba2021.reflection_exists P F M a x he).1
  have hD := Mata2024.Bridges.bvActualEffectiveDriftWithoutNonmonotone M hBV hBig
  have H (ω : Ω) (ho : ∀ t : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) t => |J ω s|))
      (hs : ∀ t : ℝ≥0, M.X t ω=b*(t:ℝ)+∑' s : Ioc (0:ℝ≥0) t,J ω s) :
      ∃ D : Measure ℝ, IsFiniteMeasure D ∧ (∃ S : Set ℝ,S.Countable ∧ D Sᶜ=0) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ (T:ℝ) →
          M.X (Real.toNNReal s) ω-M.X (Real.toNNReal t) ω≤(D (Ioc s t)).toReal := by
    obtain ⟨D,hDf,hDS,hDrop⟩ :=
      Noba2021.Bridges.negativeJumpMeasureDominatesDrop (fun t => M.X t ω) (J ω) b hDrift T (ho T)
        (fun t _ => hs t)
    refine ⟨D,hDf,hDS,fun s t hs hst ht => ?_⟩
    have hh := hDrop (Real.toNNReal s) (Real.toNNReal t) (Real.toNNReal_mono hst)
      (by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ht)
    simpa only [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans hst)] using hh
  rcases ha.eq_or_lt with ha|ha
  · filter_upwards [hD,hh.1.2.2,hh.2] with ω hd ho hB
    obtain ⟨A,_,hA,hAM⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ ho.1 ho.2.2.1 ho.2.2.2.2.1
    obtain ⟨B,_,hB',hBM⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2
    obtain ⟨D,hDf,⟨S,hS,hDs⟩,hDrop⟩ := H ω hd.1 hd.2
    have hSing : B.measure ⟂ₘ A.measure := by rw [hBM,hAM]; exact hB.2.2.2.symm
    refine ⟨S,hS,?_⟩
    rw [← hBM]
    apply Noba2021.Bridges.stieltjesLowerPureJumpOnCompact A B D (T:ℝ) T.coe_nonneg hSing _ S hS hDs
    intro s t hs hst ht
    have hΔ := hDrop s t hs hst ht
    have Hs := hB.1 (Real.toNNReal s)
    have Ht := hB.1 (Real.toNNReal t)

    have eA (z : ℝ) (hz : 0 ≤ z) : A z=π.L (Real.toNNReal z) ω := by simpa [Real.coe_toNNReal _ hz] using hA (Real.toNNReal z)
    have eB (z : ℝ) (hz : 0 ≤ z) : B z=π.R (Real.toNNReal z) ω := by simpa [Real.coe_toNNReal _ hz] using hB' (Real.toNNReal z)
    rw [eA s hs,eA t (hs.trans hst),eB s hs,eB t (hs.trans hst)]
    change x+M.X (Real.toNNReal s) ω-π.L (Real.toNNReal s) ω+π.R (Real.toNNReal s) ω∈Icc 0 a at Hs
    change x+M.X (Real.toNNReal t) ω-π.L (Real.toNNReal t) ω+π.R (Real.toNNReal t) ω∈Icc 0 a at Ht
    linarith [Hs.1,Hs.2.trans_eq ha.symm,Ht.1,Ht.2.trans_eq ha.symm]
  · have hC := Noba2021.Bridges.positiveBarrierActualCanonicalPaths M a x ha
    filter_upwards [hD,hC,hh.1.2.2] with ω hd ⟨A,B,h0,hAB,_,hSing,hFP⟩ ho
    obtain ⟨C,hC0,hC',hCM⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2
    have hBC : B=C := by
      ext t
      by_cases h : t<0
      · rw [(h0 t h).2,hC0 t h]
      · have ht : 0 ≤ t := le_of_not_gt h
        have h₁ := (hAB (Real.toNNReal t)).2.trans (hC' (Real.toNNReal t)).symm
        simpa [Real.coe_toNNReal _ ht] using h₁
    obtain ⟨D,hDf,⟨S,hS,hDS⟩,hDrop⟩ := H ω hd.1 hd.2
    refine ⟨S,hS,?_⟩
    rw [← hCM,← hBC]
    apply Noba2021.Bridges.stieltjesLowerPureJumpOnCompact A B D (T:ℝ) T.coe_nonneg hSing.symm _ S hS hDS
    intro u v hu huv hv
    let Y (z : ℝ) := if z<0 then 0 else x+M.X (Real.toNNReal z) ω
    have Hbound (z : ℝ) : BddAbove (range (fun w : Iic z => max 0 (A w-Y w))) := by
      obtain ⟨c,hc⟩ := hFP.bG z
      exact ⟨c,fun w ⟨p,hp⟩ => hp ▸ hc p p.2⟩
    refine Noba2021.Bridges.runningLowerRegulatorAtomicBound Y A B hFP.hG Hbound A.mono D u v huv ?_
    intro z hz
    have hh := hDrop u z hu hz.1 (hz.2.trans hv)
    simp only [Y,if_neg hu.not_gt,if_neg (hu.trans hz.1).not_gt]
    linarith
