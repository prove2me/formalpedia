-- Prove2me | solution 1 for Noba2018.Periodic.lemma5_3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:09:24.175601+00:00
-- url     : https://prove2.me/submissions/a064309f-df79-4ee4-afbc-036b5e478eef

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_22.hex_b0.Thm_Noba2018_Periodic_lemma5_2
import Theorems.hex_7f.hex_bd.Thm_Noba2018_Periodic_Bridges_actualScaleHarmonicNoStanding
import Theorems.hex_ea.hex_44.Thm_Noba2018_Periodic_Bridges_zeroBarrierProfileGenerator
import Theorems.hex_ce.hex_87.Thm_Noba2018_Periodic_Bridges_centeredScaleConvolutionGenerator
import Theorems.hex_5d.hex_93.Thm_Noba2018_Periodic_Bridges_shiftedDoubleScaleGenerator
import Theorems.hex_26.hex_35.Thm_Noba2018_Periodic_Bridges_periodicProfileGeneratorAssembly
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_28.hex_38.Thm_Noba2018_Periodic_Bridges_scaleDoubleZeroJets
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_5c.hex_74.Thm_Noba2018_Periodic_wbarNonpositive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    let f := profile L q r W V b
    ∀ x > 0, discountedGenerator L q f x =
      if x ≤ b then 0 else -r*(x-b+f b-f x) := by
  dsimp only
  let b := candidate L q r W
  have hb : 0 ≤ b := (proposition4_1 L hL q r hq hr W V hW hV hcm).1
  obtain ⟨_,_,hWC,hVC,_,_,_,_,_⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  have hW2 : ContDiffOn ℝ 2 W (Ioi 0) := hWC.of_le (by simp)
  have hV2 : ContDiffOn ℝ 2 V (Ioi 0) := hVC.of_le (by simp)
  have hV1 : ContDiffOn ℝ 1 V (Ioi 0) := hV2.of_le (by norm_num)
  have hd : 0 < q+r := add_pos hq hr
  have hν : L.ν ≪ volume := by
    obtain ⟨f,hf,_⟩ := hcm
    rw [hf.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hWh := Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding L hL q hq W hW hν hW2
  obtain ⟨hBC,hBD,hD⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hDZ := (Noba2018.Periodic.Bridges.scaleDoubleZeroJets V
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).1
  have hConv := (resolvent L hL q r hq hr W V hW hV).1
  change ∀ x > 0, discountedGenerator L q (profile L q r W V b) x =
    if x ≤ b then 0 else -r*(x-b+profile L q r W V b b-profile L q r W V b x)
  rcases hb.lt_or_eq with hb | hb
  · let H (z : ℝ) := Noba2018.Periodic.convolution W V b z-W b*Wbar V (z-b)
    let D (z : ℝ) := Wdouble V (z-b)
    have hH (x : ℝ) := Noba2018.Periodic.Bridges.centeredScaleConvolutionGenerator L hL (q+r) hd W V
      hV hV1 hW2 hW.2.2.2.1 b x hb
    have hDX (x : ℝ) := Noba2018.Periodic.Bridges.shiftedDoubleScaleGenerator L hL (q+r) hd V hV b x
    have hDiffW (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ 2 W x := hW2.contDiffAt (Ioi_mem_nhds hx)
    apply Noba2018.Periodic.Bridges.periodicProfileGeneratorAssembly L q r b W V
    · exact fun x hx => ⟨(hWh x hx).1,(hH x).1,(hDX x).1⟩
    · exact fun x hx => ⟨(hDiffW x hx).differentiableAt (by norm_num),
        (hH x).2.2.1 x,(hDX x).2.2.1 x⟩
    · by_cases h : L.σ = 0
      · exact Or.inl h
      · have hp : 0 < L.σ := lt_of_le_of_ne L.σ_nonneg (Ne.symm h)
        exact Or.inr fun x hx => ⟨((hDiffW x hx).derivWithin (m := 1) (by decide)).differentiableAt (by norm_num),
          (hH x).2.2.2 hp x,(hDX x).2.2.2 hp x⟩
    · exact fun x hx => (hWh x hx).2
    · exact fun x _ => (hH x).2.1
    · exact fun x _ => (hDX x).2.1
    · intro x hx
      have h := sub_nonpos.mpr hx
      exact ⟨by simp [H,Noba2018.Periodic.convolution,hx,wbarNonpositive V hV.1 _ h],hDZ _ h⟩
  · have hb0 : b = 0 := hb.symm
    rw [hb0]
    intro x hx
    simp only [if_neg (not_le_of_gt hx),sub_zero]
    have hB1 : ContDiffOn ℝ 1 (Wbar V) (Ioi 0) := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
      · exact fun t ht => (hBD t (show 0 < t from ht).ne').differentiableAt.differentiableWithinAt
      · exact (contDiffOn_zero.2 (hV.2.2.1.mono Ioi_subset_Ici_self)).congr
          (fun t ht => (hBD t (show 0 < t from ht).ne').deriv)
    have hB2 : ContDiffOn ℝ 2 (Wbar V) (Ioi 0) := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
      · exact fun t ht => (hBD t (show 0 < t from ht).ne').differentiableAt.differentiableWithinAt
      · exact hV1.congr (fun t ht => (hBD t (show 0 < t from ht).ne').deriv)
    have hD2 : ContDiffOn ℝ 2 (Wdouble V) (Ioi 0) := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
      · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
      · exact hB1.congr (fun t _ => (hD t).deriv)
    have hBi := Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness L (Wbar V)
      (fun t ht => wbarNonpositive V hV.1 t ht.le) hBC.continuousOn
      ⟨fun _ => hB1,fun _ => hB2⟩ x hx
    have hDi := Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness L (Wdouble V)
      (fun t ht => hDZ t ht.le) (fun t _ => (hD t).continuousAt.continuousWithinAt)
      ⟨fun _ => hD2.of_le (by norm_num),fun _ => hD2⟩ x hx
    have hVi := (Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding L hL (q+r) hd V hV hν hV2 x hx).1
    exact Noba2018.Periodic.Bridges.zeroBarrierProfileGenerator L q r W V hV.1 hConv x hx
      ⟨hVi,hBi,hDi⟩ ⟨hV2.contDiffAt (Ioi_mem_nhds hx),hB2.contDiffAt (Ioi_mem_nhds hx),
        hD2.contDiffAt (Ioi_mem_nhds hx)⟩ (lemma5_2 L hL q r hq hr W V hW hV hcm x hx)
