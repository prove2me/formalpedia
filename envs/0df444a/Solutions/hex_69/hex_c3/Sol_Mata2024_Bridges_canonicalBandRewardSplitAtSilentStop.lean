-- Prove2me | solution 1 for Mata2024.Bridges.canonicalBandRewardSplitAtSilentStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:46:12.053862+00:00
-- url     : https://prove2.me/submissions/ec0ec62c-c6f1-48da-a19f-06842f408879

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Theorems.hex_8c.hex_74.Thm_Noba2021_Bridges_barrierRestartBeforeCash
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_d9.hex_aa.Thm_Mata2024_Bridges_canonicalBandReservePathMeasurable
import Theorems.hex_0d.hex_a7.Thm_Mata2024_Bridges_upperPathRealOccupationCut
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b α C x : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (p : ℝ≥0→ℝ) (hp : IsCadlag p) (s : ℝ≥0)
    (hBefore : ∀ t < s, x+p t∈Icc 0 b)
    (f : ℝ→ℝ) (hfm : Measurable f) (hf : ∀ y∈Icc 0 b, ‖f y‖≤C) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let Z (t : ℝ) := if t<0 then 0 else (x+p s)+(p (s+t.toNNReal)-p s)
    (∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t)) =
      (∫ t in Ici (0:ℝ),if (t.toNNReal:ℝ≥0∞)<(s:ℝ≥0∞) then Real.exp (-α*t)*f (x+p t.toNNReal) else 0)+
      Real.exp (-α*(s:ℝ))*(∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Z t-Lst Z b t+Rst Z b t)) := by
  dsimp only
  let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
  let Z (t : ℝ) := if t<0 then 0 else (x+p s)+(p (s+t.toNNReal)-p s)
  let A (t : ℝ≥0) := Y t-Lst Y b t+Rst Y b t
  let B (t : ℝ≥0) := Z t-Lst Z b t+Rst Z b t
  have hy : PathHyp Y b := Noba2021.Bridges.initialAtomPathHyp p hp x b hb
  have hps := (Noba2021.Bridges.cadlagTimeShift p hp s).1
  have hz : PathHyp Z b := Noba2021.Bridges.initialAtomPathHyp _ hps (x+p s) b hb
  have he (t : ℝ) : Z t = if t<0 then 0 else Y ((s:ℝ)+t) := by
    by_cases h : t<0
    · simp [Z,h]
    · have h' : 0≤t := le_of_not_gt h
      have hh : 0≤(s:ℝ)+t := add_nonneg s.coe_nonneg h'
      have hN : ((s:ℝ)+t).toNNReal = s+t.toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add,Real.coe_toNNReal _ hh,Real.coe_toNNReal _ h']
      simp only [Z,h,Y,if_false,if_neg hh.not_gt,hN]
      ring
  obtain ⟨hB,L,R,hL,hR,hLC,hRC⟩ := Noba2021.Bridges.positiveWidthReflectionPath Y b hy
  have hL0 (t : ℝ) (ht : t<0) : L t=0 := by
    rw [show L t=Lst Y b t from congrFun hL t]
    exact (Noba2021.Bridges.negativeTimeRegulatorZero Y b hy.neg t ht).1
  have hR0 (t : ℝ) (ht : t<0) : R t=0 := by
    rw [show R t=Rst Y b t from congrFun hR t]
    exact (Noba2021.Bridges.negativeTimeRegulatorZero Y b hy.neg t ht).2
  have hBR (t : ℝ) : Y t-L t+R t∈Icc 0 b := by
    simpa only [hL,hR] using hB t
  have hb4 (t : ℝ) (ht : t<(s:ℝ)) : Y t∈Icc 0 b := by
    by_cases h : t<0
    · rw [show Y t=0 from if_pos h]
      exact ⟨le_rfl,hb.le⟩
    · rw [show Y t=x+p t.toNNReal from if_neg h]
      apply hBefore
      exact_mod_cast (show (t.toNNReal:ℝ)<(s:ℝ) by simpa [Real.coe_toNNReal _ (not_lt.mp h)] using ht)
  have hLZ : L.measure {t | Y t-L t+R t < b}=0 := by simpa only [hL,hR] using hLC
  have hRZ : R.measure {t | 0 < Y t-L t+R t}=0 := by simpa only [hL,hR] using hRC
  have no := (Noba2021.Bridges.reflectionFirstExitClip Y b s hy L R
    hL0 hR0 hBR hLZ hRZ hb4).1
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hPm : Measurable p := by
    have H : Measurable (fun t => E (p,t)) :=
      hmE.comp (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ≥0 => (p,t)))
    exact funext (hE p (fun t => (hp t).1)) ▸ H
  have hmY : Measurable Y :=
    Measurable.ite measurableSet_Iio measurable_const (measurable_const.add (hPm.comp measurable_real_toNNReal))
  have hs := Noba2021.Bridges.barrierRestartBeforeCash Y s b L R
    (fun t ht => (no t ht).1) (fun t ht => (no t ht).2) hBR hLZ hRZ hmY Z he hz
  have ha (t : ℝ≥0) (ht : t<s) : A t=x+p t := by
    have h := no (t:ℝ) (by exact_mod_cast ht)
    simp only [hL,hR] at h
    simp only [A,Y,if_neg (not_lt.mpr t.coe_nonneg),Real.toNNReal_coe,h.1,h.2,sub_zero,add_zero]
  have hb' (t : ℝ≥0) : A (s+t)=B t := by
    have h := hs t
    simp only [hL,hR] at h
    have e := he (t:ℝ)
    simp only [if_neg (not_lt.mpr t.coe_nonneg)] at e
    simp only [A,B,NNReal.coe_add,h.1,h.2,e]
  obtain ⟨hmA,hBA⟩ := Mata2024.Bridges.canonicalBandReservePathMeasurable b x hb p hp
  obtain ⟨hmB,hBB⟩ := Mata2024.Bridges.canonicalBandReservePathMeasurable b (x+p s) hb _ hps
  have H := Mata2024.Bridges.upperPathRealOccupationCut α s ⊤
    (fun t => f (A t)) (fun t => f (x+p t)) (fun t => f (B t))
    (fun t ht => congrArg f (ha t ht)) (fun t => congrArg f (hb' t))
    (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _ (hfm.comp hmA)
      (fun t => hf _ (hBA t)) ((s:ℝ≥0∞)+⊤)).1
    (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _ (hfm.comp hmB)
      (fun t => hf _ (hBB t)) ⊤).1
  simp only [add_top,ENNReal.coe_lt_top,if_true] at H
  have eqY : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), A t.toNNReal=Y t-Lst Y b t+Rst Y b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simp only [A,Real.coe_toNNReal _ ht]
  have eqZ : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), B t.toNNReal=Z t-Lst Z b t+Rst Z b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simp only [B,Real.coe_toNNReal _ ht]
  have EY : (∫ t in Ici (0:ℝ), Real.exp (-α*t)*f (A t.toNNReal)) =
      ∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t) :=
    integral_congr_ae (eqY.mono (fun t h => by dsimp only; rw [h]))
  have EZ : (∫ t in Ici (0:ℝ), Real.exp (-α*t)*f (B t.toNNReal)) =
      ∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Z t-Lst Z b t+Rst Z b t) :=
    integral_congr_ae (eqZ.mono (fun t h => by dsimp only; rw [h]))
  rwa [EY,EZ] at H
