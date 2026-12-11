-- Prove2me | solution 1 for Mata2024.Bridges.coreRewardRegularityInterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:27.747684+00:00
-- url     : https://prove2.me/submissions/1c24a949-5394-47e1-87af-eaa1e6607675

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_01.hex_8f.Thm_Mata2024_Bridges_chapterEightCoreScaleBundle
import Theorems.hex_7d.hex_ec.Thm_Mata2024_Bridges_coreReflectedKernelSigns
import Theorems.hex_11.hex_3c.Thm_Mata2024_Bridges_coreSupremumReflectedOccupation
import Theorems.hex_25.hex_aa.Thm_Mata2024_Bridges_coreInfimumReflectedOccupation
import Theorems.hex_1a.hex_d1.Thm_Mata2024_Bridges_rawCoreRewardCompletionTransfer
import Theorems.hex_be.hex_da.Thm_Mata2024_Bridges_ch08ReflectedClocksCoordinate
import Theorems.hex_03.hex_ab.Thm_Mata2024_Bridges_ch08ReflectedJointMeasurable
import Theorems.hex_ac.hex_2c.Thm_Mata2024_Bridges_coreShapeDensityFromReflectedFormulas
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 AvramDividend.Classical Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0→Ω→ℝ) (hX : ∀ t,Measurable (X t))
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (L : SpectrallyNegativeLevy P.completion F) (hRisk : Noba2018.Periodic.RiskModel L)
    (hL : ∀ᵐ ω ∂P.completion, ∀ t,L.X t ω=X t ω) (hVar : ¬L.BoundedVariation)
    (b q C : ℝ) (hb : 0 < b) (hq : 0 < q) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) (dual : Bool)
    (G : ℝ×(ℝ≥0→ℝ)→ℝ) (hmG : Measurable G)
    (hG : ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < T then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0) :
    ∃ (g d : ℝ→ℝ), DensityOn g d (Ioc 0 b) ∧ ContinuousOn d (Ioc 0 b) ∧
      ContinuousWithinAt g (Iio b) b ∧
      ∀ x∈Ioo 0 b,g x=∫ ω,G (x,fun t => if dual then -X t ω else X t ω) ∂P := by
  letI : IsProbabilityMeasure P.completion := ⟨by change P univ=1; exact measure_univ⟩
  letI : F.IsRightContinuous := hRisk.2.1
  obtain ⟨D,ψ,W,hDX,hψ,hW,hData,hExit⟩ :=
    Mata2024.Bridges.chapterEightCoreScaleBundle (Ω := NullMeasurableSpace Ω P) P.completion F L hVar
  obtain ⟨hw,hWm,hWc,hW0,hWd,hWP⟩ := hData q hq
  have hw' := (hData (q+1) (by linarith)).1
  have hD (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (W q) t :=
    (hWd.differentiableOn_one t ht).differentiableAt (Ioi_mem_nhds ht)
  have hZa : Adapted F D.X := hDX.symm ▸ L.adapted
  have hz0 (ω : NullMeasurableSpace Ω P) : D.X 0 ω=0 := by rw [hDX,L.X_zero]
  have hCad (ω : NullMeasurableSpace Ω P) : IsCadlag (fun t => D.X t ω) := by
    rw [hDX]
    intro t
    by_cases h : 0 < t
    · obtain ⟨l,hl⟩ := L.leftLim ω t h
      exact ⟨L.rightCont ω t,l,hl⟩
    · have h0 : t=0 := le_antisymm (not_lt.mp h) bot_le
      subst t
      exact ⟨L.rightCont ω 0,0,by simp [Iio_bot]⟩
  have hZ : 0 < Zscale q (W q) b := by
    unfold Zscale
    have H : 0 ≤ (∫ y in (0:ℝ)..b,W q y) := intervalIntegral.integral_nonneg hb.le
       (fun w h => hw.2.1 w h.1)
    linarith [mul_nonneg hq.le H]
  have hDn (x : ℝ) (hx : x∈Ioo 0 b) :
      0 ≤ Zscale q (W q) x-Zscale q (W q) b*W q x/W q b := by
    rw [← hExit q x b hq.le hb hx.2.le]
    apply integral_nonneg
    intro ω
    change 0 ≤ (if _ then discountedAt q _ else (0:ℝ))
    split_ifs with h
    · unfold discountedAt
      split <;> first | exact le_rfl | exact (Real.exp_pos _).le
    · exact le_rfl
  let u (y : ℝ) := deriv (W q) y / deriv (W q) b
  let v (y : ℝ) := W q (b-y) / Zscale q (W q) b
  let k := if dual then ∫ y in Ioo (0:ℝ) b,v y*f (b-y) else ∫ y in Ioo (0:ℝ) b,u y*f (b-y)
  let A (x : ℝ) := if dual then k*Zscale q (W q) (b-x)-∫ y in Ioo 0 b,f (b-y)*W q ((b-x)-y)
    else k*W q x-∫ y in Ioo 0 b,f y*W q (x-y)
  obtain ⟨d,hDen,hC',hCt⟩ := Mata2024.Bridges.coreShapeDensityFromReflectedFormulas q b C k hb hC (W q)
    f hWc hWm hW0 hWd hf hB dual
  refine ⟨A,d,hDen,hC',hCt,?_⟩
  intro x hx
  obtain ⟨hS,hST,hI,hIT⟩ :=
    Mata2024.Bridges.ch08ReflectedJointMeasurable F D.X hZa hCad hz0 b x ⟨hx.1.le,hx.2.le⟩
  obtain ⟨heS,heI,hTS,hTI⟩ :=
    Mata2024.Bridges.ch08ReflectedClocksCoordinate D.X b x ⟨hx.1.le,hx.2.le⟩ hz0
  have HC := Mata2024.Bridges.rawCoreRewardCompletionTransfer P X hX F L hL b q x f dual G hmG hG
  cases dual
  · have hK (y : ℝ) (hy : y∈Ioo 0 b) := (Mata2024.Bridges.coreReflectedKernelSigns L hRisk hVar
      q b x y hq hx hy (W q) (W (q+1)) hw hw' hW0 hD hWP (hDn x hx) hZ).1
    have H := Mata2024.Bridges.coreSupremumReflectedOccupation P.completion D ψ W hψ hW
      q b x C hq hx hC hWc hWm (hW0 0 le_rfl) hD (hWP b hb).2 hK hS hST f hf hB
    change A x=_
    rw [HC]
    dsimp only [A,k,u,v]
    simp only [Bool.false_eq_true,if_false,if_true]
    rw [mul_comm (∫ y in Ioo (0:ℝ) b, _), ← H]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    simp only [Bool.false_eq_true,if_false]
    rw [← hDX]
    simp only [heS]
    exact agreeIte (by rw [← congrFun hTS ω]; rfl) _ _
  · have hx' : b-x∈Ioo 0 b := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    have hK (y : ℝ) (hy : y∈Ioo 0 b) := (Mata2024.Bridges.coreReflectedKernelSigns L hRisk hVar
      q b (b-x) y hq hx' hy (W q) (W (q+1)) hw hw' hW0 hD hWP (hDn (b-x) hx') hZ).2
    have H := Mata2024.Bridges.coreInfimumReflectedOccupation P.completion D ψ W hψ hW
      q b x C hq hx hC hWc hK hI hIT f hf hB
    change A x=_
    rw [HC]
    dsimp only [A,k,u,v]
    simp only [Bool.false_eq_true,if_false,if_true]
    rw [mul_comm (∫ y in Ioo (0:ℝ) b, _), ← H]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    simp only [if_true]
    rw [← hDX]
    simp only [heI]
    exact agreeIte (by rw [← congrFun hTI ω]; rfl) _ _
