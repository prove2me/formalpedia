-- Prove2me | solution 1 for Noba2021.Bridges.zeroBandCumulativeSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:45:43.688799+00:00
-- url     : https://prove2.me/submissions/c7bb8b80-6e96-47c9-a655-147d28ead9e1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_b8.hex_52.Thm_Noba2021_Bridges_zeroBarrierCashTotalVariation
import Theorems.hex_1f.hex_22.Thm_Noba2021_Bridges_zeroPathExtendedVariation
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_65.hex_27.Thm_Noba2021_Bridges_variationBoundFromMonotonePair
import Theorems.hex_54.hex_f0.Thm_Noba2021_Bridges_twoCashLimitsOfVariationLower
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (x : ℝ) (hBV : BV M) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hT : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n => (barrier M (a n) x).L t ω) atTop (𝓝 ((barrier M 0 x).L t ω)) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω) atTop (𝓝 ((barrier M 0 x).R t ω)) ∧
      ∀ n, (barrier M (a n) x).L t ω ≤ (barrier M 0 x).L t ω ∧
        (barrier M (a n) x).R t ω ≤ (barrier M 0 x).R t ω := by
  let π := barrier M 0 x
  let ρ (n : ℕ) := barrier M (a n) x
  have hE : Eligible M 0 := Or.inr ⟨rfl,hBV⟩
  have hp := (Noba2021.reflection_exists P F M 0 x hE).1
  have hρ (n : ℕ) := (Noba2021.reflection_exists P F M (a n) x (Or.inl (ha n))).1
  have hπ₀ := Noba2021.Bridges.barrierTimeZeroClip M 0 x π hp
  have hρ₀ (n : ℕ) := Noba2021.Bridges.barrierTimeZeroClip M (a n) x (ρ n) (hρ n)
  have hc := Noba2021.Bridges.zeroBarrierCashTotalVariation M x hBV
  have hBVae := (Noba2021.Bridges.actualBoundedVariation P F M).mp hBV
  have hn := ae_all_iff.mpr fun n => (hρ n).1.2.2
  have hh := ae_all_iff.mpr fun n => (hρ n).2
  have hi := ae_all_iff.mpr hρ₀
  have hcomp := ae_all_iff.mpr fun n => Noba2021.barrier_perturbation P F M 0 (a n) x hE (ha n)
  filter_upwards [hπ₀,hc,hBVae,hn,hh,hi,hcomp] with ω hπ0 hsum hBVω ho hb h0 hω
  let Z : ℝ≥0 → ℝ := fun t => x+M.X t ω
  let Y : ℝ → ℝ := fun t => if t < 0 then 0 else Z t.toNNReal
  have hget (n : ℕ) :=
    Noba2021.Bridges.policyBarrierPathBundle Z (fun t => (ρ n).L t ω) (fun t => (ρ n).R t ω)
      (a n) (ha n).le (ho n).1 (ho n).2.1 (ho n).2.2.1 (ho n).2.2.2.1
      (ho n).2.2.2.2.1 (ho n).2.2.2.2.2 (hb n).1 (hb n).2.1 (hb n).2.2.1 (hb n).2.2.2
  choose L R hL0 hR0 hLR hband _ _ _ using hget
  have hdom (n : ℕ) (t : ℝ≥0) :
      0 ≤ (ρ n).L t ω ∧ (ρ n).L t ω ≤ π.L t ω ∧
        0 ≤ (ρ n).R t ω ∧ (ρ n).R t ω ≤ π.R t ω := by
    have hu := (hω n).1 (show (0:ℝ≥0) ≤ t from bot_le)
    have hv := (hω n).2.1 (show (0:ℝ≥0) ≤ t from bot_le)
    change π.L 0 ω-(ρ n).L 0 ω ≤ π.L t ω-(ρ n).L t ω at hu
    change π.R 0 ω-(ρ n).R 0 ω ≤ π.R t ω-(ρ n).R t ω at hv
    rw [hπ0.1,(h0 n).1,sub_zero] at hu
    rw [hπ0.2,(h0 n).2,sub_self] at hv
    have hn' : 0 ≤ max 0 x-max 0 (x-a n) :=
      sub_nonneg.mpr (max_le_max_left 0 (by linarith [ha n]))
    exact ⟨(ho n).2.2.1.trans ((ho n).1 bot_le),by linarith,
      (ho n).2.2.2.1.trans ((ho n).2.1 bot_le),by linarith⟩
  intro t
  let S := Icc (-1:ℝ) (t:ℝ)
  let Y' (n : ℕ) (u : ℝ) := L n u-R n u
  have hY' (u : ℝ) (_ : u ∈ S) : Tendsto (fun n => Y' n u) atTop (𝓝 (Y u)) := by
    have hl (n : ℕ) : Y u-a n ≤ Y' n u := by have H := (hband n u).2; dsimp [Y'] ; linarith
    have hr (n : ℕ) : Y' n u ≤ Y u := by have H := (hband n u).1; dsimp [Y']; linarith
    have ht : Tendsto (fun n => Y u-a n) atTop (𝓝 (Y u)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hT
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hl hr
  have hY : eVariationOn Y S = ENNReal.ofReal (π.L t ω+π.R t ω) := by
    have H := Noba2021.Bridges.zeroPathExtendedVariation (fun s => M.X s ω) x
      (congrFun M.levy.start_zero ω) hBVω t
    rw [hsum t]
    exact H
  have hV (n : ℕ) : eVariationOn (Y' n) S ≤ ENNReal.ofReal ((ρ n).L t ω+(ρ n).R t ω) := by
    have H := Noba2021.Bridges.variationBoundFromMonotonePair (Y' n) (L n) (R n) (-1) (t:ℝ)
      ((L n).mono.monotoneOn _) ((R n).mono.monotoneOn _) (fun _ _ => rfl)
    rw [hL0 n (-1) (by norm_num),hR0 n (-1) (by norm_num),sub_zero,sub_zero,
      (hLR n t).1,(hLR n t).2] at H
    exact H
  obtain ⟨hL,hR⟩ := Noba2021.Bridges.twoCashLimitsOfVariationLower Y Y' S
    (fun n => (ρ n).L t ω) (fun n => (ρ n).R t ω) (π.L t ω) (π.R t ω)
    hY' hY hV (fun n => ⟨(hdom n t).1,(hdom n t).2.1⟩)
    (fun n => ⟨(hdom n t).2.2.1,(hdom n t).2.2.2⟩)
  exact ⟨hL,hR,fun n => ⟨(hdom n t).2.1,(hdom n t).2.2.2⟩⟩
