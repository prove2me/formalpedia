-- Prove2me | solution 1 for Noba2021.Bridges.upperLegOppositeContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:53:30.146655+00:00
-- url     : https://prove2.me/submissions/9b1adfd9-640e-49a3-9297-2bcf6652fb91

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_8d.hex_8b.Thm_Noba2021_Bridges_runningSupUnchangedAtDrawdown
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (d : ℝ≥0) (hd : 0 < d) (ha : 0 < a) (L R : StieltjesFunction ℝ)
    (hband : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=a)
    (hdriver : Y (s+d)=Y s+p d)
    (hpath : ∀ t ∈ Ico s (s+d),
      L t=L s+LevyExtrema.SBA.runSup p (t-s).toNNReal ∧ R t=R s)
    (hdown : a ≤ LevyExtrema.SBA.runSup p d-p d) :
    Y (s+d)-L (s+d)+R (s+d)=0 ∧ L (s+d)=leftLim L (s+d) := by
  let S := LevyExtrema.SBA.runSup p
  let T := s+(d:ℝ)
  let u (t : ℝ) := (t-s).toNNReal
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : s < T := by dsimp [T]; linarith
  have hu : u T=d := by unfold u T; rw [add_sub_cancel_left,Real.toNNReal_coe]
  have hLt : Tendsto u (𝓝[<]T) (𝓝[<]d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous u := continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
      simpa only [hu] using (hcont.tendsto T).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (t-s).toNNReal < d
      have hh := (Real.toNNReal_lt_toNNReal_iff hd').mpr
        (show t-s < (d:ℝ) from by
          change t < s+(d:ℝ) at ht
          linarith)
      simpa only [Real.toNNReal_coe] using hh
  have H := Noba2021.Bridges.runningSupForCadlag p hp h0
  letI : (𝓝[<] d).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hd⟩
  have hS : Tendsto S (𝓝[<]d) (𝓝 (S d)) := by
    have H' := H.1.tendsto_leftLim d
    rwa [Noba2021.Bridges.runningSupUnchangedAtDrawdown p hp h0 d hd (by linarith)] at H'
  have hLT : leftLim L T=L s+S d := by
    apply tendsto_nhds_unique (L.mono.tendsto_leftLim T)
    refine ((hS.comp hLt).const_add (L s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with t ht ht'
    exact (hpath t ⟨ht'.le,ht⟩).1.symm
  have hRT : leftLim R T=R s := by
    apply tendsto_nhds_unique (R.mono.tendsto_leftLim T)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with t ht ht'
    exact (hpath t ⟨ht'.le,ht⟩).2.symm
  have hz : Y T-leftLim L T+leftLim R T ≤ 0 := by
    rw [hLT,hRT]
    change Y T-(L s+S d)+R s ≤ 0
    rw [show Y T=Y s+p d from hdriver]
    linarith
  obtain ⟨hu₁,_,hu₂⟩ := Noba2021.Bridges.stieltjesPostJumpClip Y L R a T ha hband hL hR
  change L T-leftLim L T=max 0 (Y T-leftLim L T+leftLim R T-a) at hu₁
  change Y T-L T+R T=min a (max 0 (Y T-leftLim L T+leftLim R T)) at hu₂
  rw [max_eq_left (show Y T-leftLim L T+leftLim R T-a≤0 by linarith)] at hu₁
  rw [max_eq_left hz,min_eq_right ha.le] at hu₂
  exact ⟨hu₂,sub_eq_zero.mp hu₁⟩
