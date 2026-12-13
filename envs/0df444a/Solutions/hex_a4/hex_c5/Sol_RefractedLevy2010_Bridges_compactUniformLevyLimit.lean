-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactUniformLevyLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:43:31.752776+00:00
-- url     : https://prove2.me/submissions/bd2b3c6d-3fb5-41e6-849d-b0f1fcb58617

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_39.hex_ff.Thm_RefractedLevy2010_Bridges_compactUniformCadlagLimit
import Theorems.hex_b8.hex_5b.Thm_RefractedLevy2010_Bridges_independentFiniteFamilyLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ)
    (hF : ∀ n,IsLevyProcess (F n) P)
    (hm : ∀ n t,AEMeasurable (F n t) P) (hG : ∀ t,AEMeasurable (G t) P)
    (h0 : G 0=fun _ => 0)
    (hU : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T)) :
    IsLevyProcess G P := by
  have hPt (t : ℝ≥0) : ∀ᵐ ω ∂P,Tendsto (fun n => F n t ω) atTop (𝓝 (G t ω)) :=
    hU.mono fun ω h => (h t).tendsto_at (by simp)
  refine ⟨h0,?_,?_,?_⟩
  · intro k t ht
    apply RefractedLevy2010.Bridges.independentFiniteFamilyLimit P
      (F := fun n i => increment (F n) (t i.castSucc) (t i.succ))
    · exact fun n i => (hm n _).sub (hm n _)
    · exact fun i => (hG _).sub (hG _)
    · exact fun n => (hF n).indep_increments k t ht
    · intro i
      filter_upwards [hPt (t i.succ),hPt (t i.castSucc)] with ω h₁ h₂
      exact h₁.sub h₂
  · intro s t
    let Y (n : ℕ) := increment (F n) s (s+t)
    let Z (n : ℕ) := increment (F n) 0 t
    let y := increment G s (s+t)
    let z := increment G 0 t
    have hy := (hG (s+t)).sub (hG s)
    have hz := (hG t).sub (hG 0)
    have hLY : TendstoInDistribution Y atTop y (fun _ => P) P := by
      refine tendstoInDistribution_of_ae_tendsto (fun n => (hm n (s+t)).sub (hm n s)) hy ?_
      filter_upwards [hPt (s+t),hPt s] with ω h₁ h₂
      exact h₁.sub h₂
    have hLZ : TendstoInDistribution Z atTop z (fun _ => P) P := by
      refine tendstoInDistribution_of_ae_tendsto (fun n => (hm n t).sub (hm n 0)) hz ?_
      filter_upwards [hPt t,hPt 0] with ω h₁ h₂
      exact h₁.sub h₂
    have hMatch : TendstoInDistribution Y atTop z (fun _ => P) P :=
      ⟨hLY.forall_aemeasurable,hz,hLZ.tendsto.congr fun n =>
        Subtype.ext ((hF n).stationary_increments s t).map_eq.symm⟩
    exact ⟨hy,hz,tendstoInDistribution_unique Y hLY hMatch⟩
  · have hF' : ∀ᵐ ω ∂P,∀ n,IsCadlag (fun t => F n t ω) :=
      ae_all_iff.mpr fun n => (hF n).cadlag_ae
    filter_upwards [hF',hU] with ω hf hu
    have H := RefractedLevy2010.Bridges.compactUniformCadlagLimit (fun n t => F n t ω) (fun t => G t ω)
      (fun n t => (hf n t).1) (fun n t _ => (hf n t).2) hu
    intro t
    refine ⟨H.1 t,?_⟩
    by_cases ht : 0<t
    · exact H.2 t ht
    · have H₀ : t=0 := le_antisymm (le_of_not_gt ht) bot_le
      subst t
      exact ⟨0,by simp⟩
