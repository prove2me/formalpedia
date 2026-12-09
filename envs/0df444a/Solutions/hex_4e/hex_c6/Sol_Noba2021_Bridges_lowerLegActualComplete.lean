-- Prove2me | solution 1 for Noba2021.Bridges.lowerLegActualComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:07:55.491583+00:00
-- url     : https://prove2.me/submissions/ed7d46d5-60b7-4066-92a8-a5042ad0943d

import Theorems.hex_62.hex_3a.Thm_Noba2021_Bridges_upperLegActualComplete
import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y a) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=0)
    (hdriver : ∀ d : ℝ≥0, Y (s+d)=Y s+p d) :
    let P (t : ℝ≥0) := -p t
    let τ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup P t-P t) a ()
    (∀ T≥s, ((T-s).toNNReal:WithTop ℝ≥0)<τ →
      L T=L s) ∧
    (∀ d : ℝ≥0, τ=(d:WithTop ℝ≥0) →
      0<d ∧ Y (s+d)-L (s+d)+R (s+d)=a ∧ R (s+d)=leftLim R (s+d)) := by
  dsimp only
  let Z (x : ℝ) := a-Y x
  let P (x : ℝ≥0) := -p x
  have hP : IsCadlag P := by
    intro t; obtain ⟨l,hl⟩ := (hp t).2
    exact ⟨(hp t).1.neg,⟨-l,hl.neg⟩⟩
  have hP0 : P 0=0 := by simp [P,h0]
  have hZ : PathHyp Z a := by
    refine ⟨hY.pos,fun t => continuousWithinAt_const.sub (hY.rc t),?_,?_⟩
    · intro t
      obtain ⟨l,hl⟩ := hY.ll t
      exact ⟨a-l,tendsto_const_nhds.sub hl⟩
    · intro t ht
      obtain ⟨h₁,h₂⟩ := hY.neg t ht
      exact ⟨sub_nonneg.mpr h₂,sub_le_self _ h₁⟩
  have he (t : ℝ) : Z t-R t+L t=a-(Y t-L t+R t) := by unfold Z; ring
  have hb (t : ℝ) : Z t-R t+L t∈Icc 0 a := by
    rw [he]; exact ⟨sub_nonneg.mpr (hB t).2,sub_le_self _ (hB t).1⟩
  have hl : R.measure {t | Z t-R t+L t<a}=0 := by
    convert hR using 2
    ext t
    change Z t-R t+L t<a ↔ 0<Y t-L t+R t
    rw [he]; constructor <;> intro H <;> linarith
  have hr : L.measure {t | 0<Z t-R t+L t}=0 := by
    convert hL using 2
    ext t
    change 0<Z t-R t+L t ↔ Y t-L t+R t<a
    rw [he]; constructor <;> intro H <;> linarith
  have h₀ : Z s-R s+L s=a := by rw [he,hstart,sub_zero]
  have hz (d : ℝ≥0) : Z (s+d)=Z s+P d := by unfold Z P; rw [hdriver]; ring
  have H := Noba2021.Bridges.upperLegActualComplete Z P hP hP0 a s hs hZ R L hb hl hr h₀ hz
  refine ⟨H.1,fun d hd => ?_⟩
  obtain ⟨hD,hK,hR⟩ := H.2 d hd
  rw [he] at hK
  exact ⟨hD,by linarith,hR⟩
