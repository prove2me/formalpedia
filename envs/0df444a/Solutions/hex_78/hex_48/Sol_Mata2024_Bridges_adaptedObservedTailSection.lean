-- Prove2me | solution 1 for Mata2024.Bridges.adaptedObservedTailSection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:36.166177+00:00
-- url     : https://prove2.me/submissions/f6f927a0-f67f-4558-a749-2e52916e6828

import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_a3.hex_bf.Thm_Mata2024_Bridges_adaptedSequenceTimingLimit
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (T : ℝ≥0) (Y : ℝ≥0→ℝ) (m c : ℝ)
    (G : (t : ℝ≥0) → (Iic t→ℝ×E) → ℝ) (hmG : ∀ t, Measurable (G t)) :
    let O (s : ℝ≥0) (ω : Ω) := if s<T then (Y s,i)
      else (Y T+m+S.X (s-T) ω,S.H (s-T) ω)
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let u (n : ℕ) (t : ℝ≥0) := d n (C n (T+t))
    Adapted (S.Fmap j) (fun t ω => limUnder atTop (fun n => G (u n t) (fun s => O s.val ω))-c) := by
  dsimp only
  let O (s : ℝ≥0) (ω : Ω) := if s<T then (Y s,i) else (Y T+m+S.X (s-T) ω,S.H (s-T) ω)
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let u (n : ℕ) (t : ℝ≥0) := d n (C n (T+t))
  let v (n : ℕ) (t : ℝ≥0) := u n t-T
  let F := S.Fmap j
  have H := hS
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hF⟩ := H
  letI : F.IsRightContinuous := (hF j).2.2.1
  have hv (t : ℝ≥0) : Tendsto (fun n => v n t) atTop (𝓝 t) := by
    have H := (Mata2024.Bridges.strictDyadicApproximants).2 (T+t)
    have h := H.2.sub tendsto_const_nhds (b:=T)
    simpa only [v,u,add_tsub_cancel_left] using h
  have hm (n : ℕ) (t : ℝ≥0) :
      Measurable[F (v n t)] (fun ω => G (u n t) (fun s : Iic (u n t) => O s.val ω)) := by
    apply (hmG _).comp
    refine @measurable_pi_lambda Ω (Iic (u n t)) (fun _ => ℝ×E) (F (v n t))
      (fun _ => inferInstance) (fun ω (s : Iic (u n t)) => O s.val ω) ?_
    intro s
    by_cases h : s.val < T
    · simpa only [O,if_pos h] using (measurable_const (a:=(Y s.val,i)))
    · have hle : s.val-T ≤ v n t := tsub_le_tsub_right s.property _
      have hX := ((hF j).1 (s.val-T)).mono (F.mono hle) le_rfl
      have hH := ((hF j).2.1 (s.val-T)).mono (F.mono hle) le_rfl
      simpa only [O,if_neg h] using (hX.const_add (Y T+m)).prodMk hH
  have HM := Mata2024.Bridges.adaptedSequenceTimingLimit F
    (fun n t ω => G (u n t) (fun s => O s.val ω)) v hm hv
  intro t
  exact (HM t).sub_const c
