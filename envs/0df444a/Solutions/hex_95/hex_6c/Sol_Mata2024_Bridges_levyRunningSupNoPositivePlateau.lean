-- Prove2me | solution 1 for Mata2024.Bridges.levyRunningSupNoPositivePlateau
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:40:18.972794+00:00
-- url     : https://prove2.me/submissions/5a2747c8-d969-4a1e-b008-e7ca4df40912

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3a.hex_2f.Thm_Mata2024_Bridges_levyStationaryShiftTransformAtomless
import Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
import Theorems.hex_48.hex_bf.Thm_Mata2024_Bridges_runningSupSplitAtDelay
import Theorems.hex_6b.hex_13.Thm_Mata2024_Bridges_avoidingTailSupRulesOutPlateau
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hLevel : ∀ a : ℝ, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      P {ω | M.X s.toNNReal ω=a}=0)
    (c a : ℝ) (hc : c≠0) (ha : 0<a) :
    ∀ᵐ ω ∂P, ¬∃ u v : ℝ≥0,u<v ∧ ∀ t∈Ioo u v,
      LevyExtrema.SBA.runSup (fun t => c*M.X t ω) t=a := by
  obtain ⟨E,hmE,hE⟩ := Mata2024.Bridges.rawMeasurableDrawdownEvaluation
  let ψ (p : ℝ≥0→ℝ) (u : ℝ≥0) := c*p u
  have hmψ : Measurable ψ := measurable_pi_lambda _ (fun u =>
    measurable_const.mul (measurable_pi_apply u))
  have hψ (p : ℝ≥0→ℝ) (hp : IsCadlag p) : IsCadlag (ψ p) := by
    intro t
    obtain ⟨hr,l,hl⟩ := hp t
    exact ⟨continuousWithinAt_const.mul hr,c*l,tendsto_const_nhds.mul hl⟩
  let G (t : ℝ≥0) (p : ℝ≥0→ℝ) := E (ψ p,t)+ψ p t
  have hmG (t : ℝ≥0) : Measurable (G t) :=
    (hmE.comp (hmψ.prodMk measurable_const)).add (measurable_const.mul (measurable_pi_apply _))
  have HG (t : ℝ≥0) (p : ℝ≥0→ℝ) (hp : IsCadlag p) (h0 : p 0=0) :
      G t p = LevyExtrema.SBA.runSup (ψ p) t := by
    unfold G
    rw [hE (ψ p) (hψ p hp) (by simp [ψ,h0]),sub_add_cancel]
  let μ := volume.restrict (Ioi (0:ℝ))
  have hAll (r : ℚ) := Mata2024.Bridges.levyStationaryShiftTransformAtomless M μ hLevel
    (fun p => G ((r:ℝ).toNNReal) p / c) ((hmG _).div_const c) (a/c)
  have he := ae_all_iff.mpr hAll
  filter_upwards [he,M.levy.cadlag_ae] with ω ho hp
  let p (u : ℝ≥0) := M.X u ω
  let Q := ψ p
  let S := LevyExtrema.SBA.runSup Q
  have h0 : Q 0=0 := by simp [Q,ψ,p,congrFun M.levy.start_zero ω]
  have hQ : IsCadlag Q := hψ p hp
  have hS0 : S 0=0 := by
    change sSup (Q '' Icc 0 0) = 0
    rw [Icc_self,image_singleton,csSup_singleton,h0]
  have hSr := (Noba2021.Bridges.runningSupForCadlag Q hQ h0).2.2 0
  apply Mata2024.Bridges.avoidingTailSupRulesOutPlateau S hSr hS0 a ha
  intro r
  let v : ℝ≥0 := (r:ℝ).toNNReal
  filter_upwards [ho r] with s h
  intro hs hEq
  let u := s.toNNReal
  let q (j : ℝ≥0) := p (u+j)-p u
  have hq := Noba2021.Bridges.cadlagTimeShift p hp u
  have hShift : (fun t => Q (u+t)-Q u)=ψ q := by
    funext j
    simp only [Q,ψ,q]
    ring
  have H := Mata2024.Bridges.runningSupSplitAtDelay Q hQ u v
  change S (u+v)=max (S u) (Q u+LevyExtrema.SBA.runSup (fun t => Q (u+t)-Q u) v) at H
  rw [hShift,← HG v q hq.1 hq.2,hEq] at H
  have H' : Q u+G v q=a := by
    rcases le_total (Q u+G v q) (S u) with hh|hh
    · rw [max_eq_left hh] at H
      exact (hs.not_ge H.le).elim
    · rw [max_eq_right hh] at H
      exact H.symm
  apply h
  change p u+G v q/c=a/c
  have H'' : c*p u+G v q=a := H'
  apply (eq_div_iff hc).mpr
  rw [add_mul,div_mul_cancel₀ _ hc,mul_comm (p u) c,H'']
