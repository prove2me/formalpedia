-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bandLawsFromPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:28.415403+00:00
-- url     : https://prove2.me/submissions/017a621a-677e-406e-a0c1-5ff4656b04c4

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c6.hex_e6.Thm_RefractedLevy2010_Bridges_boundedBandOccupationFunctional
import Theorems.hex_0b.hex_c1.Thm_RefractedLevy2010_Bridges_upperExitPathFunctional

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

private theorem exitReadback {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (hU : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (q a l : ℝ) (F : ℝ × (ℝ≥0 → ℝ) → ℝ)
    (hFval : ∀ x f, (∀ t, ContinuousWithinAt f (Ici t) t) →
      let V : ℝ≥0 → Unit → ℝ := fun t _ => x+f t
      F (x,f) = if upper V a () < lower V l () then Real.exp (-q*(upper V a ()).toReal) else 0) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U l ω} =
      ∫ ω,F (0,fun t => U t ω) ∂P := by
  unfold exitValue
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hh := hFval 0 (fun t => U t ω) (hU ω)
  have hx : (upper (fun t (_ : Unit) => (0 : ℝ)+U t ω) a ()) = upper U a ω := by simp [upper]
  have hy : (lower (fun t (_ : Unit) => (0 : ℝ)+U t ω) l ()) = lower U l ω := by simp [lower]
  dsimp only at hh
  rw [hx,hy] at hh
  by_cases h : upper U a ω < lower U l ω
  · have hFin : upper U a ω < ⊤ := h.trans_le le_top
    simpa only [mem_setOf_eq,if_pos h, hFin, and_true] using hh.symm
  · have hcond : ¬ (upper U a ω < lower U l ω ∧ upper U a ω < ⊤) := fun H => h H.1
    simpa only [mem_setOf_eq,if_neg h,if_neg hcond] using hh.symm

private theorem occReadback {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (hU : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (q a l : ℝ) (B : Set ℝ) (H : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hH : ∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) →
      let V : ℝ≥0 → Unit → ℝ := fun t _ => f t
      let K := min (lower V l ()) (upper V a ())
      (∫⁻ t in Ioi (0:ℝ), if f t.toNNReal ∈ B ∧ ENNReal.ofReal t < K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) = H f) :
    occupation P U q (fun ω => min (lower U l ω) (upper U a ω)) B =
      ∫⁻ ω,H (fun t => U t ω) ∂P := by
  unfold occupation
  apply lintegral_congr
  intro ω
  have HH := hH (fun t => U t ω) (hU ω)
  dsimp only at HH
  have hm : min (lower (fun t (_ : Unit) => U t ω) l ()) (upper (fun t (_ : Unit) => U t ω) a ()) =
      min (lower U l ω) (upper U a ω) := rfl
  rw [hm] at HH
  exact HH

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (U : ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω' → ℝ)
    (hU : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hV : ∀ ω t, ContinuousWithinAt (fun s => V s ω) (Ici t) t)
    (hEq : IdentDistrib (fun ω t => U t ω) (fun ω t => V t ω) P Q)
    (q a l : ℝ) (hq : 0 ≤ q) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U l ω} =
      exitValue Q q (upper V a) {ω | upper V a ω < lower V l ω} ∧
    (0 < q → ∀ B : Set ℝ, MeasurableSet B →
      occupation P U q (fun ω => min (lower U l ω) (upper U a ω)) B =
        occupation Q V q (fun ω => min (lower V l ω) (upper V a ω)) B) := by
  constructor
  · obtain ⟨F,hF,_,hFval⟩ := Bridges.upperExitPathFunctional q a l hq
    let G (f : ℝ≥0 → ℝ) := F (0,f)
    have hG : Measurable G := hF.comp (measurable_const.prodMk measurable_id)
    rw [exitReadback P U hU q a l F hFval,exitReadback Q V hV q a l F hFval]
    exact (hEq.comp hG).integral_eq
  · intro hq' B hB
    obtain ⟨C,G,hC,hG,_,hGval⟩ := Bridges.boundedBandOccupationFunctional q a l hq' B hB
    let H (f : ℝ≥0 → ℝ) := ENNReal.ofReal (C*G f)
    have hH : Measurable H := (hG.const_mul C).ennreal_ofReal
    rw [occReadback P U hU q a l B H hGval,occReadback Q V hV q a l B H hGval]
    exact (hEq.comp hH).lintegral_eq
