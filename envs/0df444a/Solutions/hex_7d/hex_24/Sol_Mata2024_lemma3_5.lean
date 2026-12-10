-- Prove2me | solution 1 for Mata2024.lemma3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:00:33.633729+00:00
-- url     : https://prove2.me/submissions/0f418623-6274-4941-83ee-a4b34cae38fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_7f.hex_59.Thm_Mata2024_lemma3_3
import Theorems.hex_5d.hex_b6.Thm_Mata2024_lemma3_4
import Theorems.hex_43.hex_a8.Thm_Mata2024_Bridges_mixedGExterior
import Theorems.hex_28.hex_32.Thm_Mata2024_Bridges_mixedGInteriorFormula
import Theorems.hex_4d.hex_30.Thm_Mata2024_Bridges_mixedGContinuousAtTop
import Theorems.hex_1c.hex_88.Thm_Mata2024_Bridges_joinDifferentiationAtUpper
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q)
    (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
    let b := candidate M (q+r) r β w
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w)
    Continuous f ∧ ContinuousOn (deriv f) (Ioi 0) ∧
    (∀ x < 0, HasDerivAt f β x) ∧
    (b = 0 → ∀ x > 0, HasDerivAt f 1 x) ∧
    (0 < b → ∃ p ∈ Icc (0 : ℝ) 1,
      mixedG M (q+r) r β b p w b = 1 ∧
      ∀ x ≠ 0, HasDerivAt f (mixedG M (q+r) r β b p w x) x) := by
  dsimp only
  let α := q+r
  let b := candidate M α r β w
  let f (x : ℝ) := barrierValue M q r β b x w
  have hα : 0 < α := add_pos hq hr
  have hβ' : 0 < β := zero_lt_one.trans hβ
  obtain ⟨_,hb,hEl,_,_,_,_⟩ := Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  obtain ⟨hC,hNeg,hExt,hInt,hCint⟩ := Mata2024.lemma3_3 P F M hM q r β hq hr hβ w hw b hEl
  have hZero : b=0 → ∀ x>0, HasDerivAt f 1 x := by
    intro he x hx
    apply hExt x
    rwa [he]
  have hPos (hb' : 0 < b) : ∃ p ∈ Icc (0:ℝ) 1,
      mixedG M α r β b p w b = 1 ∧ (∀ x ≠ 0, HasDerivAt f (mixedG M α r β b p w x) x) ∧
      ContinuousAt (mixedG M α r β b p w) b := by
    obtain ⟨p,hp,hTop⟩ := Mata2024.lemma3_4 P F M hM q r β hq hr hβ w hw hreg hb'
    let d := mixedG M α r β b p w
    have HD : ContinuousAt d b := Mata2024.Bridges.mixedGContinuousAtTop M hM α b r β p
      hα hr hβ' hb' w hw hp
    obtain ⟨hlo,hhi⟩ := Mata2024.Bridges.mixedGExterior M b α r β p hb'.le w
    have hl (x : ℝ) (hx : x∈Ioo 0 b) : HasDerivAt f (d x) x := by
      change HasDerivAt f (mixedG M α r β b p w x) x
      rw [Mata2024.Bridges.mixedGInteriorFormula M hM α b x r β p hα hr hβ' hx w hw hp hTop]
      exact (hInt x hx).1
    have hh (x : ℝ) (hx : x∈Ioi b) : HasDerivAt f (d x) x := by
      change HasDerivAt f (mixedG M α r β b p w x) x
      rw [hhi x hx.le,hTop]
      exact hExt x hx
    have H := Mata2024.Bridges.joinDifferentiationAtUpper f d b hb' hC hl hh HD
    refine ⟨p,hp,hTop,?_,HD⟩
    intro x hx
    rcases lt_or_gt_of_ne hx with hn|hc
    · change HasDerivAt f (mixedG M α r β b p w x) x
      rw [hlo x hn]
      exact hNeg x hn
    · rcases lt_trichotomy x b with h|rfl|h
      · exact hl x ⟨hc,h⟩
      · exact H
      · exact hh x h
  refine ⟨hC,?_,hNeg,hZero,?_⟩
  · rcases hb.eq_or_lt with he|hbp
    · have E : EqOn (deriv f) (fun _ => 1) (Ioi 0) :=
        fun x hx => (hZero he.symm x hx).deriv
      exact continuousOn_const.congr E
    · obtain ⟨p,hp,hTop,hd,hCtop⟩ := hPos hbp
      intro x hx
      rcases lt_trichotomy x b with h|rfl|h
      · exact ((hCint x ⟨hx,h⟩).continuousAt (Ioo_mem_nhds hx h)).continuousWithinAt
      · exact hCtop.continuousWithinAt.congr (fun y hy => (hd y (mem_Ioi.mp hy).ne').deriv)
          ((hd b hbp.ne').deriv)
      · have ht : ∀ᶠ y in 𝓝 x, deriv f y=1 := by
          filter_upwards [Ioi_mem_nhds h] with y hy using (hExt y hy).deriv
        exact (continuousAt_const.congr ((show (fun y => deriv f y) =ᶠ[𝓝 x] (fun _ => 1) from ht).symm)).continuousWithinAt
  · intro hb'
    obtain ⟨p,hp,hTop,hd,_⟩ := hPos hb'
    exact ⟨p,hp,hTop,hd⟩
