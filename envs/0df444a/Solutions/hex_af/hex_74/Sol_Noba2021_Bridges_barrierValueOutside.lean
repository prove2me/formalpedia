-- Prove2me | solution 1 for Noba2021.Bridges.barrierValueOutside
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:04.738846+00:00
-- url     : https://prove2.me/submissions/67589a58-323a-4ed6-bd37-558f7a74ac1a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e2.hex_1c.Thm_Noba2021_Bridges_barrierCashShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q a β : ℝ) (ha : Eligible M a)
    (hF : ∀ x ∈ Icc 0 a,
      dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤) :
    (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
      (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) := by
  have ha0 : 0 ≤ a := ha.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)
  constructor
  · intro x hx
    obtain ⟨hl,hr⟩ := Noba2021.Bridges.barrierCashShift M a x a (x-a) 0 q ha
      ⟨ha0,le_rfl⟩ (sub_nonneg.mpr hx) le_rfl (by ring)
      (fun _ => rfl) (fun hh => (lt_irrefl _ hh).elim) (.inr rfl)
    unfold v VL VR
    rw [hl,hr,ENNReal.ofReal_zero,add_zero,
      ENNReal.toReal_add (hF a ⟨ha0,le_rfl⟩).1.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hx)]
    ring
  · intro x hx
    obtain ⟨hl,hr⟩ := Noba2021.Bridges.barrierCashShift M a x 0 0 (-x) q ha
      ⟨le_rfl,ha0⟩ le_rfl (neg_nonneg.mpr hx) (by ring)
      (fun hh => (lt_irrefl _ hh).elim) (fun _ => rfl) (.inl rfl)
    unfold v VL VR
    rw [hl,hr,ENNReal.ofReal_zero,add_zero,
      ENNReal.toReal_add (hF 0 ⟨le_rfl,ha0⟩).2.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hx)]
    ring
