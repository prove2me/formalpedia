-- Prove2me | solution 1 for KLP2012.Bridges.strictRuinDeterministicRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:47.371057+00:00
-- url     : https://prove2.me/submissions/74ff5e66-9f47-4617-9b9b-0990f9e9b076

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (ω : Ω)
    (h : ∀ s : ℝ≥0,0<s → s≤t → b≤Y s ω) :
    lower Y b ω = (t:ℝ≥0∞)+lower (fun u η=>Y (t+u) η) b ω := by
  unfold lower
  apply le_antisymm
  · rw [ENNReal.add_iInf]
    apply le_iInf
    intro s
    rw [ENNReal.add_iInf]
    apply le_iInf
    rintro ⟨hs,hY⟩
    rw [←ENNReal.coe_add]
    exact (iInf_le _ (t+s)).trans (iInf_le _ ⟨hs.trans_le (le_add_left le_rfl),hY⟩)
  · apply le_iInf
    intro s
    apply le_iInf
    rintro ⟨hs0,hsY⟩
    have hts : t<s := lt_of_not_ge (fun hs=> (hsY.not_ge (h s hs0 hs)))
    have hu : 0<s-t := tsub_pos_of_lt hts
    have he : t+(s-t)=s := add_tsub_cancel_of_le hts.le
    have hY : Y (t+(s-t)) ω<b := by rw [he]; exact hsY
    have hm : (⨅ u : ℝ≥0, ⨅ (_ : 0<u ∧ Y (t+u) ω<b), (u:ℝ≥0∞))≤((s-t):ℝ≥0) :=
      (iInf_le _ (s-t)).trans (iInf_le _ ⟨hu,hY⟩)
    calc _ ≤ (t:ℝ≥0∞)+((s-t):ℝ≥0) := add_le_add (show (t:ℝ≥0∞)≤t from le_rfl) hm
      _ = _ := by rw [←ENNReal.coe_add,he]
