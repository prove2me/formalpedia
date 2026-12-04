-- Prove2me | solution 1 for TradeAgentNV.equations_34_35
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:57:14.763797+00:00
-- url     : https://prove2.me/submissions/6ed21b7f-6922-4002-b234-c0efc2c86ec8

import Mathlib
import Definitions.hex_d6.hex_49.Def_TradeAgentNV_winProb
import Definitions.hex_ec.hex_bf.Def_TradeAgentNV_expProfit
import Definitions.hex_48.hex_17.Def_TradeAgentNV_expBenefit
import Definitions.hex_91.hex_9e.Def_TradeAgentNV_Assumption1
import Definitions.hex_e6.hex_57.Def_TradeAgentNV_optimalBids
import Theorems.hex_4a.hex_1c.Thm_TradeAgentNV_equation_31

open MeasureTheory ProbabilityTheory TradeAgentNV

theorem solution
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z U : Ω → ℝ) (hZ : Measurable Z) (hU : Measurable U) (hZU : IndepFun Z U P)
    (hZ0 : P.real {ω | Z ω ≤ 0} = 0)
    (w' : ℝ → ℝ)
    (hw : ∀ b, 0 ≤ b → HasDerivWithinAt (winProb P Z) (w' b) (Set.Ici 0) b)
    (hw'pos : ∀ b, 0 ≤ b → 0 < w' b)
    (hU01 : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1) (hEU : 0 < ∫ ω, U ω ∂P)
    (r t h π D q : ℝ) (hr : 0 < r) (ht : 0 < t) (hh : 0 < h) (hπ : 0 < π) (hD : 0 < D)
    (hq : 0 < q) (hrtπ : 0 < r - t + π)
    (hR : 0 < expBenefit P U r t h π D q) (hA : Assumption1 (winProb P Z) w')
    (bo : ℝ) (hbo0 : 0 ≤ bo)
    (hbo : bo + winProb P Z bo / w' bo = expBenefit P U r t h π D q / q) :
    StrictMonoOn (fun b => expProfit P Z U r t h π D q b) (Set.Icc 0 bo) ∧
      StrictAntiOn (fun b => expProfit P Z U r t h π D q b) (Set.Ici bo) ∧
      optimalBids (fun b => expProfit P Z U r t h π D q b) = {bo} := by
  let w : ℝ → ℝ := winProb P Z
  let V : ℝ → ℝ := fun b => expProfit P Z U r t h π D q b
  let R : ℝ := expBenefit P U r t h π D q
  have h31 := equation_31 Ω P Z U hZ hU hZU hZ0 w' hw hw'pos hU01 hEU
    r t h π D q hr ht hh hπ hD hq hrtπ
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun b hb => (h31 b hb).1.continuousWithinAt
  have hV_deriv : ∀ b, 0 < b → deriv V b = w' b * q * (R / q - b - w b / w' b) := by
    intro b hb
    have hda := (h31 b hb.le).1.hasDerivAt (Ici_mem_nhds hb)
    rw [hda.deriv, (h31 b hb.le).2]
  have hmono : StrictMonoOn V (Set.Icc 0 bo) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 bo) (hV_cont.mono (fun x hx => hx.1))
    intro x hx
    rw [interior_Icc] at hx
    rw [hV_deriv x hx.1]
    have hlt : x + w x / w' x < bo + w bo / w' bo := hA hx.1.le hbo0 hx.2
    have hdiff : 0 < R / q - x - w x / w' x := by linarith [hbo]
    exact mul_pos (mul_pos (hw'pos x hx.1.le) hq) hdiff
  have hanti : StrictAntiOn V (Set.Ici bo) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici bo) (hV_cont.mono (fun x hx => le_trans hbo0 hx))
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_of_le_of_lt hbo0 hx
    rw [hV_deriv x hx_pos]
    have hgt : bo + w bo / w' bo < x + w x / w' x := hA hbo0 hx_pos.le hx
    have hdiff : R / q - x - w x / w' x < 0 := by linarith [hbo]
    exact mul_neg_of_pos_of_neg (mul_pos (hw'pos x hx_pos.le) hq) hdiff
  refine ⟨hmono, hanti, ?_⟩
  ext b
  simp only [optimalBids, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb0, hbmax⟩
    rcases lt_trichotomy b bo with hlt | rfl | hgt
    · exact absurd (hmono ⟨hb0, hlt.le⟩ ⟨hbo0, le_rfl⟩ hlt) (not_lt.mpr (hbmax bo hbo0))
    · rfl
    · exact absurd (hanti (le_rfl : bo ≤ bo) hgt.le hgt) (not_lt.mpr (hbmax bo hbo0))
  · intro hb
    rw [hb]
    refine ⟨hbo0, fun b' hb'0 => ?_⟩
    rcases le_total b' bo with hle | hge
    · exact hmono.monotoneOn ⟨hb'0, hle⟩ ⟨hbo0, le_rfl⟩ hle
    · exact hanti.antitoneOn (le_rfl : bo ≤ bo) hge hge
