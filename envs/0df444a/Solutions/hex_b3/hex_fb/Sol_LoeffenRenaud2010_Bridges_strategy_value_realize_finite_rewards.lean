-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:16:19.668753+00:00
-- url     : https://prove2.me/submissions/5be7f851-b7ea-498e-ad50-b15005ea1358

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Data.EReal.Operations

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hd : dividendValue X q x D ≠ ⊤)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P) :
    LoeffenRenaud2010.strategyValue X q x S K D =
      ((dividendValue X q x D).toReal +
        ∫ w, LoeffenRenaud2010.discountedTerminal X q x S K D w ∂P : ℝ) := by
  let z := LoeffenRenaud2010.discountedTerminal X q x S K D
  let p := ∫⁻ w, ENNReal.ofReal (z w) ∂P
  let n := ∫⁻ w, ENNReal.ofReal (-z w) ∂P
  have hp : p ≠ ⊤ := ((lintegral_mono fun w => Real.ofReal_le_enorm (z w)).trans_lt hI.2).ne
  have hn : n ≠ ⊤ := ((lintegral_mono fun w => Real.ofReal_le_enorm (-z w)).trans_lt hI.neg.2).ne
  have hz : (∫ w, z w ∂P) = p.toReal - n.toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI
  unfold LoeffenRenaud2010.strategyValue
  simp only [not_lt_of_ge hx, if_false]
  change (if n = ⊤ then ⊥ else (dividendValue X q x D : EReal) + (p : EReal) - (n : EReal)) =
    (((dividendValue X q x D).toReal + ∫ w, z w ∂P : ℝ) : EReal)
  rw [if_neg hn, hz, ← EReal.coe_ennreal_toReal hd, ← EReal.coe_ennreal_toReal hp,
    ← EReal.coe_ennreal_toReal hn, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  abel
