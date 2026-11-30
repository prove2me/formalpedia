-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.ratioIntegralFiniteUnderBoundedAdditiveDenominator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:56:48.884128+00:00
-- url     : https://prove2.me/submissions/06a3e241-3ea9-49c2-b67b-7af64a3c095c

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (mu : Measure Omega)
    (a b : Omega → ENNReal) (c d : ENNReal)
    (hc : c<⊤) (hd : 0<d) (hd' : d<⊤)
    (hb : ∀ᵐ w ∂mu, d≤b w ∧ b w<⊤) :
    (∫⁻ w,a w / b w ∂mu)<⊤ ↔ (∫⁻ w,a w / (c+b w) ∂mu)<⊤ := by
  constructor
  · intro h
    apply lt_of_le_of_lt _ h
    apply lintegral_mono
    intro w
    exact ENNReal.div_le_div_left (le_add_left (le_refl (b w)) : b w≤c+b w) (a w)
  · intro h
    let k := 1+c/d
    have hk : k<⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top,ENNReal.div_lt_top hc.ne hd.ne'⟩
    have hBound : ∀ᵐ w ∂mu,a w / b w≤k*(a w / (c+b w)) := by
      filter_upwards [hb] with w hw
      have hbn : b w≠0 := (hd.trans_le hw.1).ne'
      have hbt : b w≠⊤ := hw.2.ne
      have hden : c+b w≠0 := (hd.trans_le (hw.1.trans (le_add_left (le_refl (b w)) : b w≤c+b w))).ne'
      have hden' : c+b w≠⊤ := (ENNReal.add_lt_top.mpr ⟨hc,hw.2⟩).ne
      have hc' : c≤(c/d)*b w :=
        calc
          c = (c/d)*d := (ENNReal.div_mul_cancel hd.ne' hd'.ne).symm
          _ ≤ _ := by gcongr; exact hw.1
      have hLe : c+b w≤k*b w := by
        dsimp [k]
        rw [add_mul,one_mul,add_comm c (b w)]
        exact add_le_add_right hc' _
      apply (ENNReal.div_le_iff hbn hbt).2
      calc
        a w = (a w/(c+b w))*(c+b w) :=
          (ENNReal.div_mul_cancel hden hden').symm
        _ ≤ (a w/(c+b w))*(k*b w) := by gcongr
        _ = (k*(a w/(c+b w)))*b w := by ac_rfl
    calc
      (∫⁻ w,a w/b w ∂mu)≤∫⁻ w,k*(a w/(c+b w)) ∂mu := lintegral_mono_ae hBound
      _=k*(∫⁻ w,a w/(c+b w) ∂mu) := lintegral_const_mul' _ _ hk.ne
      _<⊤ := ENNReal.mul_lt_top hk h
