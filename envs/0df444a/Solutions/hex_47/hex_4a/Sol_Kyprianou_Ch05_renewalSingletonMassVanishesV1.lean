-- Prove2me | solution 1 for Kyprianou.Ch05.renewalSingletonMassVanishesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:28:22.306518+00:00
-- url     : https://prove2.me/submissions/c51dc0b3-8077-4b84-92ff-703f7d61d01d

import Theorems.hex_43.hex_13.Thm_Kyprianou_Ch05_renewalBackwardIntervalLimitV1
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
/-- Bound a singleton by a backward interval of arbitrarily small width. -/
theorem solution
    (U : Measure Real) (mu : Real) (hmu : 0 < mu)
    (hfinite : ∀ x : Real, U (Icc 0 x) ≠ ⊤)
    (h : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => (U (Ioc x (x+y))).toReal) atTop (nhds (y/mu))) :
    Tendsto (fun x : Real => (U {x}).toReal) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun x => ha.trans_le ENNReal.toReal_nonneg)
  · intro e he
    let r : Real := e*mu/2
    have hr : 0 < r := div_pos (mul_pos he hmu) (by norm_num)
    have hratio : r/mu < e := by
      apply (div_lt_iff₀ hmu).2
      dsimp [r]
      linarith [mul_pos he hmu]
    have ht := Kyprianou.Ch05.renewalBackwardIntervalLimitV1 U mu h 0 r hr
    have ht' : Tendsto (fun x : Real => (U (Ioc (x-r) x)).toReal)
        atTop (nhds (r/mu)) := by simpa only [sub_zero] using ht
    filter_upwards [(tendsto_order.mp ht').2 e hratio, eventually_ge_atTop r] with x hx hxr
    have hsub : Ioc (x-r) x ⊆ Icc 0 x := by
      intro y hy
      exact ⟨(sub_nonneg.mpr hxr).trans hy.1.le, hy.2⟩
    have hfin : U (Ioc (x-r) x) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfinite x) (measure_mono hsub)
    have hsing : ({x} : Set Real) ⊆ Ioc (x-r) x := by
      intro y hy
      rw [mem_singleton_iff] at hy
      subst y
      exact ⟨by linarith, le_rfl⟩
    exact (ENNReal.toReal_mono hfin (measure_mono hsing)).trans_lt hx
