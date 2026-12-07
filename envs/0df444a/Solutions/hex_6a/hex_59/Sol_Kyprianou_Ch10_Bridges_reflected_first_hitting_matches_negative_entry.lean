-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflected_first_hitting_matches_negative_entry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:13:36.194588+00:00
-- url     : https://prove2.me/submissions/fc3fbc08-5e15-4064-9656-6562f1eb94cd

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type} (X : Time → Ω → ℝ) (w : Ω) (x : ℝ)
    (hx : 0 ≤ x) (h0 : X 0 w = x) :
    (show Mass from Kyprianou.Ch03.firstHittingTime
      (fun t w => X 0 w - X t w) (Ioi x) w) = Levy.firstStrictNegative X w := by
  change sInf ((fun t : Time => (t : Mass)) '' {t : Time | 0 < t ∧ X 0 w - X t w ∈ Ioi x}) =
    sInf {v : Mass | v ≠ ⊤ ∧ X v.toNNReal w < 0}
  apply congrArg (fun A : Set Mass => sInf A)
  ext v
  change v ∈ (fun t : Time => (t : Mass)) '' {t : Time | 0 < t ∧ X 0 w - X t w ∈ Ioi x} ↔
    v ≠ ⊤ ∧ X v.toNNReal w < 0
  constructor
  · rintro ⟨t,⟨_,ht⟩,rfl⟩
    change (t : Mass) ≠ ⊤ ∧ X ((t : Mass).toNNReal) w < 0
    refine ⟨ENNReal.coe_ne_top,?_⟩
    rw [ENNReal.toNNReal_coe]
    change x < X 0 w - X t w at ht
    rw [h0] at ht
    linarith
  · rintro ⟨hv,hneg⟩
    refine ⟨v.toNNReal,⟨?_,?_⟩,ENNReal.coe_toNNReal hv⟩
    · by_contra! h
      have hz : v.toNNReal = 0 := le_antisymm h zero_le
      rw [hz,h0] at hneg
      exact hneg.not_ge hx
    · change x < X 0 w - X v.toNNReal w
      rw [h0]
      linarith
