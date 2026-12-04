-- Prove2me | solution 1 for LinfContractionFP.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:12:31.244943+00:00
-- url     : https://prove2.me/submissions/32e39f1b-1420-4f42-9459-e1a5dbc8f940

import Definitions.hex_e3.hex_c5.Def_LinfContractionFP_potentials
import Definitions.hex_6a.hex_47.Def_LinfContractionFP_decode
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open LinfContractionFP
open scoped Classical

theorem solution {κ : Type} [Fintype κ] (σ b : κ → ℝ) (τ : ℝ) (F : κ → ℤ) (Bp Bm : ℝ)
    (hBp : 0 < Bp) (hBm : 0 < Bm) (hB : Bp * Bm < 1) :
    (phiPlus σ b τ F ≤ Bp → ∀ i ∈ bandSplus σ b τ, decode F Bp Bm i = Lbl.hi) ∧
      (phiMinus σ b τ F ≤ Bm → ∀ i ∈ bandSminus σ b τ, decode F Bp Bm i = Lbl.lo) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hsquare (i : κ) : (3 : ℝ) ^ F i = (Real.sqrt 3 ^ F i) * (Real.sqrt 3 ^ F i) := by
    rw [← mul_zpow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  constructor
  · intro h i hi
    let w := Real.sqrt 3 ^ F i
    have hw : 0 < w := zpow_pos hs _
    have hsingle : Real.sqrt 3 ^ (-F i) ≤ phiPlus σ b τ F :=
      Finset.single_le_sum (f := fun j => Real.sqrt 3 ^ (-F j)) (fun j _ => (zpow_pos hs (-(F j))).le) hi
    rw [zpow_neg, ← one_div] at hsingle
    have hwB : 1 ≤ Bp * w := (div_le_iff₀ hw).mp (hsingle.trans h)
    have hm : Bm < w := (mul_lt_mul_iff_right₀ hBp).mp (hB.trans_le hwB)
    have hw2 : Bm / Bp ≤ (3 : ℝ) ^ F i := by
      rw [div_le_iff₀ hBp, hsquare]
      change Bm ≤ w * w * Bp
      calc
        Bm ≤ w * 1 := by simpa using hm.le
        _ ≤ w * (Bp * w) := mul_le_mul_of_nonneg_left hwB hw.le
        _ = _ := by ring
    simp [decode, hw2]
  · intro h i hi
    let w := Real.sqrt 3 ^ F i
    have hw : 0 < w := zpow_pos hs _
    have hsingle : w ≤ phiMinus σ b τ F :=
      Finset.single_le_sum (f := fun j => Real.sqrt 3 ^ F j) (fun j _ => (zpow_pos hs (F j)).le) hi
    have hwm := hsingle.trans h
    have hwB : Bp * w < 1 := (mul_le_mul_of_nonneg_left hwm hBp.le).trans_lt hB
    have hw2 : (3 : ℝ) ^ F i < Bm / Bp := by
      rw [lt_div_iff₀ hBp, hsquare]
      change w * w * Bp < Bm
      calc
        w * w * Bp = w * (Bp * w) := by ring
        _ < w * 1 := mul_lt_mul_of_pos_left hwB hw
        _ ≤ Bm := by simpa using hwm
    simp [decode, not_le.mpr hw2]
