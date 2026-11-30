-- Prove2me | solution 1 for OAI.SingleFold.Counter.System.counter_info
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:32:22.730729+00:00
-- url     : https://prove2.me/submissions/9e5c10e4-4402-48bc-9651-cf29b952333b

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed
import Definitions.hex_2e.hex_3d.Def_OAI_NumberTheory_SingleFold_CounterMachine
import Theorems.hex_a2.hex_e0.Thm_OAI_SingleFold_Packed_bits_mask
import Theorems.hex_6f.hex_39.Thm_OAI_SingleFold_Packed_bits_testBit

open OAI OAI.SingleFold OAI.SingleFold.Counter OAI.SingleFold.Counter.System
open Packed
variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq Q] [DecidableEq J]
variable {M : Machine Q J} {d : J → ℕ} {v : Witness Q J}
variable (h : System M d v)
include h


theorem solution (j : Option J) : v.counter j < v.B^v.k ∧ ∀t < v.k,digit v.B (v.counter j) t < 2*v.b := by
  have hB2 : 2 ≤ v.B := by have := h.bound; unfold baseC at this; omega
  have hmask : v.mask = Packed.ones v.B v.k := by
    have hm := h.mask
    have hH := h.full
    rw [hH] at hm
    have hg : (v.B - 1) * Packed.ones v.B v.k = v.B ^ v.k - 1 := by
      unfold Packed.ones Packed.pack
      have hz : ((∑ t ∈ Finset.range v.k, (v.B:ℤ) ^ t) * ((v.B:ℤ) - 1)) = (v.B:ℤ) ^ v.k - 1 :=
        geom_sum_mul _ _
      have h1 : 1 ≤ v.B ^ v.k := Nat.one_le_pow _ _ (by omega)
      zify [h1, (by omega : 1 ≤ v.B)]
      push_cast
      simp only [one_mul]
      linarith
    have hpos : 0 < v.B - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos (hm.trans hg.symm)
  have hc := (h.counter j).1
  rw [hmask, h.power] at hc
  have hw : 0 < v.w := by
    rcases Nat.eq_zero_or_pos v.w with h0 | h0
    · have := h.power; rw [h0] at this; omega
    · exact h0
  have hb : 2 * v.b - 1 < 2 ^ v.w := by
    have e1 := h.base; have e2 := h.power
    have : 2 ^ v.w = 4 * v.b := e2 ▸ e1
    omega
  have key := (Packed.bits_mask (x := v.counter j) (k := v.k) hw hb).1 hc
  rw [h.power]
  refine ⟨key.1, fun t ht => ?_⟩
  have h2 := key.2 t ht
  have h3 : Packed.digit (2 ^ v.w) (v.counter j) t ≤ 2 * v.b - 1 :=
    Nat.le_of_testBit ((Packed.bits_testBit _ _).1 h2)
  have hb1 : 1 ≤ v.b := by have := h.base; omega
  omega

