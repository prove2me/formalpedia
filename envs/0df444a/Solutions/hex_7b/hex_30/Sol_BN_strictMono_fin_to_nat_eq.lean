-- Prove2me | solution 1 for BN.strictMono_fin_to_nat_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:29:04.501952+00:00
-- url     : https://prove2.me/submissions/f4174bab-7af3-4c1a-98b9-950b87221d73

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_08.hex_5c.Thm_BN_strictMono_fin_to_nat_ge
import Theorems.hex_2c.hex_59.Thm_BN_strictMono_fin_to_nat_walk

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {n : ℕ} {c : Fin (n + 1) → ℕ}
    (hc : StrictMono c) (hbnd : ∀ i, c i < n + 1) (i : Fin (n + 1)) :
    c i = (i : ℕ) := by
  have hge := strictMono_fin_to_nat_ge hc i
  refine le_antisymm ?_ hge
  have hlast : c (Fin.last n) = n := by
    have hge' : (Fin.last n : ℕ) ≤ c (Fin.last n) :=
      strictMono_fin_to_nat_ge hc (Fin.last n)
    have hb : c (Fin.last n) < n + 1 := hbnd _
    simp [Fin.val_last] at hge'
    omega
  have hd : (i : ℕ) + (n - (i : ℕ)) < n + 1 := by
    have : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    omega
  have hwalk := strictMono_fin_to_nat_walk hc i (n - (i : ℕ)) hd
  have : (⟨(i : ℕ) + (n - (i : ℕ)), hd⟩ : Fin (n + 1)) = Fin.last n := by
    ext
    have : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp [Fin.last, this]
  rw [this, hlast] at hwalk
  have : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  omega
end BN
