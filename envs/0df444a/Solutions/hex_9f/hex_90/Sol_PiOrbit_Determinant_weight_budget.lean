-- Prove2me | solution 1 for PiOrbit.Determinant.weight_budget
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:16:09.471434+00:00
-- url     : https://prove2.me/submissions/d2a74567-4012-4477-b52e-cdd5741c9db8

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator

open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open Finset Matrix
theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hbad : ∀ j ∉ bad, A ≤ cost j) (f : I → J) (hf : Function.Injective f) :
    (Fintype.card I - bad.card) * A - ∑ i, offset i ≤
      ∑ i, (cost (f i) - offset i) := by
  classical
  let good := univ.filter (fun i : I => f i ∉ bad)
  let low := univ.filter (fun i : I => f i ∈ bad)
  have hl : low.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun i hi => (mem_filter.mp hi).2
    · exact hf.injOn
  have hcard : good.card + low.card = Fintype.card I := by
    simpa [good, low, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => f i ∈ bad))
  have hbase : (Fintype.card I - bad.card) * A ≤ ∑ i, cost (f i) := calc
    _ ≤ good.card * A := by gcongr; omega
    _ = ∑ _i ∈ good, A := by simp
    _ ≤ ∑ i ∈ good, cost (f i) :=
      sum_le_sum (fun i hi => hbad (f i) (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  apply Nat.sub_le_of_le_add
  apply hbase.trans
  rw [← sum_add_distrib]
  exact sum_le_sum (fun _ _ => by omega)
