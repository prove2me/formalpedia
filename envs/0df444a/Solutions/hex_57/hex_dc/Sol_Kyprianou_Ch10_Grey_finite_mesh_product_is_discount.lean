-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.finite_mesh_product_is_discount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:51:01.269747+00:00
-- url     : https://prove2.me/submissions/fb5a5501-f8bd-40d6-88db-31ea14461c9a

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
open Kyprianou.Ch10

theorem solution {ι : Type*} (A : Finset ι) (δ : Time) (hδ : 0 < δ) (z : ι → Mass) :
    (∏ i ∈ A, expNegMass δ (z i)) =
      Immigration.expNegExtended ((δ : Mass) * ∑ i ∈ A, z i) := by
  classical
  let q := (δ : Mass)
  have hq : q ≠ 0 := (ENNReal.coe_pos.mpr hδ).ne'
  have hqi : q ≠ ⊤ := ENNReal.coe_ne_top
  have hProd (s t : Mass) : Immigration.expNegExtended s * Immigration.expNegExtended t =
      Immigration.expNegExtended (s+t) := by
    by_cases hs : s = ⊤
    · simp [Immigration.expNegExtended,hs]
    by_cases ht : t = ⊤
    · simp [Immigration.expNegExtended,ht]
    have H := ENNReal.add_ne_top.mpr ⟨hs,ht⟩
    simp only [Immigration.expNegExtended, hs,ht,H,if_false,ENNReal.toReal_add hs ht,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add]
  have hS (s : Mass) : expNegMass δ s = Immigration.expNegExtended (q*s) := by
    by_cases hs : s = ⊤
    · simp [expNegMass,Immigration.expNegExtended,hs,ENNReal.mul_top,hq]
    have H := ENNReal.mul_ne_top hqi hs
    simp [expNegMass,Immigration.expNegExtended,hs,H,q,ENNReal.toReal_mul]
  induction A using Finset.induction_on with
  | empty => simp [Immigration.expNegExtended]
  | insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,hS,mul_add,hProd]
