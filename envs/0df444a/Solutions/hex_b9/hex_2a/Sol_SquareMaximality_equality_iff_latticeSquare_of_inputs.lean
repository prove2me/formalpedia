-- Prove2me | solution 1 for SquareMaximality.equality_iff_latticeSquare_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:37.476495+00:00
-- url     : https://prove2.me/submissions/ef43609c-e262-4ca9-874a-854e9f529d2d

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Theorems.hex_b1.hex_18.Thm_SquareMaximality_IsRectHull_isLatticeSquare_of_eq
import Theorems.hex_2a.hex_4c.Thm_SquareMaximality_NormalizedHullPenalty_bound
import Theorems.hex_75.hex_7c.Thm_SquareMaximality_RectangularAreaPenalty_bound
import Theorems.hex_d3.hex_01.Thm_SquareMaximality_StrictRectangularAreaPenalty_bound
import Theorems.hex_8f.hex_28.Thm_SquareMaximality_exists_isRectHull_of_card_pos
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_03.hex_13.Thm_SquareMaximality_lt_of_matching_penalties
import Theorems.hex_82.hex_11.Thm_SquareMaximality_nat_ne_of_log_lt
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_ff.hex_5b.Thm_SquareMaximality_rectangle_sdiff_card_of_card_sq
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_94.hex_3c.Thm_SquareMaximality_tauRect_pos
import Theorems.hex_43.hex_ea.Thm_SquareMaximality_tau_pos_iff_connected
import Theorems.hex_e8.hex_de.Thm_SquareMaximality_tau_rectangle_eq_tauRect
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    {κ : ℝ} (inputs : EqualityInputs κ)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by
  classical
  constructor
  · intro heq
    have hsquarePos : 0 < tauRect n n := tauRect_pos hn hn
    have hsetPos : 0 < tau S := by simpa [heq] using hsquarePos
    have hconn : (inducedGrid S).Connected := (tau_pos_iff_connected S).1 hsetPos
    have hScard : 0 < S.card := by
      rw [hcard]
      exact pow_pos hn 2
    obtain ⟨a, b, r, s, hHull⟩ := exists_isRectHull_of_card_pos S hScard
    have hrPos : 0 < r := hHull.1
    have hsPos : 0 < s := hHull.2.1
    have harea : n ^ 2 ≤ r * s := by
      rw [← hcard]
      calc
        S.card ≤ (rectangle a b r s).card := Finset.card_le_card hHull.2.2.1
        _ = r * s := rectangle_card a b r s
    by_cases hrs : (r, s) = (n, n)
    · have hr : r = n := congrArg Prod.fst hrs
      have hs : s = n := congrArg Prod.snd hrs
      exact hHull.isLatticeSquare_of_eq hr hs hcard
    · have hgap : (rectangle a b r s \ S).card = r * s - n ^ 2 :=
        rectangle_sdiff_card_of_card_sq hHull.2.2.1 hcard
      have hhull := inputs.hullPenalty.bound hconn hHull
      rw [hgap] at hhull
      have hrect := inputs.strictRectangularPenalty.bound hn hrPos hsPos harea hrs
      have hlog : Real.log (tau S : ℝ) < Real.log (tauRect n n : ℝ) :=
        lt_of_matching_penalties hhull hrect
      exact (nat_ne_of_log_lt hsetPos hsquarePos hlog heq).elim
  · rintro ⟨a, b, rfl⟩
    exact tau_rectangle_eq_tauRect a b n n
end SquareMaximality
