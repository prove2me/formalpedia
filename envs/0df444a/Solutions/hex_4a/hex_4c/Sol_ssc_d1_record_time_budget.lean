-- Prove2me | solution 1 for ssc_d1_record_time_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:29.754061+00:00
-- url     : https://prove2.me/submissions/cdf0d9c4-efaa-4166-83c2-cd5237480e23

import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Theorems.hex_71.hex_3c.Thm_ssc_d1_packet_choice_width

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf

/-- The saved row count and mode count bound the cost of a packet even when it is
evaluated several recursive levels below the call that created it. -/
theorem solution {d k ar : ℕ} (C A : ℕ) (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) w).Monic) (tag : VertexRecord I.left I.right d k)
    (pos : 1≤I.s) (prec : I.prec≤C*I.s) (edges : I.edges≤C*I.s)
    (h : tag.ValidAt (GraphRows.root k I entry w mon).arity I.s (I.prec+64*I.edges*I.s) ar) :
    VertexCall.WellFormed I ar tag ∧ VertexCall.exponent (originalWidth A I.s) tag≤vertexWidth C A I.s := by
  have original : originalWidth A I.s≤vertexWidth C A I.s := Nat.mul_le_mul_right _ (by omega : A≤A+65*C+13)
  cases tag with
  | left j => exact ⟨h,original⟩
  | right j => exact ⟨h,original⟩
  | packet p m T =>
    obtain ⟨positive,rows,modes⟩ := h
    have more : I.prec+64*I.edges*I.s≤C*I.s+64*(C*I.s)*I.s := by gcongr
    have bound := ssc_d1_packet_choice_width C I.s T.rows.length m pos rows
      (modes.trans (Nat.mul_le_mul_left I.s more))
    have factor : 65*(C:ℝ)+13≤((A+65*C+13:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) A]
    have width : ((choiceBits T.rows.length m):ℝ)≤((vertexWidth C A I.s):ℝ) := calc
      _ ≤ _ := bound
      _ ≤ ((A+65*C+13:ℕ):ℝ)*(degreeLimit I.s:ℝ) :=
        mul_le_mul factor (Nat.le_ceil _) (by positivity) (by positivity)
      _ = _ := (Nat.cast_mul ..).symm
    exact ⟨positive,by exact_mod_cast width⟩
