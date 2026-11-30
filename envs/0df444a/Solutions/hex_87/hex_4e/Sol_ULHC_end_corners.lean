-- Prove2me | solution 1 for ULHC.end_corners
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:46:43.933529+00:00
-- url     : https://prove2.me/submissions/db689fab-39f5-4af0-8b43-e72fc4bc1cc9

import Definitions.hex_8d.hex_77.Def_ULHC_Reroute
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_61.hex_f3.Thm_ULHC_Ends_conn
import Theorems.hex_79.hex_13.Thm_ULHC_back2_nb
import Theorems.hex_7e.hex_fd.Thm_ULHC_back_cellJ_succ
import Theorems.hex_10.hex_2c.Thm_ULHC_cellE_frame
import Theorems.hex_ab.hex_68.Thm_ULHC_end_not_mid
import Theorems.hex_24.hex_2b.Thm_ULHC_end_same
import Theorems.hex_13.hex_c6.Thm_ULHC_ends_back
import Theorems.hex_f7.hex_40.Thm_ULHC_ends_front
import Theorems.hex_c9.hex_8b.Thm_ULHC_even_end_border
import Theorems.hex_41.hex_6f.Thm_ULHC_front_corner_ne
import Theorems.hex_34.hex_f0.Thm_ULHC_front_end_after
import Theorems.hex_9e.hex_bd.Thm_ULHC_nb_cellJ
import Theorems.hex_5c.hex_83.Thm_ULHC_strip_even_rel
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {F : Finset Edge} {c : Pt} {s : Side} {k : ℕ}
  (hs : Solid V) (x0 : Pt) (hconn : ∀ z ∈ V, Conn (GE V) x0 z)
  (hF : Deg2 V F) (hT : NoTypeIII V F) (hk : k % 2 = 0)
  (hcell : ∀ j ≤ k + 1, IsCell V (cellJ c s j)) (hpat : StripPat F c s (k + 2))
  (hsep : ¬ Conn F (back1 c s) (front1 c s)) (hT' : NoTypeIII V (flipCol F c s (k + 2)))
include hs x0 hconn hF hT hk hcell hpat hsep hT'
omit hs x0 hconn hT'
namespace ULHC
theorem _root_.solution :
    Conn (flipCol F c s (k + 2)) (back1 (cellJ c s (k + 1)) s) (back2 (cellJ c s (k + 1)) s) ∧
      Conn (flipCol F c s (k + 2)) (front1 (cellJ c s (k + 1)) s)
        (front2 (cellJ c s (k + 1)) s) ∧
      ¬ Conn (flipCol F c s (k + 2)) (back1 (cellJ c s (k + 1)) s)
        (front1 (cellJ c s (k + 1)) s) := by
  have hsame := end_same hT hk hcell hpat
  refine ⟨?_, (ends_front _ s).conn (front_end_after hk hpat),
    even_end_border k hk F hF hcell hpat hsep hsame⟩
  obtain ⟨F1, hF1, _, _, _, _, hodd⟩ := strip_even_rel k hk F hF hcell hpat hsep hsame
  -- `back u` is in `F1` (the end cell's own flip), and the back corners are not middles.
  have hb : back (cellJ c s (k + 1)) s ∈ F1 := by
    rw [hF1, mem_flip_iff]
    have uB : back (cellJ c s (k + 1)) s ∉ F := by
      rw [back_cellJ_succ]; intro h; have := (hpat.2.2 k (by omega)).1 h; omega
    have : back (cellJ c s (k + 1)) s ∈ cellE (cellJ c s (k + 1)) := by
      rw [cellE_frame _ s]; simp
    tauto
  have n1 := (end_not_mid c s k).1
  have n2 : ¬ IsMid c s k (back2 (cellJ c s (k + 1)) s) := by
    rw [← nb_cellJ, back2_nb]
    rintro ⟨j, _, hj, h | h⟩
    · exact (front_corner_ne c s (i := k) (j := j) (by omega)).2.2.1 h
    · exact (front_corner_ne c s (i := k) (j := j) (by omega)).2.2.2 h
  exact (hodd _ _ n1 n2).2 (Or.inl ((ends_back _ s).conn hb))
end ULHC
