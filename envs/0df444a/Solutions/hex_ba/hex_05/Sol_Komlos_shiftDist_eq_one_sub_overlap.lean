-- Prove2me | solution 1 for Komlos.shiftDist_eq_one_sub_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:03:58.257802+00:00
-- url     : https://prove2.me/submissions/61799495-296c-4a3d-8810-c14020e80459

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Theorems.hex_d2.hex_44.Thm_Komlos_overlap_eq_one_sub_tvDist

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] {P : E →₀ ℝ} (hP : IsDist P) (u : E) :
    shiftDist P u = 1 - overlap P (tr u P) := by
  rw [overlap_eq_one_sub_tvDist hP (hP.tr u), shiftDist]
  ring
end Komlos
