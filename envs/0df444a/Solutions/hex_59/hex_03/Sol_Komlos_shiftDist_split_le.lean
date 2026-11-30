-- Prove2me | solution 1 for Komlos.shiftDist_split_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:11:55.768312+00:00
-- url     : https://prove2.me/submissions/18a284ce-3ad0-407e-8e5d-94b0db636679

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Theorems.hex_91.hex_f6.Thm_Komlos_split_mono
public import Theorems.hex_26.hex_fe.Thm_Komlos_split_tr
public import Theorems.hex_b0.hex_2c.Thm_Komlos_mass_le_overlap
public import Theorems.hex_ba.hex_05.Thm_Komlos_shiftDist_eq_one_sub_overlap


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]
namespace Komlos
theorem _root_.solution {P : E →₀ ℝ} (hP : IsDist P) (u v : E) :
    shiftDist (split v P) ((u, 0) : E × ℝ) ≤ shiftDist P u := by
  rw [shiftDist_eq_one_sub_overlap (hP.split v), shiftDist_eq_one_sub_overlap hP, ← split_tr,
    sub_le_sub_iff_left, overlap, ← mass_split v (P ⊓ tr u P)]
  exact mass_le_overlap (split_mono v inf_le_left) (split_mono v inf_le_right)
end Komlos
