-- Prove2me | solution 1 for Komlos.splitBit_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:11:44.091878+00:00
-- url     : https://prove2.me/submissions/7a8aa8f3-ff16-439a-bbce-4eb63c1cf272

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Theorems.hex_e6.hex_1f.Thm_Komlos_overlap_tr
public import Theorems.hex_ba.hex_05.Thm_Komlos_shiftDist_eq_one_sub_overlap
public import Theorems.hex_40.hex_b8.Thm_Komlos_tr_tr
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
namespace Komlos
theorem _root_.solution {P : E →₀ ℝ} (hP : IsDist P) (v : E) :
    splitBit v P = 2⁻¹ * (1 - shiftDist P ((2 : ℝ) • v)) := by
  rw [splitBit, ← overlap_tr v, tr_tr, tr_tr, add_neg_cancel, tr_zero,
    shiftDist_eq_one_sub_overlap hP, two_smul]
  ring
end Komlos
