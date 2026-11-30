-- Prove2me | solution 1 for ULHC.TF.layer_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:46:28.880179+00:00
-- url     : https://prove2.me/submissions/c89b3e6d-6669-48e0-8926-ad79b140cc69

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Theorems.hex_95.hex_d1.Thm_ULHC_TF_layer_sub_succ
import Theorems.hex_4f.hex_f6.Thm_ULHC_Conn_refl
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans


set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF
namespace ULHC.TF
theorem _root_.solution {V : Finset Pt} {F : Finset Edge} {k j : ℕ} (h : k ≤ j) :
    layer V F k ⊆ layer V F j := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans layer_sub_succ
end ULHC.TF
