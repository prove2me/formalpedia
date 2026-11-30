-- Prove2me | solution 1 for ULHC.TF.nbr_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:48:15.3538+00:00
-- url     : https://prove2.me/submissions/212cf74b-637f-4180-a382-64b375cfb6f1

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Theorems.hex_73.hex_c4.Thm_ULHC_TF_inside_end
import Theorems.hex_03.hex_34.Thm_ULHC_TF_mem_nbr
import Theorems.hex_1a.hex_3b.Thm_ULHC_other_inc


set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF
namespace ULHC.TF
theorem _root_.solution {V : Finset Pt} {F : Finset Edge} (u : Pt) : nbr V F u ⊆ V := by
  intro v hv
  obtain ⟨e, -, hf, rfl⟩ := mem_nbr.1 hv
  exact inside_end hf.1 other_inc
end ULHC.TF
