-- Prove2me | solution 1 for ClauseBound.Boson.Half.card_Pz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:52:12.857762+00:00
-- url     : https://prove2.me/submissions/bd2ce337-a622-4c83-906d-06a19d35894f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_13.hex_45.Def_ClauseBound_Boson_Dual
import Definitions.hex_c2.hex_dd.Def_ClauseBound_Boson_Defs2
import Definitions.hex_6a.hex_79.Def_ClauseBound_Boson_WickPlus
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_62.hex_2b.Def_ClauseBound_Boson_Scalars
import Definitions.hex_44.hex_08.Def_ClauseBound_Boson_Defs
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size
import Definitions.hex_cb.hex_b2.Def_ClauseBound_Boson_HalfSum
import Definitions.hex_3e.hex_58.Def_ClauseBound_Rec_Number
import Definitions.hex_36.hex_b4.Def_ClauseBound_Boson_Half
import Theorems.hex_f9.hex_70.Thm_ClauseBound_Boson_HalfSum_coe_lst
import Theorems.hex_f8.hex_30.Thm_ClauseBound_Boson_HalfSum_pos_lst
import Theorems.hex_1c.hex_84.Thm_ClauseBound_Boson_HalfSum_sum_lst
import Theorems.hex_af.hex_39.Thm_ClauseBound_Boson_HalfSum_zero_notMem_parts
import Theorems.hex_55.hex_66.Thm_ClauseBound_Boson_card_P


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Boson
open Finset
open ClauseBound.Boson.Half
open HalfSum (coe_lst sum_lst pos_lst zero_notMem_parts)
namespace ClauseBound.Boson.Half
theorem _root_.solution (m : ℤ) : #(Pz m) = ClauseBound.Part.pz m := by
  unfold Pz ClauseBound.Part.pz
  split_ifs
  · exact card_P _
  · exact card_empty
end ClauseBound.Boson.Half
