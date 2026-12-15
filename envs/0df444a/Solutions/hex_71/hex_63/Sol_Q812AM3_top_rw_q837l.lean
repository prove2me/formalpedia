-- Prove2me | solution 1 for Q812AM3.top_rw_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:11.490265+00:00
-- url     : https://prove2.me/submissions/feab3da2-9cdb-4b0c-ba83-71b79881e132

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_R
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the representation)

`NPH`: what a path of the slow path leaves in memory and the OS state before the carve: bytes
changed outside the new mappings `NR` only in the context's mutable words, the old last page's
`next` word and `others`; the new page read-write with its `check` word and `nslots`; the
context's words for `npSt st a`; and the path's own facts about regions (`MSep`,
`AvailInReserve`, `RegionsMapped`, the `PROT_NONE` pages, the program break).
`npBody`: then `StateInv` and `MBody` hold for `npSt st a`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem inRange_off {B x : BitVec 64} {n : Nat} (h : InRange B n x) :
    x = B + BitVec.ofNat 64 (x.toNat - B.toNat) ∧ x.toNat - B.toNat < n := by
  unfold InRange at h
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat - B.toNat < 2 ^ 64 by omega),
    show B.toNat + (x.toNat - B.toNat) = x.toNat by omega]
  exact (Nat.mod_eq_of_lt x.isLt).symm

theorem top_rw_q837l_oai {st : MallocngState} {m : Memory} (hg : ∀ g ∈ st.groups, GroupRep m g)
    {x : BitVec 64} (h : InTopGroup st x) : IsRw m x := by
  obtain ⟨g, hgm, hp, hr⟩ := h
  obtain ⟨e, hlt⟩ := inRange_off hr
  have := ((hg g hgm).2.2.2.2.2.2.2.2.2.2.2.1 hp).2 _ hlt
  rwa [← e] at this

end Q812AM3
end

theorem solution : type_of% @Q812AM3.top_rw_q837l_oai := @Q812AM3.top_rw_q837l_oai
