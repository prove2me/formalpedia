-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.toElement_fixElement_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:22:33.07735+00:00
-- url     : https://prove2.me/submissions/29307b94-5865-4b67-95c2-c1cd9e2d60e2

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_9b.hex_67.Thm_Scott1982_InfoSys_ApproximableMap_fixChain_step_of_rel
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) :
    f.toElement (fixElement A f) ≤ fixElement A f := by
  intro a ⟨u, hu, hrel⟩
  obtain ⟨w, hw, ⟨hwCon, _, v0, hv0, hEnt⟩⟩ :=
    exists_rel_of_subset_image (fixMap A) (approxMap_toElement A A f) u hu
  -- v0 entails u, and f.rel u {a}; mono to get f.rel v0 {a} after adjusting
  have hv0C := fixReach_con A hv0
  have huC : u ∈ A.Con := f.rel_dom hrel
  have hrel' : f.rel v0 {a} :=
    f.mono hrel hEnt
      (proposition_2_3_iii A (f.rel_cod hrel)) hv0C (f.rel_cod hrel)
  obtain ⟨n, hn⟩ := hv0
  obtain ⟨w', hw', hw'Con, hchain⟩ := fixChain_step_of_rel A f hw hn hrel'
  refine ⟨w', hw', ⟨hw'Con, A.con_sing a, {a}, ⟨n + 1, hchain⟩, ?_⟩⟩
  exact proposition_2_3_iii A (A.con_sing a)
end Scott1982.InfoSys.ApproximableMap
