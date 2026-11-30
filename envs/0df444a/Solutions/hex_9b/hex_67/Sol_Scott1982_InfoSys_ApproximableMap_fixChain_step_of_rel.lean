-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixChain_step_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:22:08.389144+00:00
-- url     : https://prove2.me/submissions/a3d19124-c2f4-4fb9-ad02-950f38384009

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_23.hex_05.Thm_Scott1982_InfoSys_mem_approxMap_toElement
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A)
    {w : Finset (FunToken A A)} {n : Nat} {u v : Finset α}
    (hw : ↑w ⊆ (approxMap_toElement A A f).carrier)
    (hu : FixChain A w n u) (hrel : f.rel u v) :
    ∃ w' : Finset (FunToken A A),
      ↑w' ⊆ (approxMap_toElement A A f).carrier ∧
        FunCon A A w' ∧ FixChain A w' (n + 1) v := by
  let p := mkFunToken A A u v (f.rel_dom hrel) (f.rel_cod hrel)
  have hp : p ∈ (approxMap_toElement A A f).carrier := by
    exact (mem_approxMap_toElement A A f).2 hrel
  let w' := insert p w
  have hw' : ↑w' ⊆ (approxMap_toElement A A f).carrier := by
    intro q hq
    rcases Finset.mem_insert.mp (Finset.mem_coe.1 hq) with rfl | hq
    · exact hp
    · exact hw (Finset.mem_coe.2 hq)
  have hw'Con : FunCon A A w' :=
    (approxMap_toElement A A f).consistent w' hw'
  have hwCon : FunCon A A w :=
    (approxMap_toElement A A f).consistent w hw
  have hu' : FixChain A w' n u :=
    fixChain_mono_w A hwCon hw'Con hu
      (fun q hq => (functionSystem A A).ent_refl hw'Con (Finset.mem_insert_of_mem hq))
  refine ⟨w', hw', hw'Con, u, hu', f.rel_dom hrel, f.rel_cod hrel, ?_⟩
  refine ⟨hw'Con, {p}, ?_, ?_, ?_⟩
  · intro q hq
    cases Finset.mem_singleton.mp hq
    exact Finset.mem_insert_self _ _
  · intro q hq
    cases Finset.mem_singleton.mp hq
    exact proposition_2_3_iii A (f.rel_dom hrel)
  · rw [funOutputUnion_singleton]
    exact proposition_2_3_iii A (f.rel_cod hrel)
end Scott1982.InfoSys.ApproximableMap
