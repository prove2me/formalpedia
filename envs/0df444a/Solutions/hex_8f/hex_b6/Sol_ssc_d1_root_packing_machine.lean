-- Prove2me | solution 1 for ssc_d1_root_packing_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:50.973359+00:00
-- url     : https://prove2.me/submissions/708bdf8d-2769-4446-b7d1-d5d2a4180aae

import Definitions.hex_95.hex_c2.Def_SscDirectoryPlan
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Theorems.hex_64.hex_b9.Thm_ssc_tm_encoded_function
import Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner

open Ssc Ssc.D1 Ssc.WordCode

/-- From the original D.1 network input, compute the ordered endpoint pairs internally,
choose the first packet width, and return the root's vertex colors and real-edge placement. -/
theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀I : Input,0<I.s →
      ∀(left : ((List.finRange I.left).flatMap I.leftPort).Perm (List.finRange I.edges))
       (right : ((List.finRange I.right).flatMap I.rightPort).Perm (List.finRange I.edges)),
        let a := packetLogSize (Nat.clog 2 I.s) 0
        let ends := fun e=>(portOwner I.leftPort left e,portOwner I.rightPort right e)
        let N := (encode I).length+2
        packetCopies I.edges a*4096^a*2^a≤3*I.edges →
          ∃t≤N^D,HaltsUsing M (encode I) (fun y=>y=PackingPlanMachine.answer (a:=a) ends) t (N^D) := by
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_encoded_function DirectoryPlan.fromInput
  refine ⟨q,M,D,pos,?_⟩
  intro I hs L R
  let a := packetLogSize (Nat.clog 2 I.s) 0
  let ends := fun e=>(portOwner I.leftPort L e,portOwner I.rightPort R e)
  dsimp only
  intro room
  obtain ⟨t,time,halt⟩ := run (encode I) (QueryLayout.cleanNetwork I)
  have left (v j) : j∈I.leftPort v ↔ v=(ends j).1 := ((ssc_d1_port_owner I.leftPort L).1 v j).symm.trans eq_comm
  have right (v j) : j∈I.rightPort v ↔ v=(ends j).2 := ((ssc_d1_port_owner I.rightPort R).1 v j).symm.trans eq_comm
  have eq : DirectoryPlan.rootLayout ((encode I).flatMap symbolBits)=PackingPlanMachine.answer (a:=a) ends := by
    rw [DirectoryPlan.rootLayout,RootDirectory.result,(RootDirectory.fields I).2.1,
      show I.s-1+1=I.s from by omega]
    exact DirectoryPlan.exactLayout I.leftPort I.rightPort _ _ ends left right room
  rw [eq] at halt
  exact ⟨t,time,halt⟩
