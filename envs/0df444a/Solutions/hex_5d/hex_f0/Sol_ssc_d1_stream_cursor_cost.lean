-- Prove2me | solution 1 for ssc_d1_stream_cursor_cost
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:52.611018+00:00
-- url     : https://prove2.me/submissions/574a8c38-e962-4c68-b418-bac3887d9667

import Definitions.hex_2b.hex_b6.Def_SscNodeDimensions
import Definitions.hex_bc.hex_af.Def_SscModeCursor
import Theorems.hex_50.hex_5d.Thm_ssc_d1_packet_traversal

open Ssc Ssc.D1

private theorem emissionBound (m : ℕ) (queue : List ModeCursor.Task) : (ModeCursor.outputs m queue).length≤m := by
  induction m generalizing queue with
  | zero => simp [ModeCursor.outputs]
  | succ k ih =>
    simp only [ModeCursor.outputs,List.length_append]
    have tail := ih (ModeCursor.step queue).2
    have emits : (ModeCursor.step queue).1.toList.length≤1 := by cases (ModeCursor.step queue).1 <;> simp
    omega

theorem solution (M a u p : ℕ) (i : Fin a) (hp : 0<p) (hu : 0<u)
    (room : packetCopies M a*4096^a*2^a≤3*M) (precision : u*p≤41*M*2^(a-i.val)) :
    let count := NodeDimensions.count M a i.val p
    let ts := GlobalModeTape.tiers count p
    count≤3*M*p ∧ (exponentLists ts (p-1)).length≤prefixCount ts (p-1) ∧
      (prefixCount ts (p-1):ℝ)≤((count:ℝ)+1)*Real.exp ((1+∑' h : ℕ,1/((h:ℝ)+1)^2)*(16*(M:ℝ)/Real.sqrt u)) := by
  let H := packetCopies M a
  let keys := NetworkOrder.keys H a 64
  let ord := ModeCoordinates.all H a i.val p
  let tier := fun j : Fin ord.size=>(ord.decode j).2
  let tile := fun j : Fin ord.size=>(keys.decode.symm (ord.decode j).1.1,(ord.decode j).1.2)
  have pack : keys.size*2^a≤3*M := by
    change H*(64*64)^a*2^a≤3*M
    exact room
  have positive : 0<keys.size := by change 0<H*(64*64)^a; exact Nat.mul_pos (Nat.succ_pos _) (by positivity)
  have unique : Function.Injective (fun j=>(tier j,tile j)) := by
    intro j k eq
    have t := congrArg Prod.fst eq
    have c := congrArg (fun z=>z.2.2) eq
    have h := congrArg (fun z=>keys.decode z.2.1) eq
    apply ord.decode.injective
    apply Prod.ext _ t
    exact Prod.ext (by simpa only [tile,Equiv.apply_symm_apply] using h) c
  have levels : GlobalModeTape.tiers ord.size p=List.ofFn (fun j=>(tier j).val) := by
    rw [List.ofFn_eq_map,GlobalModeTape.tiers,show List.range ord.size=(List.finRange ord.size).map Fin.val by simp,List.map_map]
    rfl
  have bound := ssc_d1_packet_traversal ord.size p keys.size i.val a M u p hp hu positive i.isLt.le tier tile unique pack precision
  have count : NodeDimensions.count M a i.val p=ord.size := NodeDimensions.exactCount room i
  let js := GlobalModeTape.tiers ord.size p
  have leaves := emissionBound (prefixCount js (p-1)) [ModeCursor.initial js (p-1)]
  rw [ModeCursor.stream] at leaves
  dsimp only
  rw [count]
  refine ⟨?_,leaves,levels ▸ bound⟩
  change keys.size*2^(i.val+1)*p≤_
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) i.isLt)).trans pack)
