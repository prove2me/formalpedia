-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_query_side_requests
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:38.207101+00:00
-- url     : https://prove2.me/submissions/261972e8-d655-4be4-b80b-73ba4390b959

import Definitions.hex_f6.hex_b0.Def_DynApproxIdx_Main_NativeSideRequestInput
import Theorems.hex_2a.hex_95.Thm_DynApproxIdx_Main_native_prepare_substring_pass_input
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeSubstringPassInput NativeNumericFormation
open NativeSideRequestInput
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

private theorem toPackets {w : ℕ} (width : ℕ→ℕ) (side : ℕ→Bool) (xs : List Packet) (p : ℕ) (m : ℕ→BitVec w)
    (rows : wordsAt (fun i=>(m i).toNat) p (data .runs width side xs)) :
    NativeAllQuerySides.packAt m p (xs.map Prod.fst) := by
  induction xs generalizing p with
  | nil=>trivial
  | cons x xs ih=>
    have h0 : 0<(data .runs width side (x::xs)).length := by simp [data,payload]
    refine ⟨?_,ih (p+3) ?_⟩
    · simpa [data,payload] using rows 0 h0
    · intro i hi
      have ht : 3+i < (data .runs width side (x::xs)).length := by simp [data,payload] at hi ⊢;omega
      rw [Nat.add_assoc,rows (3+i) ht]
      rw [show 3+i=Nat.succ (Nat.succ (Nat.succ i)) by omega];rfl

private theorem fills (g : Plan) (width : ℕ→ℕ) (s : NatState) (plan : Input g width s) :
    g.ready width (fun i=>decide (s.mem (g.sideBase+i)=1)) s := by
  obtain ⟨ww,bb,r30,r29,r33,r32,r35,L,R,E,F,planes⟩:=plan
  refine ⟨ww,bb,r30,r29,r33,r32,r35,L,R,E,F,?_⟩
  intro b hit
  obtain ⟨eq,bounded⟩:=planes b hit
  refine ⟨eq,?_⟩
  have two : s.mem (g.sideBase+b.1)=0 ∨ s.mem (g.sideBase+b.1)=1 := by omega
  rcases two with zero | one
  · simp [flag,zero]
  · simp [flag,one]

theorem solution : NativeSideRequestInput.Spec := by
  intro σ w g width s P ω pc c layout input wide here entry match_
  let side:=fun i=>decide (s.mem (g.sideBase+i)=1)
  have ok : g.ready width side s := fills g width s input
  obtain ⟨k,u,kt,act,cur,arr,ui,uo,frame⟩:=native_prepare_substring_pass_input.1 .runs (cap σ) g width side s layout ok
  have room : NativeSideRequestInput.program.room := native_prepare_substring_pass_input.2.1 .runs
  obtain ⟨m,mt,pcEnd,link,inside,peak⟩:=
    native_command_link NativeSideRequestInput.program room σ w wide s u k act P ω pc c entry here match_
  let d:=run P ω c m
  have lo : 128 ≤ g.dst := by obtain ⟨wlo,whi,_,_,_,_,_,_,_,_⟩:=layout;omega
  have packetWords : wordsAt (fun i=>(d.mem i).toNat) g.dst (data .runs width side g.items) := by
    intro i hi
    exact (link.mem _ (.inr (by omega))).trans (arr i hi)
  have keep (j : ℕ) (r : Outside 64 j) (nr:j∉({30,33,35} : Finset ℕ)) (gap:j < g.dst ∨ g.dst+3*g.items.length ≤ j) :
      d.mem j=c.mem j := by
    apply BitVec.eq_of_toNat_eq
    exact (link.mem _ r).trans ((frame j nr gap).trans (match_.mem _ r).symm)
  exact ⟨m,mt.trans (Nat.mul_le_mul_left _ kt),pcEnd,(link.mem _ (.inl (by decide))).trans cur,toPackets _ _ _ _ _ packetWords,
    link.input.trans (ui.trans match_.input.symm),link.output.trans (uo.trans match_.output.symm),
    fun j tiny nr=>keep j (.inl tiny) nr (.inl (by omega)),
    fun j hi gap=>keep j (.inr hi) (by simp;omega) gap,fun j hj=>(inside j hj).2.2,peak⟩
