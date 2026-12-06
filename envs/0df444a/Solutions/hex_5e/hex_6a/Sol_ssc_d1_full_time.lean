-- Prove2me | solution 1 for ssc_d1_full_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:57.537998+00:00
-- url     : https://prove2.me/submissions/ccfb3093-bb3d-4704-aff6-62dcc9709ea9

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Definitions.hex_10.hex_fa.Def_SscVisitClock
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Theorems.hex_d6.hex_86.Thm_ssc_d1_full_stack_trace
import Theorems.hex_c3.hex_2a.Thm_ssc_d1_root_adapter_values
import Theorems.hex_83.hex_4f.Thm_ssc_d1_recursive_machine_trace
import Theorems.hex_99.hex_7c.Thm_ssc_d1_root_stack_machine
import Theorems.hex_cc.hex_ad.Thm_ssc_d1_total_trace_time
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
attribute [local irreducible] RecursiveDriver.ordinary LeafBridge.work RootAdapters.params RootAdapters.first RootAdapters.final_

theorem solution (C A b vertexDegree : ℕ) (_hC : 0 < C) (_hA : 0 < A) (_hb : 0 < b)
    {q : ℕ} (evalM : Ssc.Machine q) :
    ∃ (q' : ℕ) (M : Ssc.Machine q') (c d : ℕ), 0 < c ∧
      ∀ (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I),
        Ssc.D1.Admissible C vertexDegree I → Ssc.D1.Evaluates evalM A b I entry →
        let word := Ssc.D1.encode I
        let size := I.s+word.length+2
        ∃ t : ℕ, Ssc.HaltsUsing M word (fun out => out = Ssc.D1.record I (Ssc.D1.value I entry))
          t (size^d) ∧
          (t:ℝ) ≤ (size:ℝ)^d * (2:ℝ)^((c:ℝ)*Ssc.cspExponent I.s) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  obtain ⟨switch,tree⟩ := ssc_d1_full_stack_trace C _hC
  obtain ⟨f,e,memory⟩ := VisitMemory.uniform C b
  obtain ⟨D,simulate⟩ := ssc_d1_recursive_machine_trace evalM alu
  obtain ⟨q',solver,power,physical⟩ := ssc_d1_root_stack_machine C switch e D alu evalM
  obtain ⟨c,d,positive,poly,total⟩ := ssc_d1_total_trace_time C A switch (power+1)
  refine ⟨q',solver,c,d,positive,?_⟩
  intro I entry adm evaluates word N
  have big : 2≤N := by dsimp [N]; omega
  obtain ⟨v,k,w,mon,levels,degree,dim,irr,coef,configured,ready,projected⟩ := ssc_d1_root_adapter_values C vertexDegree switch _hC I entry adm
  let R := N^f
  let B := N^e
  let cutoff := RootControl.threshold switch I.s I.edges
  let ctx := VisitGraph.ctx k cutoff (2^(v+1)) I w
  let root := VisitGraph.original I entry w mon k
  let arg := BranchSelection.node root 0 I.prec
  let start := NodeMoves.state (NodeFrame.initial arg) []
  let value := VisitGraph.answer root I.prec
  let last := ReturnStack.state 3 value []
  let top := VisitCharges.limit C I.s
  let base := ReachableLeaf.vertexWidth C A I.s+cutoff
  obtain ⟨bounds,Bpos,entryRoom,rawRoom,space⟩ := memory I v k degree levels.symm
  have params : (packed ctx.fields).length≤B := (VisitMemory.context (switch:=switch) I w adm.1 bounds).trans space
  have inv : VisitInvariants.At C root 0 I.prec := VisitInvariants.root adm
  have nfit := VisitInvariants.fits adm inv bounds (Nat.zero_le top)
  have bootRoom : start.length≤B := (FrameUsage.ordinary (FrameUsage.entry nfit) (by simp [FrameUsage.paid] : FrameUsage.paid R 0 []) (Nat.zero_le top)).trans space
  have valFit : value.length≤GridSpace.block R := (BlockWords.width _).le.trans (GridSpace.blockFit bounds.levels bounds.width nfit.precision)
  have endRoom : last.length≤B := (FrameUsage.terminal (top:=top) value valFit).trans space
  obtain ⟨n,count,trace⟩ := tree I entry w mon adm degree dim irr coef alu ssc_d1_tower_arithmetic R B bounds space
  have go : ReturnStack.flag start=[false] := by simp [start,NodeMoves.state,ReturnStack.flag]
  have done_ : ReturnStack.flag last=[] := by simp [last,ReturnStack.flag]
  have traced := simulate I entry w mon adm evaluates levels cutoff (2^(v+1)) B Bpos entryRoom params start last n trace
    (by simp [ContractTrace.route,go]) (by simp [ContractTrace.route,done_])
  obtain ⟨u,charge,tr⟩ := traced
  have price : u≤B^D*2^(base+Nat.clog 2 (n+1)+1) := charge.trans (VisitClock.allowance B D base n Bpos)
  unfold ContractTrace.bank at tr
  rw [go,done_] at tr
  have boot : RootAdapters.boot (word.flatMap symbolBits)=start := ready
  have config : RootAdapters.context C switch (word.flatMap symbolBits)=packed ctx.fields := configured
  have solve := physical I (base+Nat.clog 2 (n+1)+1) u last Bpos rawRoom (by rw [config]; exact params) (by rw [boot]; exact bootRoom) endRoom price
  rw [config,boot] at solve
  obtain ⟨t,time_,halt⟩ := solve tr
  have exact_ : RootControl.output (packed ctx.fields) last=record I (D1.value I entry) := projected
  rw [exact_] at halt
  refine ⟨t,VisitClock.tape halt (Nat.pow_le_pow_right (by omega) ((Nat.le_succ power).trans poly)),?_⟩
  have timed := time_.trans (VisitClock.double N power (base+Nat.clog 2 (n+1)) big)
  have thresh : cutoff=(if I.s≤switch then I.edges else leafThreshold I.s (Nat.clog 2 I.s)) := by
    unfold cutoff RootControl.threshold; rw [VisitInvariants.log adm.1]
  unfold base at timed
  rw [thresh] at timed
  exact total I.s N I.edges n t adm.1 big adm.2.2.2.2.2.1 count timed
