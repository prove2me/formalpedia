-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_birth_packet_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T12:16:19.814525+00:00
-- url     : https://prove2.me/submissions/665ef3ef-8c6b-461a-b4ab-92944625427f

import Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
import Theorems.hex_64.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_field_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private writeInitialBirthData from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private readInitialFields from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialBirthHeader from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialLabels from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialEdges from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialWriteEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem initialBirthImported_three_mul : (∀ (n : ℕ),
    3*n = n+n+n) :=
  scheduler_initial_emit_field_specifications.1

private theorem initialBirthImported_writeInitialLabels_correct : (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0)
    (stride : 0 < s.nr 12)
    (separate : ∀ i < 3*s.nr 50, ∀ j < 3*s.nr 50, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j),
    let ticks := 21*s.nr 50+7
    let t := (arithmeticStep (writeInitialLabels 0))^[ticks] s
    t.pc = (writeInitialLabels 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*s.nr 50) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*s.nr 50) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i < 3*s.nr 50, t.nm (s.nr 30+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < 3*s.nr 50, a ≠ s.nr 30+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ (∀ j, j ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr j = s.nr j)) :=
  scheduler_initial_emit_field_specifications.2.2.1

private theorem initialBirthImported_initialWriteEdge_preserves : (∀ (bank : ℕ → ℕ) (dst stride : ℕ) (row : Edge) (address : ℕ)
    (separate : ∀ k < 3, address ≠ dst+stride*k),
    initialWriteEdge bank dst stride row address = bank address) :=
  scheduler_initial_emit_field_specifications.2.2.2.1

private theorem initialBirthImported_initialWriteEdge_load : (∀ (bank : ℕ → ℕ) (dst stride : ℕ)
    (positive : 0 < stride) (row : Edge) (unit : row.weight = 1),
    initialReadEdge (initialWriteEdge bank dst stride row) dst stride = row) :=
  scheduler_initial_emit_field_specifications.2.2.2.2.1

private theorem initialBirthImported_writeInitialEdges_filter : (∀ (s : ArithmeticState) (rows : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (count : s.nr 50 = rows.length)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (stride : 0 < s.nr 12)
    (source : ∀ i e, rows[i]? = some e → initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ rows, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (sourceSeparate : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagSeparate : ∀ e ∈ rows, ∀ j, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*j),
    ∃ ticks ≤ (4*s.nr 2+29)*rows.length+1,
      let t := (arithmeticStep (writeInitialEdges 0))^[ticks] s
      let kept := rows.filter good
      t.pc = (writeInitialEdges 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*rows.length) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*kept.length) ∧
      t.nr 47 = s.nr 47+kept.length ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, kept[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ j < 3*kept.length, address ≠ s.nr 30+s.nr 12*j) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 8 = 0 ∧
      (∀ j, j = 2 ∨ 9 ≤ j →
        j ∉ ([13,14,15,28,30,47,48,50] : List ℕ) → t.nr j = s.nr j)) :=
  scheduler_initial_emit_field_specifications.2.2.2.2.2

private theorem initialBirthImported_birthRunBlocks : (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  scheduler_birth_install_specifications.2.1

private theorem initialBirthImported_relocateBranch_add : (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem writeInitialBirthHeader_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0) :
    let t := (arithmeticStep writeInitialBirthHeader)^[16] s
    let start := s.nr 30
    let stride := s.nr 12
    t.pc = 16 ∧ t.halted = false ∧ t.nr 30 = start+6*stride ∧ t.nr 49 = start+4*stride ∧
      t.nr 50 = s.nr 10 ∧ t.nr 47 = 0 ∧ t.nm =
        initialWriteEdge (initialWriteEdge s.nm start stride ⟨2,s.nr 27,0,1⟩)
          (start+3*stride) stride ⟨s.nr 10,0,0,1⟩ ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ∉ ([13,30,49,50,47] : List ℕ) → t.nr j = s.nr j) := by
  simp [writeInitialBirthHeader,arithmeticStep,Function.iterate_succ_apply',pc,live,zero,initialWriteEdge,
    two_mul,initialBirthImported_three_mul,show ∀ n : ℕ, 4*n = n+n+n+n by intro n; omega,
    show ∀ n : ℕ, 6*n = n+n+n+n+n+n by intro n; omega,Nat.add_assoc]
  intro j safe
  simp_all [Function.update_apply]

private theorem writeInitialLabels_shift (base other : ℕ) :
    (writeInitialLabels other).map (relocateBranch base) = writeInitialLabels (base+other) := by
  simp only [writeInitialLabels,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    initialBirthImported_relocateBranch_add,Nat.add_assoc]
  rfl

private theorem writeInitialLabels_relocate (base : ℕ) :
    (writeInitialLabels 0).map (relocateBranch base) = writeInitialLabels base := by
  simpa only [Nat.add_zero] using writeInitialLabels_shift base 0

private theorem writeInitialEdges_shift (base other : ℕ) :
    (writeInitialEdges other).map (relocateBranch base) = writeInitialEdges (base+other) := by
  simp only [writeInitialEdges,readInitialFields,List.map_cons,List.map_nil,List.map_append,List.map_map,
    Function.comp_def,initialBirthImported_relocateBranch_add,List.length_append,List.length_map,Nat.add_assoc]
  rfl

private theorem writeInitialEdges_relocate (base : ℕ) :
    (writeInitialEdges 0).map (relocateBranch base) = writeInitialEdges base := by
  simpa only [Nat.add_zero] using writeInitialEdges_shift base 0

private theorem writeInitialBirthData_relocate (base : ℕ) :
    (writeInitialBirthData 0).map (relocateBranch base) = writeInitialBirthData base := by
  have lengthAt (j : ℕ) : (writeInitialLabels j).length = (writeInitialLabels 0).length := by
    rw [← writeInitialLabels_relocate,List.length_map]
  simp [writeInitialBirthData,writeInitialBirthHeader,writeInitialLabels_shift,writeInitialEdges_shift,
    List.map_append,List.map_map,Function.comp_def,relocateBranch,initialBirthImported_relocateBranch_add,lengthAt,Nat.add_assoc]

private def initialBirthPrefix : List ArithmeticInstruction :=
  writeInitialBirthHeader ++ writeInitialLabels writeInitialBirthHeader.length ++ [.natAdd 50 11 8]

private theorem initialBirthPrefix_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0)
    (step : 0 < s.nr 12) (apart : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j) :
    let t := (arithmeticStep initialBirthPrefix)^[21*s.nr 10+24] s
    let dst := s.nr 30
    let stride := s.nr 12
    let tagged := initialWriteEdge (initialWriteEdge s.nm dst stride ⟨2,s.nr 27,0,1⟩)
      (dst+3*stride) stride ⟨s.nr 10,0,0,1⟩
    t.pc = initialBirthPrefix.length ∧ t.halted = false ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      t.nr 28 = s.nr 28+stride*(3*s.nr 10) ∧ t.nr 30 = dst+stride*(6+3*s.nr 10) ∧
      t.nr 49 = dst+4*stride ∧ t.nr 50 = s.nr 11 ∧ t.nr 47 = 0 ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i < 3*s.nr 10, t.nm (dst+stride*(6+i)) = s.nm (s.nr 28+stride*i)) ∧
      (∀ a, (∀ i < 3*s.nr 10, a ≠ dst+stride*(6+i)) → t.nm a = tagged a) ∧
      (∀ j, j ∉ ([8,9,13,25,28,30,47,49,50] : List ℕ) → t.nr j = s.nr j) := by
  let head := writeInitialBirthHeader
  let tail : List ArithmeticInstruction := [.natAdd 50 11 8]
  let h := (arithmeticStep head)^[16] s
  let u : ArithmeticState := {h with pc := 0}
  let k := 21*s.nr 10+7
  let c := (arithmeticStep (writeInitialLabels 0))^[k] u
  let tagged := initialWriteEdge (initialWriteEdge s.nm (s.nr 30) (s.nr 12) ⟨2,s.nr 27,0,1⟩)
    (s.nr 30+3*s.nr 12) (s.nr 12) ⟨s.nr 10,0,0,1⟩
  obtain ⟨hPC,hLive,hDst,patch,num,none,hMem,hReal,hRegs,hKeep⟩ := writeInitialBirthHeader_correct s pc live zero
  have hStep : u.nr 12 = s.nr 12 := hKeep 12 (by decide)
  have hSrc : u.nr 28 = s.nr 28 := hKeep 28 (by decide)
  have labelCell (i : ℕ) : u.nr 30+u.nr 12*i = s.nr 30+s.nr 12*(6+i) := by
    rw [show u.nr 30 = _ from hDst,hStep]
    ring
  have labelCount : u.nr 50 = s.nr 10 := num
  have copy := initialBirthImported_writeInitialLabels_correct u rfl hLive ((hKeep 8 (by decide)).trans zero)
      (by rw [hStep]; exact step)
      (fun i _ j _ => by rw [labelCell,hSrc,hStep]; exact apart _ _)
  dsimp only at copy
  rw [labelCount] at copy
  obtain ⟨cPC,cLive,source,dest,cReal,cRegs,stored,framed,cZero,cOne,cKeep⟩ := copy
  rw [hSrc,hStep] at source
  have pointer : c.nr 30 = s.nr 30+s.nr 12*(6+3*s.nr 10) := by
    rw [show c.nr 30 = _ from dest,labelCell]
  have rootMem (i : ℕ) : u.nm (s.nr 28+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i) := by
    rw [show u.nm = tagged from hMem]
    unfold tagged
    rw [initialBirthImported_initialWriteEdge_preserves]
    · exact initialBirthImported_initialWriteEdge_preserves _ _ _ _ _ (fun j _ => apart i j)
    · intro j _
      have row : s.nr 30+3*s.nr 12+s.nr 12*j = s.nr 30+s.nr 12*(3+j) := by ring
      rw [row]
      exact apart _ _
  have link : (arithmeticStep initialBirthPrefix)^[k+16] s = shiftPC head.length c := by
    have relocate := initialBirthImported_birthRunBlocks head (writeInitialLabels 0) tail s 16 k hLive hPC (show c.halted = false from cLive)
    simpa only [initialBirthPrefix,head,tail,writeInitialLabels_relocate,c,u] using relocate
  have word : initialBirthPrefix[head.length+(writeInitialLabels 0).length]? = some (.natAdd 50 11 8) := by
    have len : (writeInitialLabels head.length).length = (writeInitialLabels 0).length := by
      rw [← writeInitialLabels_relocate,List.length_map]
    simp [initialBirthPrefix,head,len,List.append_assoc,List.getElem?_append_right]
  have inputEdges : c.nr 11 = s.nr 11 := (cKeep 11 (by decide)).trans (hKeep 11 (by decide))
  have headCell : c.nr 49 = s.nr 30+4*s.nr 12 := (cKeep 49 (by decide)).trans patch
  have empty : c.nr 47 = 0 := (cKeep 47 (by decide)).trans none
  have loc : (writeInitialLabels head.length).length = (writeInitialLabels 0).length := by
    rw [← writeInitialLabels_relocate,List.length_map]
  dsimp only
  rw [show 21*s.nr 10+24 = (k+16)+1 from rfl,Function.iterate_succ_apply',link]
  have finalPC : (shiftPC head.length c).pc = head.length+(writeInitialLabels 0).length :=
    congrArg (head.length+·) cPC
  have liveAt : (shiftPC head.length c).halted = false := cLive
  have last : arithmeticStep initialBirthPrefix (shiftPC head.length c) =
      {c with pc := initialBirthPrefix.length,nr := Function.update c.nr 50 (s.nr 11)} := by
    have edgesAt : (shiftPC head.length c).nr 11 = s.nr 11 := inputEdges
    have zeroAt : (shiftPC head.length c).nr 8 = 0 := cZero
    simp only [arithmeticStep,liveAt,Bool.false_eq_true,if_false,finalPC,word,edgesAt,zeroAt,Nat.add_zero]
    have length : initialBirthPrefix.length = head.length+(writeInitialLabels 0).length+1 := by
      simp only [initialBirthPrefix,← show head = writeInitialBirthHeader from rfl,List.length_append,loc,List.length_singleton]
    change ({c with
      pc := head.length+(writeInitialLabels 0).length+1
      nr := Function.update c.nr 50 (s.nr 11)
      halted := false} : ArithmeticState) = _
    rw [length,show c.halted = false from cLive]
  rw [last]
  have stays (j : ℕ) (ne : j ≠ 50) : (Function.update c.nr 50 (s.nr 11)) j = c.nr j :=
    Function.update_of_ne ne _ _
  refine ⟨rfl,cLive,?_,?_,?_,?_,?_,?_,?_,cReal.trans hReal,cRegs.trans hRegs,?_,?_,?_⟩
  · exact (stays 8 (by decide)).trans cZero
  · exact (stays 9 (by decide)).trans cOne
  · exact (stays 28 (by decide)).trans source
  · exact (stays 30 (by decide)).trans pointer
  · exact (stays 49 (by decide)).trans headCell
  · simp
  · exact (stays 47 (by decide)).trans empty
  · intro i hi
    rw [← labelCell]
    have value : c.nm (u.nr 30+u.nr 12*i) = u.nm (s.nr 28+s.nr 12*i) := by
      simpa only [hSrc,hStep] using stored i hi
    exact value.trans (rootMem i)
  · intro a exclude
    have aNot : ∀ i < 3*s.nr 10, a ≠ u.nr 30+u.nr 12*i := by
      intro i hi
      rw [labelCell]
      exact exclude i hi
    exact (framed a aNot).trans (congrFun hMem a)
  · intro j safe
    have no (i : ℕ) (inside : i ∈ ([8,9,13,25,28,30,47,49,50] : List ℕ)) : j ≠ i := fun eq =>
      safe (eq.symm ▸ inside)
    have readOnly : c.nr j = s.nr j :=
      (cKeep j (by simp [no 8 (by decide),no 9 (by decide),no 13 (by decide),no 25 (by decide),
        no 28 (by decide),no 30 (by decide)])).trans
        (hKeep j (by simp [no 13 (by decide),no 30 (by decide),no 49 (by decide),no 50 (by decide),no 47 (by decide)]))
    simpa [Function.update_of_ne (no 50 (by decide))] using readOnly

private theorem initialTriplet_rebase {a b : ℕ → ℕ} {dst src stride : ℕ}
    (same : ∀ j < 3, a (dst+stride*j) = b (src+stride*j)) :
    initialReadEdge a dst stride = initialReadEdge b src stride := by
  simp [initialReadEdge,show a dst = b src by simpa using same 0 (by decide),
    show a (dst+stride) = b (src+stride) by simpa using same 1 (by decide),
    show a (dst+2*stride) = b (src+2*stride) by simpa [Nat.mul_comm] using same 2 (by decide)]

private theorem initialTriplet_eq {a b : ℕ → ℕ} {dst stride : ℕ}
    (same : ∀ j < 3, a (dst+stride*j) = b (dst+stride*j)) :
    initialReadEdge a dst stride = initialReadEdge b dst stride :=
  initialTriplet_rebase same

set_option maxHeartbeats 800000 in
private theorem writeInitialBirthData_correct (s : ArithmeticState) (labels edges : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0) (positive : 0 < s.nr 12)
    (parents : s.nr 10 = labels.length) (nrEdges : s.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*i) :
    let packet := initialBirthPacket (s.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.nr 2+35)*(2+labels.length+edges.length),
      let t := (arithmeticStep (writeInitialBirthData 0))^[ticks] s
      t.pc = (writeInitialBirthData 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*(labels.length+edges.length)) ∧
      t.nr 30 = s.nr 30+s.nr 12*(3*packet.length) ∧ t.nr 62 = s.nr 62+packet.length ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, packet[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.nr 30+s.nr 12*i) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.nr j = s.nr j) := by
  let a := 21*s.nr 10+24
  let q := (arithmeticStep initialBirthPrefix)^[a] s
  let u : ArithmeticState := {q with pc := 0}
  let L := labels.length
  let keep := edges.filter good
  let packet := initialBirthPacket (s.nr 27) labels keep
  let tagged := initialWriteEdge (initialWriteEdge s.nm (s.nr 30) (s.nr 12) ⟨2,s.nr 27,0,1⟩)
    (s.nr 30+3*s.nr 12) (s.nr 12) ⟨s.nr 10,0,0,1⟩
  obtain ⟨pos,alive,qZero,qOne,src,dst,patch,nr50,empty,real,regs,labelBank,framing,control⟩ :=
    initialBirthPrefix_correct s pc live zero positive apart
  have stride : u.nr 12 = s.nr 12 := control 12 (by decide)
  have bits : u.nr 2 = s.nr 2 := control 2 (by decide)
  have flagContext : u.nr 46 = s.nr 46 := control 46 (by decide)
  have floor : u.nr 56 = s.nr 56 := control 56 (by decide)
  have srcCell (i : ℕ) : u.nr 28+u.nr 12*i = s.nr 28+s.nr 12*(3*L+i) := by
    rw [show u.nr 28 = _ from src,stride,parents]; dsimp [L]; ring
  have dstCell (i : ℕ) : u.nr 30+u.nr 12*i = s.nr 30+s.nr 12*(6+3*L+i) := by
    rw [show u.nr 30 = _ from dst,stride,parents]; dsimp [L]; ring
  have preserve (address : ℕ) (away : ∀ i, address ≠ s.nr 30+s.nr 12*i) : u.nm address = s.nm address := by
    rw [show u.nm address = tagged address from framing address (fun i _ => away (6+i))]
    unfold tagged
    rw [initialBirthImported_initialWriteEdge_preserves]
    · exact initialBirthImported_initialWriteEdge_preserves _ _ _ _ _ (fun j _ => away j)
    · intro i _
      rw [show s.nr 30+3*s.nr 12+s.nr 12*i = s.nr 30+s.nr 12*(3+i) by ring]
      exact away (3+i)
  have edgeRead (i : ℕ) (e : Edge) (seen : edges[i]? = some e) :
      initialReadEdge u.nm (u.nr 28+u.nr 12*(3*i)) (u.nr 12) = e := by
    rw [srcCell,stride,show 3*L+3*i = 3*(L+i) by ring]
    refine (initialTriplet_eq (fun j _ => preserve _ (fun k => ?_))).trans (data (L+i) e ?_)
    · rw [show s.nr 28+s.nr 12*(3*(L+i))+s.nr 12*j = s.nr 28+s.nr 12*(3*(L+i)+j) by ring]
      exact apart _ _
    · rwa [List.getElem?_append_right (by dsimp [L]; omega),Nat.add_sub_cancel_left]
  obtain ⟨k,used,edgePC,edgeLive,source,dest,tally,edgeReal,edgeRegs,stored,edgeFrame,edgeSlot,edgeZero,edgeKeep⟩ :=
    initialBirthImported_writeInitialEdges_filter u edges good rfl alive (nr50.trans nrEdges) qZero qOne (by rwa [stride])
      edgeRead
      (by intro e member; rw [bits,flagContext,floor,preserve _ (fun i => flagApart e member i)]; exact flags e member)
      (fun i j => by rw [srcCell,dstCell]; exact apart _ _)
      (by intro e member i; rw [bits,flagContext,floor,dstCell]; exact flagApart e member _)
  let v := (arithmeticStep (writeInitialEdges 0))^[k] u
  let patchCode : List ArithmeticInstruction :=
    [.natStore 49 47,.natAdd 62 62 10,.natAdd 62 62 47,.natConst 8 2,.natAdd 62 62 8]
  let placed := initialBirthPrefix.length+(writeInitialEdges 0).length
  let endBank := Function.update v.nm (s.nr 30+4*s.nr 12) keep.length
  have afterLabels : v.nr 49 = s.nr 30+4*s.nr 12 := (edgeKeep 49 (by decide) (by decide)).trans patch
  have keptCount : v.nr 47 = keep.length := by rw [show v.nr 47 = _ from tally,show u.nr 47 = 0 from empty,Nat.zero_add]
  have parentCount : v.nr 10 = L := (edgeKeep 10 (by decide) (by decide)).trans ((control 10 (by decide)).trans parents)
  have priorCount : v.nr 62 = s.nr 62 := (edgeKeep 62 (by decide) (by decide)).trans (control 62 (by decide))
  have layout : writeInitialBirthData 0 =
      (initialBirthPrefix ++ (writeInitialEdges 0).map (relocateBranch initialBirthPrefix.length)) ++ patchCode := by
    rw [writeInitialEdges_relocate]
    simp only [initialBirthPrefix,patchCode,writeInitialBirthData,List.length_append,List.length_singleton,
      Nat.zero_add,Nat.add_assoc,List.append_assoc]
  have linked : (arithmeticStep (writeInitialBirthData 0))^[k+a] s = shiftPC initialBirthPrefix.length v := by
    rw [layout]
    exact initialBirthImported_birthRunBlocks initialBirthPrefix (writeInitialEdges 0) patchCode s a k alive pos edgeLive
  let result : ArithmeticState := {v with
    pc := placed+5
    nm := endBank
    nr := Function.update (Function.update v.nr 8 2) 62 (s.nr 62+packet.length)}
  have tailRun : (arithmeticStep (writeInitialBirthData 0))^[5] (shiftPC initialBirthPrefix.length v) = result := by
    have fetch (i : ℕ) (hi : i < 5) : (writeInitialBirthData 0)[placed+i]? = patchCode[i]? := by
      have length : (initialBirthPrefix ++ (writeInitialEdges 0).map (relocateBranch initialBirthPrefix.length)).length =
          placed := by simp only [placed,List.length_append,List.length_map]
      rw [layout,List.getElem?_append_right (by rw [length]; omega),length,Nat.add_sub_cancel_left]
    have atTail : (shiftPC initialBirthPrefix.length v).pc = placed :=
      congrArg (initialBirthPrefix.length+·) edgePC
    have vLive : (shiftPC initialBirthPrefix.length v).halted = false := edgeLive
    have len : packet.length = 2+L+keep.length := by simp [packet,initialBirthPacket,L]; omega
    have pointer : (shiftPC initialBirthPrefix.length v).nr 49 = s.nr 30+4*s.nr 12 := afterLabels
    have tallyAt : (shiftPC initialBirthPrefix.length v).nr 47 = keep.length := keptCount
    have parentsAt : (shiftPC initialBirthPrefix.length v).nr 10 = L := parentCount
    have beforeCount : (shiftPC initialBirthPrefix.length v).nr 62 = s.nr 62 := priorCount
    have op0 : (writeInitialBirthData 0)[placed]? = some (.natStore 49 47) := fetch 0 (by decide)
    have op1 : (writeInitialBirthData 0)[placed+1]? = some (.natAdd 62 62 10) := fetch 1 (by decide)
    have op2 : (writeInitialBirthData 0)[placed+2]? = some (.natAdd 62 62 47) := fetch 2 (by decide)
    have op3 : (writeInitialBirthData 0)[placed+3]? = some (.natConst 8 2) := fetch 3 (by decide)
    have op4 : (writeInitialBirthData 0)[placed+4]? = some (.natAdd 62 62 8) := fetch 4 (by decide)
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,arithmeticStep,vLive,Bool.false_eq_true,
      if_false,atTail,op0,op1,op2,op3,op4,pointer,tallyAt,parentsAt,beforeCount,Function.update_self,
      Function.update_of_ne (by decide : (47 : ℕ) ≠ 62),Function.update_of_ne (by decide : (62 : ℕ) ≠ 8)]
    change ({v with
      pc := placed+5
      nm := endBank
      halted := false
      nr := Function.update (Function.update (Function.update (Function.update v.nr 62 (s.nr 62+L)) 62
        (s.nr 62+L+keep.length)) 8 2) 62 (s.nr 62+L+keep.length+2)} : ArithmeticState) = result
    have vAlive : v.halted = false := edgeLive
    have size : s.nr 62+L+keep.length+2 = s.nr 62+packet.length := by omega
    simp only [result,vAlive,size]
    congr 1
    funext j
    by_cases eq : j = 62 <;> simp [Function.update_apply,eq]
  have executed : (arithmeticStep (writeInitialBirthData 0))^[5+(k+a)] s = result := by
    rw [Function.iterate_add_apply,linked,tailRun]
  have packetLen : packet.length = 2+L+keep.length := by simp [packet,initialBirthPacket,L]; omega
  have unchanged (address : ℕ) (outside : ∀ i < 3*packet.length, address ≠ s.nr 30+s.nr 12*i) :
      endBank address = s.nm address := by
    change Function.update v.nm (s.nr 30+4*s.nr 12) keep.length address = _
    rw [Function.update_of_ne (by simpa [Nat.mul_comm] using outside 4 (by rw [packetLen]; omega))]
    rw [edgeFrame address (fun j hj => by
      have small : j < 3*keep.length := hj
      rw [dstCell]
      exact outside _ (by rw [packetLen]; omega))]
    rw [framing address (fun i hi => by
      have small : i < 3*L := by change i < 3*s.nr 10 at hi; rwa [parents] at hi
      exact outside (6+i) (by rw [packetLen]; omega))]
    rw [initialBirthImported_initialWriteEdge_preserves]
    · exact initialBirthImported_initialWriteEdge_preserves _ _ _ _ _ (fun i hi => outside i (by rw [packetLen]; omega))
    · intro i hi
      rw [show s.nr 30+3*s.nr 12+s.nr 12*i = s.nr 30+s.nr 12*(3+i) by ring]
      exact outside (3+i) (by rw [packetLen]; omega)
  refine ⟨5+(k+a),?_,?_⟩
  · rw [bits] at used
    dsimp [a]
    rw [parents]
    nlinarith
  · rw [executed]
    refine ⟨?_,edgeLive,?_,?_,by simp [result] <;> rfl,edgeReal.trans real,edgeRegs.trans regs,?_,unchanged,
      ?_,?_,?_⟩
    · change placed+5 = (writeInitialBirthData 0).length
      simp only [layout,placed,List.length_append,List.length_map,show patchCode.length = 5 from rfl]
    · change v.nr 28 = _
      rw [show v.nr 28 = _ from source,srcCell]
      ring
    · change v.nr 30 = _
      rw [show v.nr 30 = _ from dest,dstCell,packetLen]
      ring
    · intro i e visible
      have beforePatch (j : ℕ) (hj : j < 3) (safe : 3*i+j ≠ 4) :
          endBank (s.nr 30+s.nr 12*(3*i+j)) = v.nm (s.nr 30+s.nr 12*(3*i+j)) := by
        refine Function.update_of_ne ?_ _ _
        intro same
        have scaled : s.nr 30+s.nr 12*(3*i+j) = s.nr 30+s.nr 12*4 :=
          same.trans (by rw [Nat.mul_comm 4])
        exact safe (Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel scaled))
      have labelBankAt (j : ℕ) (hj : j < 6+3*L) :
          v.nm (s.nr 30+s.nr 12*j) = u.nm (s.nr 30+s.nr 12*j) := by
        apply edgeFrame
        intro p hp eq
        rw [dstCell] at eq
        have same := Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel eq)
        omega
      cases i with
      | zero =>
        have row : e = ⟨2,s.nr 27,0,1⟩ := by simpa [packet,initialBirthPacket] using visible.symm
        subst e
        have label : initialReadEdge u.nm (s.nr 30) (s.nr 12) = ⟨2,s.nr 27,0,1⟩ := by
          let header := initialWriteEdge s.nm (s.nr 30) (s.nr 12) ⟨2,s.nr 27,0,1⟩
          refine (initialTriplet_eq (b := header) fun j hj => ?_).trans
            (initialBirthImported_initialWriteEdge_load s.nm (s.nr 30) (s.nr 12) positive ⟨2,s.nr 27,0,1⟩ rfl)
          rw [framing _ (fun i hi eq => by
            have same := Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel eq); omega)]
          apply initialBirthImported_initialWriteEdge_preserves
          intro i hi equal
          have eq : s.nr 30+3*s.nr 12+s.nr 12*i = s.nr 30+s.nr 12*(3+i) := by ring
          rw [eq] at equal
          have same := Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel equal)
          omega
        change initialReadEdge endBank (s.nr 30) (s.nr 12) = _
        refine (initialTriplet_eq fun j hj => ?_).trans label
        have kept : endBank (s.nr 30+s.nr 12*j) = v.nm (s.nr 30+s.nr 12*j) := by
          simpa only [Nat.mul_zero,Nat.zero_add] using beforePatch j hj (by omega)
        exact kept.trans (labelBankAt j (by omega))
      | succ i =>
        cases i with
        | zero =>
          have row : e = ⟨L,keep.length,0,1⟩ := by simpa [packet,initialBirthPacket,L] using visible.symm
          subst e
          have atDimensions : initialReadEdge u.nm (s.nr 30+3*s.nr 12) (s.nr 12) = ⟨L,0,0,1⟩ := by
            let header := initialWriteEdge s.nm (s.nr 30) (s.nr 12) ⟨2,s.nr 27,0,1⟩
            let dimensions := initialWriteEdge header (s.nr 30+3*s.nr 12) (s.nr 12) ⟨L,0,0,1⟩
            refine (initialTriplet_eq (b := dimensions) fun j hj => ?_).trans
              (initialBirthImported_initialWriteEdge_load header (s.nr 30+3*s.nr 12) (s.nr 12) positive ⟨L,0,0,1⟩ rfl)
            rw [show s.nr 30+3*s.nr 12+s.nr 12*j = s.nr 30+s.nr 12*(3+j) by ring]
            have untouched := framing (s.nr 30+s.nr 12*(3+j)) (fun k hk => by
              intro eq
              have same := Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel eq)
              omega)
            simpa only [dimensions,header,L,← parents] using untouched
          simp only [initialReadEdge,Edge.mk.injEq] at atDimensions
          change initialReadEdge endBank (s.nr 30+s.nr 12*3) (s.nr 12) = _
          have left : endBank (s.nr 30+s.nr 12*3) = L := by
            rw [show s.nr 30+s.nr 12*3 = s.nr 30+3*s.nr 12 by ring]
            have untouched : endBank (s.nr 30+3*s.nr 12) = u.nm (s.nr 30+3*s.nr 12) := by
              simpa [Nat.mul_comm] using (beforePatch 0 (by decide) (by decide)).trans (labelBankAt 3 (by omega))
            exact untouched.trans atDimensions.1
          have middle : endBank (s.nr 30+s.nr 12*3+s.nr 12) = keep.length := by
            rw [show s.nr 30+s.nr 12*3+s.nr 12 = s.nr 30+4*s.nr 12 by ring]
            exact Function.update_self ..
          have right : endBank (s.nr 30+s.nr 12*3+2*s.nr 12) = 0 := by
            have address : s.nr 30+s.nr 12*3+2*s.nr 12 = s.nr 30+s.nr 12*5 := by ring
            rw [address]
            have untouched := (beforePatch 2 (by decide) (by decide)).trans (labelBankAt 5 (by omega))
            have bank : u.nm (s.nr 30+s.nr 12*5) = 0 := by
              rw [show s.nr 30+s.nr 12*5 = s.nr 30+3*s.nr 12+2*s.nr 12 by ring]
              exact atDimensions.2.2.1
            exact untouched.trans bank
          simp only [initialReadEdge,left,middle,right]
        | succ i =>
          have visiblePayload : (labels++keep)[i]? = some e := visible
          by_cases first : i < L
          · have labelAt : labels[i]? = some e := by rwa [List.getElem?_append_left first] at visiblePayload
            have reads := data i e (by rw [List.getElem?_append_left first]; exact labelAt)
            refine (initialTriplet_rebase (src := s.nr 28+s.nr 12*(3*i)) fun j hj => ?_).trans reads
            change endBank (s.nr 30+s.nr 12*(3*(i+1+1))+s.nr 12*j) = _
            have idx : s.nr 30+s.nr 12*(3*(i+1+1))+s.nr 12*j = s.nr 30+s.nr 12*(6+3*i+j) := by ring
            have untouched := beforePatch j hj (by omega)
            rw [show 3*(i+1+1)+j = 6+3*i+j by omega] at untouched
            rw [idx,untouched]
            rw [labelBankAt _ (by omega),show 6+3*i+j = 6+(3*i+j) by omega,
              labelBank (3*i+j) (by rw [parents]; omega)]
            congr 1
            ring
          · have inEdges : keep[i-L]? = some e := by rwa [List.getElem?_append_right (by dsimp [L] at *; omega)] at visiblePayload
            have read := stored (i-L) e inEdges
            rw [dstCell,stride] at read
            have index : 6+3*L+3*(i-L) = 3*(i+1+1) := by omega
            rw [index] at read
            refine (initialTriplet_eq fun j hj => ?_).trans read
            apply Function.update_of_ne
            intro eq
            have same : 3*(i+1+1)+j = 4 := by
              have flatten : s.nr 30+s.nr 12*(3*(i+1+1))+s.nr 12*j = s.nr 30+s.nr 12*(3*(i+1+1)+j) := by ring
              rw [flatten] at eq
              apply Nat.eq_of_mul_eq_mul_left positive
              apply Nat.add_left_cancel (n := s.nr 30)
              simpa only [Nat.mul_comm 4 (s.nr 12)] using eq
            omega
    · simpa [result] using edgeSlot.trans (control 1 (by decide))
    · simpa [result] using (edgeKeep 9 (by decide) (by decide)).trans qOne
    · intro j member
      simp at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simpa [result] using (edgeKeep _ (by decide) (by decide)).trans (control _ (by decide))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private writeInitialBirthData from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ {a b : ℕ → ℕ} {dst stride : ℕ}
    (same : ∀ j < 3, a (dst+stride*j) = b (dst+stride*j)),
    initialReadEdge a dst stride = initialReadEdge b dst stride) ∧
  (∀ (base : ℕ),
    (writeInitialBirthData 0).map (relocateBranch base) = writeInitialBirthData base) ∧
  (∀ (s : ArithmeticState) (labels edges : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0) (positive : 0 < s.nr 12)
    (parents : s.nr 10 = labels.length) (nrEdges : s.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*i),
    let packet := initialBirthPacket (s.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.nr 2+35)*(2+labels.length+edges.length),
      let t := (arithmeticStep (writeInitialBirthData 0))^[ticks] s
      t.pc = (writeInitialBirthData 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*(labels.length+edges.length)) ∧
      t.nr 30 = s.nr 30+s.nr 12*(3*packet.length) ∧ t.nr 62 = s.nr 62+packet.length ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, packet[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.nr 30+s.nr 12*i) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.nr j = s.nr j)) :=
  ⟨@initialTriplet_eq, @writeInitialBirthData_relocate, @writeInitialBirthData_correct⟩

#print axioms solution
