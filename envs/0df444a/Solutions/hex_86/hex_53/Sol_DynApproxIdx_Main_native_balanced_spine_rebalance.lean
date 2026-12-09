-- Prove2me | solution 1 for DynApproxIdx.Main.native_balanced_spine_rebalance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:36:25.522325+00:00
-- url     : https://prove2.me/submissions/367ee963-e416-4f45-bb28-092e4da8c4e7

import Definitions.hex_f8.hex_34.Def_DynApproxIdx_Main_NativeSpineRebalance
import Theorems.hex_6e.hex_3b.Thm_DynApproxIdx_Main_native_signature_assembly
import Theorems.hex_3d.hex_5a.Thm_DynApproxIdx_Main_native_balanced_node_construction

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM

private def initial (a : Sides) (z : Fragment) (r : ℕ) : PointerSlot :=
  if r=20 then match z with | .one x | .two x _ => .tree (encode x)
  else if r=21 then match z with | .one _ => .nil | .two _ y => .tree (encode y)
  else if r=26 then match a with | .one x | .two x _ => .tree (encode x)
  else if r=27 then match a with | .one _ => .unused | .two _ y => .tree (encode y)
  else .unused

private theorem tracked {B R top s} (a : Sides) (z : Fragment) (sa : sidesPlaced B R top s a)
    (sz : packPlaced B R top s z) : TableHolds B R top s (initial a z) := by
  intro r _ _
  by_cases a20 : r=20
  · subst r;cases z <;> exact sz.1
  by_cases a21 : r=21
  · subst r;cases z <;> exact sz.2
  by_cases a26 : r=26
  · subst r;cases a with | one x => exact sa | two x y => exact sa.1
  by_cases a27 : r=27
  · subst r;cases a with | one x => trivial | two x y => exact sa.2
  simp [initial,a20,a21,a26,a27,PointerSlot.holds]

private def trackedPack (T : PointerTable) : Fragment → Prop
  | .one x => T 20=.tree (encode x) ∧ T 21=.nil
  | .two x y => T 20=.tree (encode x) ∧ T 21=.tree (encode y)
private theorem outputs (rev : Bool) (a : Sides) (z : Fragment) :
    trackedPack (Assembly.run (initial a z) (mergePlan rev a.isTwo (fragTwo z))) (merged rev a z) := by
  cases rev <;> cases a <;> cases z <;> exact ⟨rfl,rfl⟩
private theorem correct {B R top s T} (z : Fragment) (v : TableHolds B R top s T) (p : trackedPack T z) : packPlaced B R top s z := by
  have t := v 20 (by decide) (by decide)
  have u := v 21 (by decide) (by decide)
  cases z <;> rw [p.1] at t <;> rw [p.2] at u <;> exact ⟨t,u⟩
private theorem logical {h} (rev : Bool) (a : Sides) (z : Fragment) (g : a.good h) (p : z.good orderOps h) :
    (merged rev a z).good orderOps (h+1) ∧ fragWeight (merged rev a z)=a.weight+fragWeight z := by
  cases a <;> cases z <;> cases rev <;> simp only [Sides.good,Pack.good] at g p <;>
    constructor
  all_goals first | exact Good.two g p | exact Good.two p g | exact Good.three g p.1 p.2 |
    exact Good.three p.2 p.1 g | exact Good.three g.1 g.2 p | exact Good.three p g.2 g.1 |
    exact ⟨Good.two g.1 g.2,Good.two p.1 p.2⟩ | exact ⟨Good.two g.2 g.1,Good.two p.2 p.1⟩ |
    simp [merged,pairAt,tripleAt,fragWeight,Sides.weight,pair,triple,Tree.count] <;> omega
private theorem fits {R h} (rev : Bool) (a : Sides) (z : Fragment) (deg : 3<R) (height : h<R)
    (width : a.weight+fragWeight z<R) (ag : a.good h) (zg : z.good orderOps h) :
    Assembly.valid R (initial a z) (mergePlan rev a.isTwo (fragTwo z)) := by
  cases a with
  | one a =>
    cases z with
    | one z =>
      obtain ⟨ha,_,wa⟩ := native_balanced_node_construction.2.1 h a ag
      obtain ⟨hz,_,wz⟩ := native_balanced_node_construction.2.1 h z zg
      change a.count + (z.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,pairAction,Assembly.valid,NodeAction.valid,NodeAction.dest,
        initial,ha,wa, hz,wz] <;> omega
    | two z y =>
      obtain ⟨ha,_,wa⟩ := native_balanced_node_construction.2.1 h a ag
      obtain ⟨hz,_,wz⟩ := native_balanced_node_construction.2.1 h z zg.1
      obtain ⟨hy,_,wy⟩ := native_balanced_node_construction.2.1 h y zg.2
      change a.count + (z.count + y.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,tripleActions,Assembly.valid,NodeAction.valid,NodeAction.dest,
        NodeAction.next,initial,Function.update,Bin.raw,Shape.entries,ha,wa, hz,wz, hy,wy] <;> omega
  | two a b =>
    cases z with
    | one z =>
      obtain ⟨ha,_,wa⟩ := native_balanced_node_construction.2.1 h a ag.1
      obtain ⟨hb,_,wb⟩ := native_balanced_node_construction.2.1 h b ag.2
      obtain ⟨hz,_,wz⟩ := native_balanced_node_construction.2.1 h z zg
      change a.count + b.count + (z.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,tripleActions,Assembly.valid,NodeAction.valid,NodeAction.dest,
        NodeAction.next,initial,Function.update,Bin.raw,Shape.entries,ha,wa, hb,wb, hz,wz] <;> omega
    | two z y =>
      obtain ⟨ha,_,wa⟩ := native_balanced_node_construction.2.1 h a ag.1
      obtain ⟨hb,_,wb⟩ := native_balanced_node_construction.2.1 h b ag.2
      obtain ⟨hz,_,wz⟩ := native_balanced_node_construction.2.1 h z zg.1
      obtain ⟨hy,_,wy⟩ := native_balanced_node_construction.2.1 h y zg.2
      change a.count + b.count + (z.count + y.count) < R at width
      cases rev <;> simp [Sides.isTwo,fragTwo,mergePlan,pairAction,Assembly.valid,NodeAction.valid,NodeAction.dest,
        NodeAction.next,initial,Function.update,ha,wa, hb,wb, hz,wz, hy,wy] <;> omega

private theorem budget (rev ar two : Bool) :
    ((mergePlan rev ar two).map NodeAction.words).sum≤26 ∧ ((mergePlan rev ar two).map NodeAction.ticks).sum≤39 ∧
      Assembly.room (mergePlan rev ar two) := by
  cases rev <;> cases ar <;> cases two <;> dsimp [mergePlan,pairAction,tripleActions,Assembly.room,NodeAction.dest,NodeAction.words,NodeAction.ticks] <;> decide
private theorem untouched {j : ℕ} (nr : j∉mergeRegs) (rev ar two : Bool) :
    j∉joinRegisters ∧ j∉(mergePlan rev ar two).map NodeAction.dest := by
  cases rev <;> cases ar <;> cases two <;>
    simp [mergeRegs,joinRegisters,mergePlan,pairAction,tripleActions,NodeAction.dest] at * <;> tauto
private theorem enough {B R top s} (z : Fragment) (p : packPlaced B R top s z) : 128 ≤ top := by
  have start (t : Bin) (ok : placed B R top s.mem (s.mem 20) t) : 128 ≤ top := by
    cases t <;> obtain ⟨hb,he,_⟩ := ok <;> omega
  cases z <;> exact start _ p.1

theorem solution : NativeSpineRebalanceSpec := by
  refine ⟨?_,fun rev three two => native_signature_assembly.2 _ (budget rev three two).2.2⟩
  intro rev R B top h a z s bf cap height width ag zg free side pack
  have big := enough z pack
  obtain ⟨words,ticks,_⟩ := budget rev a.isTwo (fragTwo z)
  obtain ⟨d,run,di,do',d6,table,frame⟩ := native_signature_assembly.1 R B top (initial a z) (mergePlan rev a.isTwo (fragTwo z)) s
    bf big (by omega) free (tracked a z side pack) (fits rev a z (by omega) height width ag zg)
  obtain ⟨g,n⟩ := logical rev a z ag zg
  refine ⟨_,_,d,ticks,words,run,di,do',d6,correct _ table (outputs rev a z),g,n,?_⟩
  intro j nr range
  obtain ⟨nj,nd⟩ := untouched nr rev a.isTwo (fragTwo z)
  exact frame j nj nd range
