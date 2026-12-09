-- Prove2me | solution 1 for DynApproxIdx.Main.native_weighted_errata_route
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:05:49.834546+00:00
-- url     : https://prove2.me/submissions/37c0fbfc-61a6-455b-952f-cc04702e91fc

import Definitions.hex_8b.hex_31.Def_DynApproxIdx_Main_NativeErrataRouting
import Theorems.hex_d2.hex_48.Thm_DynApproxIdx_Main_weighted_errata_rank_trace
import Theorems.hex_f3.hex_22.Thm_DynApproxIdx_Main_weighted_errata_group_cover
open DynApproxIdx.Main WeightedGroups GroupRouting NativeErrataRouting DynBrooks

private def Frame {w : ℕ} (p : ℕ) (a b : Config w) : Prop :=
  b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
  ∀ i, i < p ∨ p+6 ≤ i → b.mem i=a.mem i

private theorem refFrame {w p : ℕ} (c : Config w) : Frame p c c :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

private theorem transFrame {w p : ℕ} {a b d : Config w} (h : Frame p a b) (g : Frame p b d) : Frame p a d :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,
    fun i hi => (g.2.2.2 i hi).trans (h.2.2.2 i hi)⟩

private structure Seg {w : ℕ} (p : ℕ) (R : Program) (ω : ℕ → BitVec w) (a : Config w) (n : ℕ) (b : Config w) : Prop where
  last : run R ω a n = b
  ready : ∀ t < n, ¬IsCompleted R (run R ω a t)
  frame : ∀ t ≤ n, Frame p a (run R ω a t)

private theorem lastFrame {w p n : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Seg p R ω a n b) : Frame p a b := by simpa only [h.last] using h.frame n (le_refl n)

private theorem addRun {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (t z : ℕ) :
    run R ω a (t+z) = run R ω (run R ω a t) z := by
  rw [Nat.add_comm t z,run,Function.iterate_add_apply]
  rfl

private theorem chain {w p n m : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Seg p R ω a n b) (g : Seg p R ω b m c) : Seg p R ω a (n+m) c := by
  refine ⟨by rw [addRun,h.last,g.last],?_,?_⟩
  · intro t ht
    by_cases e : t < n
    · exact h.ready _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact g.ready _ (by omega)
  · intro t ht
    by_cases e : t ≤ n
    · exact h.frame _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact transFrame (lastFrame h) (g.frame _ (by omega))

private def permitted (p : ℕ) : Instr → Prop
  | .one r | .add r _ _ | .sub r _ _ | .load r _ => p ≤ r ∧ r < p+6
  | .bltz _ _ | .jmp _ => True
  | _ => False

private theorem atTick {w p : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w} {inst : Instr}
    (fetch : R[a.pc]?=some inst) (ok : permitted p inst) (move : step R ω a=b) :
    Seg p R ω a 1 b := by
  refine ⟨move,?_,?_⟩
  · intro t ht
    have e : t=0 := by omega
    subst t; change ¬ IsCompleted R a
    cases inst <;> simp_all [permitted,IsCompleted]
  · intro t ht
    interval_cases t
    · exact refFrame _
    · change Frame p a (step R ω a)
      have put (i : ℕ) (x : BitVec w) (hi : p ≤ i ∧ i < p+6) : Frame p a (a.assign i x) := by
        refine ⟨rfl,rfl,rfl,?_⟩
        intro j hj
        have ne : j≠i := by omega
        simp [Config.assign,Function.update_of_ne ne]
      cases inst with
      | one _ | add _ _ _ | sub _ _ _ | load _ _ =>
        simp only [step,fetch]; exact put _ _ ok
      | bltz i l => simp only [step,fetch]; split <;> exact refFrame a
      | jmp _ => simp only [step,fetch]; exact refFrame a
      | _ => exact False.elim ok

private theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

private theorem natSign {w : ℕ} (a b : ℕ) (ha : a<2^(w-1)) (hb : b<2^(w-1)) :
    (BitVec.ofNat w a - BitVec.ofNat w b).msb = decide (a<b) := by
  have monot := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  have ha' := lt_of_lt_of_le ha monot
  have hb' := lt_of_lt_of_le hb monot
  have aw : (BitVec.ofNat w a).toNat = a := Nat.mod_eq_of_lt ha'
  have bw : (BitVec.ofNat w b).toNat = b := Nat.mod_eq_of_lt hb'
  rw [difference_sign,aw,bw]
  simp only [BitVec.msb_eq_decide,aw,bw,decide_eq_decide]
  omega

private theorem sizes (t : Tree) (b : ℕ) : (image b t).length=words t ∧ words t=8*(contents t).length+4 := by
  induction t generalizing b with
  | empty => exact ⟨rfl,rfl⟩
  | node l x r il ir =>
    have ⟨a,al⟩ := il (b+4)
    have ⟨z,zr⟩ := ir (b+4+words l)
    constructor
    · simp only [image,List.length_append, List.length_cons,List.length_nil,a,z,words]
    · simp [words,contents,al,zr] <;> omega
private theorem known (t : Tree) (b q : ℕ) (k : Route → Route) :
    (answer q b t,k (route q t))∈catalog b k t := by
  induction t generalizing b k with
  | empty => simp [answer,route,catalog]
  | node l x r il ir =>
    by_cases h : q<x.1
    · simp only [answer,route,h,if_true,catalog]
      exact List.mem_append_left _ (List.mem_append_right _ (il _ _))
    · by_cases j : x.1<q
      · simp only [answer,route,h,j,if_false,if_true,catalog]
        exact List.mem_append_right _ (ir _ _)
      · simp [answer,route,h,j,catalog]

private theorem stored_append {w : ℕ} {m : ℕ → BitVec w} {b : ℕ} {u v : List ℕ}
    (h : stored m b (u++v)) : stored m b u ∧ stored m (b+u.length) v := by
  constructor
  · intro i hi;have e := h i (by simp;omega)
    simpa [List.getElem_append_left hi] using e
  · intro i hi;have e := h (u.length+i) (by simp;omega)
    simpa [Nat.add_assoc] using e

private theorem stored_frame {w p b : ℕ} {c d : Config w} {xs : List ℕ}
    (f : Frame p c d) (safe : p+6≤b) (h : stored c.mem b xs) : stored d.mem b xs := by
  intro i hi
  rw [f.2.2.2 _ (Or.inr (by omega))]
  exact h i hi

private abbrev Box (p e done : ℕ) (P : Program) := ∀ i<18,P[e+i]?=(code p e done)[i]?

private theorem block_init {w p e done : ℕ} {R : Program} (box : Box p e done R) (ω : ℕ → BitVec w) (c : Config w) (b q : ℕ) (start : c.pc=e) (node : c.mem p=BitVec.ofNat w b) (query : c.mem (p+1)=BitVec.ofNat w q) :
    ∃ d, Seg p R ω c 1 d ∧ d.pc=(e+1) ∧ d.mem p=BitVec.ofNat w b ∧ d.mem (p+1)=BitVec.ofNat w q ∧ d.mem (p+2)=1 := by
  let v := BitVec.ofNat w
  have f1 : R[c.pc]?=some (.one (p+2)) := by rw [start];simpa [code] using box 0 (by decide)
  let c1 : Config w := {c.assign (p+2) (v 1) with pc:=(e+1)}
  have tick1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1]
    simp [c1,v,Config.assign,start,Nat.add_assoc]
  have pc1 : c1.pc=(e+1) := rfl
  have seg1 : Seg p R ω c 1 c1 := tick1
  have m1_0 : c1.mem p=v b := by simpa [c1,Config.assign] using node
  have m1_1 : c1.mem (p+1)=v q := by simpa [c1,Config.assign] using query
  have m1_2 : c1.mem (p+2)=v 1 := by simp [c1,Config.assign]
  exact ⟨c1,seg1,pc1,m1_0,m1_1,m1_2⟩

private theorem block_leaf {w p e done : ℕ} {R : Program} (box : Box p e done R) (ω : ℕ → BitVec w) (c : Config w) (b q : ℕ) (safe : p+6≤b) (bound : b+3<2^w) (word : 1<2^(w-1)) (start : c.pc=(e+1)) (node : c.mem p=BitVec.ofNat w b) (query : c.mem (p+1)=BitVec.ofNat w q) (unit : c.mem (p+2)=1) (tag : c.mem b=BitVec.ofNat w 0) :
    ∃ d, Seg p R ω c 3 d ∧ d.pc=done ∧ d.mem p=BitVec.ofNat w b ∧ d.mem (p+1)=BitVec.ofNat w q ∧ d.mem (p+2)=1 := by
  let v := BitVec.ofNat w
  have small (i : ℕ) (hi : i≤3) : (v (b+i)).toNat=b+i := Nat.mod_eq_of_lt (by omega)
  have f1 : R[c.pc]?=some (.load (p+3) p) := by rw [start];simpa [code] using box 1 (by decide)
  have val1 : c.mem (c.mem p).toNat=v 0 := by
    rw [node]
    rw [show (v b).toNat=b from Nat.mod_eq_of_lt (by omega)]
    exact tag
  let c1 : Config w := {c.assign (p+3) (v 0) with pc:=(e+2)}
  have tick1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1,val1]
    simp [c1,Config.assign,start,Nat.add_assoc]
  have pc1 : c1.pc=(e+2) := rfl
  have seg1 : Seg p R ω c 1 c1 := tick1
  have m1_0 : c1.mem p=v b := by simpa [c1,Config.assign] using node
  have m1_1 : c1.mem (p+1)=v q := by simpa [c1,Config.assign] using query
  have m1_2 : c1.mem (p+2)=v 1 := by simpa [c1,Config.assign] using unit
  have m1_3 : c1.mem (p+3)=v 0 := by simp [c1,Config.assign]
  have f2 : R[c1.pc]?=some (.sub (p+3) (p+3) (p+2)) := by rw [pc1];simpa [code] using box 2 (by decide)
  have val2 : c1.mem (p+3)-c1.mem (p+2)=(v 0-v 1) := by rw [m1_3,m1_2]
  let c2 : Config w := {c1.assign (p+3) ((v 0-v 1)) with pc:=(e+3)}
  have tick2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,val2]
    simp [c2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+3) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 tick2
  have m2_0 : c2.mem p=v b := by simpa [c2,Config.assign] using m1_0
  have m2_1 : c2.mem (p+1)=v q := by simpa [c2,Config.assign] using m1_1
  have m2_2 : c2.mem (p+2)=v 1 := by simpa [c2,Config.assign] using m1_2
  have m2_3 : c2.mem (p+3)=(v 0-v 1) := by simp [c2,Config.assign]
  have f3 : R[c2.pc]?=some (.bltz (p+3) done) := by rw [pc2];simpa [code] using box 3 (by decide)
  let c3 : Config w := {c2 with pc:=done}
  have val3 : (c2.mem (p+3)).msb=true := by
    rw [m2_3]; change ((BitVec.ofNat w 0)-(BitVec.ofNat w 1)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick3 : Seg p R ω c2 1 c3 := by
    apply atTick f3 (by simp [permitted])
    simp only [step,f3,val3]
    simp [c3,Config.assign,pc2,Nat.add_assoc]
  have pc3 : c3.pc=done := rfl
  have seg3 : Seg p R ω c 3 c3 := chain seg2 tick3
  have m3_0 : c3.mem p=v b := by simpa [c3,Config.assign] using m2_0
  have m3_1 : c3.mem (p+1)=v q := by simpa [c3,Config.assign] using m2_1
  have m3_2 : c3.mem (p+2)=v 1 := by simpa [c3,Config.assign] using m2_2
  exact ⟨c3,seg3,pc3,m3_0,m3_1,m3_2⟩

private theorem block_low {w p e done : ℕ} {R : Program} (box : Box p e done R) (ω : ℕ → BitVec w) (c : Config w) (b q : ℕ) (safe : p+6≤b) (bound : b+3<2^w) (word : 1<2^(w-1)) (key : ℕ) (keyBound : key<2^(w-1)) (qBound : q<2^(w-1)) (hk : q<key) (next : ℕ) (start : c.pc=(e+1)) (node : c.mem p=BitVec.ofNat w b) (query : c.mem (p+1)=BitVec.ofNat w q) (unit : c.mem (p+2)=1) (tag : c.mem b=BitVec.ofNat w 1) (pivot : c.mem (b+1)=BitVec.ofNat w key) (link : c.mem (b+2)=BitVec.ofNat w next) :
    ∃ d, Seg p R ω c 10 d ∧ d.pc=(e+1) ∧ d.mem p=BitVec.ofNat w next ∧ d.mem (p+1)=BitVec.ofNat w q ∧ d.mem (p+2)=1 := by
  let v := BitVec.ofNat w
  have small (i : ℕ) (hi : i≤3) : (v (b+i)).toNat=b+i := Nat.mod_eq_of_lt (by omega)
  have f1 : R[c.pc]?=some (.load (p+3) p) := by rw [start];simpa [code] using box 1 (by decide)
  have val1 : c.mem (c.mem p).toNat=v 1 := by
    rw [node]
    rw [show (v b).toNat=b from Nat.mod_eq_of_lt (by omega)]
    exact tag
  let c1 : Config w := {c.assign (p+3) (v 1) with pc:=(e+2)}
  have tick1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1,val1]
    simp [c1,Config.assign,start,Nat.add_assoc]
  have pc1 : c1.pc=(e+2) := rfl
  have seg1 : Seg p R ω c 1 c1 := tick1
  have m1_0 : c1.mem p=v b := by simpa [c1,Config.assign] using node
  have m1_1 : c1.mem (p+1)=v q := by simpa [c1,Config.assign] using query
  have m1_2 : c1.mem (p+2)=v 1 := by simpa [c1,Config.assign] using unit
  have m1_3 : c1.mem (p+3)=v 1 := by simp [c1,Config.assign]
  have f2 : R[c1.pc]?=some (.sub (p+3) (p+3) (p+2)) := by rw [pc1];simpa [code] using box 2 (by decide)
  have val2 : c1.mem (p+3)-c1.mem (p+2)=(v 1-v 1) := by rw [m1_3,m1_2]
  let c2 : Config w := {c1.assign (p+3) ((v 1-v 1)) with pc:=(e+3)}
  have tick2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,val2]
    simp [c2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+3) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 tick2
  have m2_0 : c2.mem p=v b := by simpa [c2,Config.assign] using m1_0
  have m2_1 : c2.mem (p+1)=v q := by simpa [c2,Config.assign] using m1_1
  have m2_2 : c2.mem (p+2)=v 1 := by simpa [c2,Config.assign] using m1_2
  have m2_3 : c2.mem (p+3)=(v 1-v 1) := by simp [c2,Config.assign]
  have f3 : R[c2.pc]?=some (.bltz (p+3) done) := by rw [pc2];simpa [code] using box 3 (by decide)
  let c3 : Config w := {c2 with pc:=(e+4)}
  have val3 : (c2.mem (p+3)).msb=false := by
    rw [m2_3]; change ((BitVec.ofNat w 1)-(BitVec.ofNat w 1)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick3 : Seg p R ω c2 1 c3 := by
    apply atTick f3 (by simp [permitted])
    simp only [step,f3,val3]
    simp [c3,Config.assign,pc2,Nat.add_assoc]
  have pc3 : c3.pc=(e+4) := rfl
  have seg3 : Seg p R ω c 3 c3 := chain seg2 tick3
  have m3_0 : c3.mem p=v b := by simpa [c3,Config.assign] using m2_0
  have m3_1 : c3.mem (p+1)=v q := by simpa [c3,Config.assign] using m2_1
  have m3_2 : c3.mem (p+2)=v 1 := by simpa [c3,Config.assign] using m2_2
  have f4 : R[c3.pc]?=some (.add (p+4) p (p+2)) := by rw [pc3];simpa [code] using box 4 (by decide)
  have val4 : c3.mem p+c3.mem (p+2)=v (b+1) := by
    rw [m3_0,m3_2];exact BitVec.ofNat_add_ofNat _ _
  let c4 : Config w := {c3.assign (p+4) (v (b+1)) with pc:=(e+5)}
  have tick4 : Seg p R ω c3 1 c4 := by
    apply atTick f4 (by simp [permitted])
    simp only [step,f4,val4]
    simp [c4,Config.assign,pc3,Nat.add_assoc]
  have pc4 : c4.pc=(e+5) := rfl
  have seg4 : Seg p R ω c 4 c4 := chain seg3 tick4
  have m4_1 : c4.mem (p+1)=v q := by simpa [c4,Config.assign] using m3_1
  have m4_2 : c4.mem (p+2)=v 1 := by simpa [c4,Config.assign] using m3_2
  have m4_4 : c4.mem (p+4)=v (b+1) := by simp [c4,Config.assign]
  have f5 : R[c4.pc]?=some (.load (p+5) (p+4)) := by rw [pc4];simpa [code] using box 5 (by decide)
  have val5 : c4.mem (c4.mem (p+4)).toNat=v key := by
    rw [m4_4]
    rw [small 1 (by decide)]
    exact ((lastFrame seg4).2.2.2 _ (Or.inr (by omega))).trans pivot
  let c5 : Config w := {c4.assign (p+5) (v key) with pc:=(e+6)}
  have tick5 : Seg p R ω c4 1 c5 := by
    apply atTick f5 (by simp [permitted])
    simp only [step,f5,val5]
    simp [c5,Config.assign,pc4,Nat.add_assoc]
  have pc5 : c5.pc=(e+6) := rfl
  have seg5 : Seg p R ω c 5 c5 := chain seg4 tick5
  have m5_1 : c5.mem (p+1)=v q := by simpa [c5,Config.assign] using m4_1
  have m5_2 : c5.mem (p+2)=v 1 := by simpa [c5,Config.assign] using m4_2
  have m5_4 : c5.mem (p+4)=v (b+1) := by simpa [c5,Config.assign] using m4_4
  have m5_5 : c5.mem (p+5)=v key := by simp [c5,Config.assign]
  have f6 : R[c5.pc]?=some (.sub (p+3) (p+1) (p+5)) := by rw [pc5];simpa [code] using box 6 (by decide)
  have val6 : c5.mem (p+1)-c5.mem (p+5)=(v q-v key) := by rw [m5_1,m5_5]
  let c6 : Config w := {c5.assign (p+3) ((v q-v key)) with pc:=(e+7)}
  have tick6 : Seg p R ω c5 1 c6 := by
    apply atTick f6 (by simp [permitted])
    simp only [step,f6,val6]
    simp [c6,Config.assign,pc5,Nat.add_assoc]
  have pc6 : c6.pc=(e+7) := rfl
  have seg6 : Seg p R ω c 6 c6 := chain seg5 tick6
  have m6_1 : c6.mem (p+1)=v q := by simpa [c6,Config.assign] using m5_1
  have m6_2 : c6.mem (p+2)=v 1 := by simpa [c6,Config.assign] using m5_2
  have m6_3 : c6.mem (p+3)=(v q-v key) := by simp [c6,Config.assign]
  have m6_4 : c6.mem (p+4)=v (b+1) := by simpa [c6,Config.assign] using m5_4
  have f7 : R[c6.pc]?=some (.bltz (p+3) (e+11)) := by rw [pc6];simpa [code] using box 7 (by decide)
  let c7 : Config w := {c6 with pc:=(e+11)}
  have val7 : (c6.mem (p+3)).msb=true := by
    rw [m6_3]; change ((BitVec.ofNat w q)-(BitVec.ofNat w key)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick7 : Seg p R ω c6 1 c7 := by
    apply atTick f7 (by simp [permitted])
    simp only [step,f7,val7]
    simp [c7,Config.assign,pc6,Nat.add_assoc]
  have pc7 : c7.pc=(e+11) := rfl
  have seg7 : Seg p R ω c 7 c7 := chain seg6 tick7
  have m7_1 : c7.mem (p+1)=v q := by simpa [c7,Config.assign] using m6_1
  have m7_2 : c7.mem (p+2)=v 1 := by simpa [c7,Config.assign] using m6_2
  have m7_4 : c7.mem (p+4)=v (b+1) := by simpa [c7,Config.assign] using m6_4
  have f8 : R[c7.pc]?=some (.add (p+4) (p+4) (p+2)) := by rw [pc7];simpa [code] using box 11 (by decide)
  have val8 : c7.mem (p+4)+c7.mem (p+2)=v (b+2) := by
    rw [m7_4,m7_2];exact BitVec.ofNat_add_ofNat _ _
  let c8 : Config w := {c7.assign (p+4) (v (b+2)) with pc:=(e+12)}
  have tick8 : Seg p R ω c7 1 c8 := by
    apply atTick f8 (by simp [permitted])
    simp only [step,f8,val8]
    simp [c8,Config.assign,pc7,Nat.add_assoc]
  have pc8 : c8.pc=(e+12) := rfl
  have seg8 : Seg p R ω c 8 c8 := chain seg7 tick8
  have m8_1 : c8.mem (p+1)=v q := by simpa [c8,Config.assign] using m7_1
  have m8_2 : c8.mem (p+2)=v 1 := by simpa [c8,Config.assign] using m7_2
  have m8_4 : c8.mem (p+4)=v (b+2) := by simp [c8,Config.assign]
  have f9 : R[c8.pc]?=some (.load p (p+4)) := by rw [pc8];simpa [code] using box 12 (by decide)
  have val9 : c8.mem (c8.mem (p+4)).toNat=v next := by
    rw [m8_4]
    rw [small 2 (by decide)]
    exact ((lastFrame seg8).2.2.2 _ (Or.inr (by omega))).trans link
  let c9 : Config w := {c8.assign p (v next) with pc:=(e+13)}
  have tick9 : Seg p R ω c8 1 c9 := by
    apply atTick f9 (by simp [permitted])
    simp only [step,f9,val9]
    simp [c9,Config.assign,pc8,Nat.add_assoc]
  have pc9 : c9.pc=(e+13) := rfl
  have seg9 : Seg p R ω c 9 c9 := chain seg8 tick9
  have m9_0 : c9.mem p=v next := by simp [c9,Config.assign]
  have m9_1 : c9.mem (p+1)=v q := by simpa [c9,Config.assign] using m8_1
  have m9_2 : c9.mem (p+2)=v 1 := by simpa [c9,Config.assign] using m8_2
  have f10 : R[c9.pc]?=some (.jmp (e+1)) := by rw [pc9];simpa [code] using box 13 (by decide)
  let c10 : Config w := {c9 with pc:=(e+1)}
  have tick10 : Seg p R ω c9 1 c10 := by
    apply atTick f10 (by simp [permitted])
    simp only [step,f10]
    simp [c10,Config.assign,pc9,Nat.add_assoc]
  have pc10 : c10.pc=(e+1) := rfl
  have seg10 : Seg p R ω c 10 c10 := chain seg9 tick10
  have m10_0 : c10.mem p=v next := by simpa [c10,Config.assign] using m9_0
  have m10_1 : c10.mem (p+1)=v q := by simpa [c10,Config.assign] using m9_1
  have m10_2 : c10.mem (p+2)=v 1 := by simpa [c10,Config.assign] using m9_2
  exact ⟨c10,seg10,pc10,m10_0,m10_1,m10_2⟩

private theorem block_high {w p e done : ℕ} {R : Program} (box : Box p e done R) (ω : ℕ → BitVec w) (c : Config w) (b q : ℕ) (safe : p+6≤b) (bound : b+3<2^w) (word : 1<2^(w-1)) (key : ℕ) (keyBound : key<2^(w-1)) (qBound : q<2^(w-1)) (hk : key<q) (next : ℕ) (start : c.pc=(e+1)) (node : c.mem p=BitVec.ofNat w b) (query : c.mem (p+1)=BitVec.ofNat w q) (unit : c.mem (p+2)=1) (tag : c.mem b=BitVec.ofNat w 1) (pivot : c.mem (b+1)=BitVec.ofNat w key) (link : c.mem (b+3)=BitVec.ofNat w next) :
    ∃ d, Seg p R ω c 13 d ∧ d.pc=(e+1) ∧ d.mem p=BitVec.ofNat w next ∧ d.mem (p+1)=BitVec.ofNat w q ∧ d.mem (p+2)=1 := by
  let v := BitVec.ofNat w
  have small (i : ℕ) (hi : i≤3) : (v (b+i)).toNat=b+i := Nat.mod_eq_of_lt (by omega)
  have f1 : R[c.pc]?=some (.load (p+3) p) := by rw [start];simpa [code] using box 1 (by decide)
  have val1 : c.mem (c.mem p).toNat=v 1 := by
    rw [node]
    rw [show (v b).toNat=b from Nat.mod_eq_of_lt (by omega)]
    exact tag
  let c1 : Config w := {c.assign (p+3) (v 1) with pc:=(e+2)}
  have tick1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1,val1]
    simp [c1,Config.assign,start,Nat.add_assoc]
  have pc1 : c1.pc=(e+2) := rfl
  have seg1 : Seg p R ω c 1 c1 := tick1
  have m1_0 : c1.mem p=v b := by simpa [c1,Config.assign] using node
  have m1_1 : c1.mem (p+1)=v q := by simpa [c1,Config.assign] using query
  have m1_2 : c1.mem (p+2)=v 1 := by simpa [c1,Config.assign] using unit
  have m1_3 : c1.mem (p+3)=v 1 := by simp [c1,Config.assign]
  have f2 : R[c1.pc]?=some (.sub (p+3) (p+3) (p+2)) := by rw [pc1];simpa [code] using box 2 (by decide)
  have val2 : c1.mem (p+3)-c1.mem (p+2)=(v 1-v 1) := by rw [m1_3,m1_2]
  let c2 : Config w := {c1.assign (p+3) ((v 1-v 1)) with pc:=(e+3)}
  have tick2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,val2]
    simp [c2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+3) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 tick2
  have m2_0 : c2.mem p=v b := by simpa [c2,Config.assign] using m1_0
  have m2_1 : c2.mem (p+1)=v q := by simpa [c2,Config.assign] using m1_1
  have m2_2 : c2.mem (p+2)=v 1 := by simpa [c2,Config.assign] using m1_2
  have m2_3 : c2.mem (p+3)=(v 1-v 1) := by simp [c2,Config.assign]
  have f3 : R[c2.pc]?=some (.bltz (p+3) done) := by rw [pc2];simpa [code] using box 3 (by decide)
  let c3 : Config w := {c2 with pc:=(e+4)}
  have val3 : (c2.mem (p+3)).msb=false := by
    rw [m2_3]; change ((BitVec.ofNat w 1)-(BitVec.ofNat w 1)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick3 : Seg p R ω c2 1 c3 := by
    apply atTick f3 (by simp [permitted])
    simp only [step,f3,val3]
    simp [c3,Config.assign,pc2,Nat.add_assoc]
  have pc3 : c3.pc=(e+4) := rfl
  have seg3 : Seg p R ω c 3 c3 := chain seg2 tick3
  have m3_0 : c3.mem p=v b := by simpa [c3,Config.assign] using m2_0
  have m3_1 : c3.mem (p+1)=v q := by simpa [c3,Config.assign] using m2_1
  have m3_2 : c3.mem (p+2)=v 1 := by simpa [c3,Config.assign] using m2_2
  have f4 : R[c3.pc]?=some (.add (p+4) p (p+2)) := by rw [pc3];simpa [code] using box 4 (by decide)
  have val4 : c3.mem p+c3.mem (p+2)=v (b+1) := by
    rw [m3_0,m3_2];exact BitVec.ofNat_add_ofNat _ _
  let c4 : Config w := {c3.assign (p+4) (v (b+1)) with pc:=(e+5)}
  have tick4 : Seg p R ω c3 1 c4 := by
    apply atTick f4 (by simp [permitted])
    simp only [step,f4,val4]
    simp [c4,Config.assign,pc3,Nat.add_assoc]
  have pc4 : c4.pc=(e+5) := rfl
  have seg4 : Seg p R ω c 4 c4 := chain seg3 tick4
  have m4_1 : c4.mem (p+1)=v q := by simpa [c4,Config.assign] using m3_1
  have m4_2 : c4.mem (p+2)=v 1 := by simpa [c4,Config.assign] using m3_2
  have m4_4 : c4.mem (p+4)=v (b+1) := by simp [c4,Config.assign]
  have f5 : R[c4.pc]?=some (.load (p+5) (p+4)) := by rw [pc4];simpa [code] using box 5 (by decide)
  have val5 : c4.mem (c4.mem (p+4)).toNat=v key := by
    rw [m4_4]
    rw [small 1 (by decide)]
    exact ((lastFrame seg4).2.2.2 _ (Or.inr (by omega))).trans pivot
  let c5 : Config w := {c4.assign (p+5) (v key) with pc:=(e+6)}
  have tick5 : Seg p R ω c4 1 c5 := by
    apply atTick f5 (by simp [permitted])
    simp only [step,f5,val5]
    simp [c5,Config.assign,pc4,Nat.add_assoc]
  have pc5 : c5.pc=(e+6) := rfl
  have seg5 : Seg p R ω c 5 c5 := chain seg4 tick5
  have m5_1 : c5.mem (p+1)=v q := by simpa [c5,Config.assign] using m4_1
  have m5_2 : c5.mem (p+2)=v 1 := by simpa [c5,Config.assign] using m4_2
  have m5_4 : c5.mem (p+4)=v (b+1) := by simpa [c5,Config.assign] using m4_4
  have m5_5 : c5.mem (p+5)=v key := by simp [c5,Config.assign]
  have f6 : R[c5.pc]?=some (.sub (p+3) (p+1) (p+5)) := by rw [pc5];simpa [code] using box 6 (by decide)
  have val6 : c5.mem (p+1)-c5.mem (p+5)=(v q-v key) := by rw [m5_1,m5_5]
  let c6 : Config w := {c5.assign (p+3) ((v q-v key)) with pc:=(e+7)}
  have tick6 : Seg p R ω c5 1 c6 := by
    apply atTick f6 (by simp [permitted])
    simp only [step,f6,val6]
    simp [c6,Config.assign,pc5,Nat.add_assoc]
  have pc6 : c6.pc=(e+7) := rfl
  have seg6 : Seg p R ω c 6 c6 := chain seg5 tick6
  have m6_1 : c6.mem (p+1)=v q := by simpa [c6,Config.assign] using m5_1
  have m6_2 : c6.mem (p+2)=v 1 := by simpa [c6,Config.assign] using m5_2
  have m6_3 : c6.mem (p+3)=(v q-v key) := by simp [c6,Config.assign]
  have m6_4 : c6.mem (p+4)=v (b+1) := by simpa [c6,Config.assign] using m5_4
  have m6_5 : c6.mem (p+5)=v key := by simpa [c6,Config.assign] using m5_5
  have f7 : R[c6.pc]?=some (.bltz (p+3) (e+11)) := by rw [pc6];simpa [code] using box 7 (by decide)
  let c7 : Config w := {c6 with pc:=(e+8)}
  have val7 : (c6.mem (p+3)).msb=false := by
    rw [m6_3]; change ((BitVec.ofNat w q)-(BitVec.ofNat w key)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick7 : Seg p R ω c6 1 c7 := by
    apply atTick f7 (by simp [permitted])
    simp only [step,f7,val7]
    simp [c7,Config.assign,pc6,Nat.add_assoc]
  have pc7 : c7.pc=(e+8) := rfl
  have seg7 : Seg p R ω c 7 c7 := chain seg6 tick7
  have m7_1 : c7.mem (p+1)=v q := by simpa [c7,Config.assign] using m6_1
  have m7_2 : c7.mem (p+2)=v 1 := by simpa [c7,Config.assign] using m6_2
  have m7_4 : c7.mem (p+4)=v (b+1) := by simpa [c7,Config.assign] using m6_4
  have m7_5 : c7.mem (p+5)=v key := by simpa [c7,Config.assign] using m6_5
  have f8 : R[c7.pc]?=some (.sub (p+3) (p+5) (p+1)) := by rw [pc7];simpa [code] using box 8 (by decide)
  have val8 : c7.mem (p+5)-c7.mem (p+1)=(v key-v q) := by rw [m7_5,m7_1]
  let c8 : Config w := {c7.assign (p+3) ((v key-v q)) with pc:=(e+9)}
  have tick8 : Seg p R ω c7 1 c8 := by
    apply atTick f8 (by simp [permitted])
    simp only [step,f8,val8]
    simp [c8,Config.assign,pc7,Nat.add_assoc]
  have pc8 : c8.pc=(e+9) := rfl
  have seg8 : Seg p R ω c 8 c8 := chain seg7 tick8
  have m8_1 : c8.mem (p+1)=v q := by simpa [c8,Config.assign] using m7_1
  have m8_2 : c8.mem (p+2)=v 1 := by simpa [c8,Config.assign] using m7_2
  have m8_3 : c8.mem (p+3)=(v key-v q) := by simp [c8,Config.assign]
  have m8_4 : c8.mem (p+4)=v (b+1) := by simpa [c8,Config.assign] using m7_4
  have f9 : R[c8.pc]?=some (.bltz (p+3) (e+14)) := by rw [pc8];simpa [code] using box 9 (by decide)
  let c9 : Config w := {c8 with pc:=(e+14)}
  have val9 : (c8.mem (p+3)).msb=true := by
    rw [m8_3]; change ((BitVec.ofNat w key)-(BitVec.ofNat w q)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick9 : Seg p R ω c8 1 c9 := by
    apply atTick f9 (by simp [permitted])
    simp only [step,f9,val9]
    simp [c9,Config.assign,pc8,Nat.add_assoc]
  have pc9 : c9.pc=(e+14) := rfl
  have seg9 : Seg p R ω c 9 c9 := chain seg8 tick9
  have m9_1 : c9.mem (p+1)=v q := by simpa [c9,Config.assign] using m8_1
  have m9_2 : c9.mem (p+2)=v 1 := by simpa [c9,Config.assign] using m8_2
  have m9_4 : c9.mem (p+4)=v (b+1) := by simpa [c9,Config.assign] using m8_4
  have f10 : R[c9.pc]?=some (.add (p+4) (p+4) (p+2)) := by rw [pc9];simpa [code] using box 14 (by decide)
  have val10 : c9.mem (p+4)+c9.mem (p+2)=v (b+2) := by
    rw [m9_4,m9_2];exact BitVec.ofNat_add_ofNat _ _
  let c10 : Config w := {c9.assign (p+4) (v (b+2)) with pc:=(e+15)}
  have tick10 : Seg p R ω c9 1 c10 := by
    apply atTick f10 (by simp [permitted])
    simp only [step,f10,val10]
    simp [c10,Config.assign,pc9,Nat.add_assoc]
  have pc10 : c10.pc=(e+15) := rfl
  have seg10 : Seg p R ω c 10 c10 := chain seg9 tick10
  have m10_1 : c10.mem (p+1)=v q := by simpa [c10,Config.assign] using m9_1
  have m10_2 : c10.mem (p+2)=v 1 := by simpa [c10,Config.assign] using m9_2
  have m10_4 : c10.mem (p+4)=v (b+2) := by simp [c10,Config.assign]
  have f11 : R[c10.pc]?=some (.add (p+4) (p+4) (p+2)) := by rw [pc10];simpa [code] using box 15 (by decide)
  have val11 : c10.mem (p+4)+c10.mem (p+2)=v (b+3) := by
    rw [m10_4,m10_2];exact BitVec.ofNat_add_ofNat _ _
  let c11 : Config w := {c10.assign (p+4) (v (b+3)) with pc:=(e+16)}
  have tick11 : Seg p R ω c10 1 c11 := by
    apply atTick f11 (by simp [permitted])
    simp only [step,f11,val11]
    simp [c11,Config.assign,pc10,Nat.add_assoc]
  have pc11 : c11.pc=(e+16) := rfl
  have seg11 : Seg p R ω c 11 c11 := chain seg10 tick11
  have m11_1 : c11.mem (p+1)=v q := by simpa [c11,Config.assign] using m10_1
  have m11_2 : c11.mem (p+2)=v 1 := by simpa [c11,Config.assign] using m10_2
  have m11_4 : c11.mem (p+4)=v (b+3) := by simp [c11,Config.assign]
  have f12 : R[c11.pc]?=some (.load p (p+4)) := by rw [pc11];simpa [code] using box 16 (by decide)
  have val12 : c11.mem (c11.mem (p+4)).toNat=v next := by
    rw [m11_4]
    rw [small 3 (by decide)]
    exact ((lastFrame seg11).2.2.2 _ (Or.inr (by omega))).trans link
  let c12 : Config w := {c11.assign p (v next) with pc:=(e+17)}
  have tick12 : Seg p R ω c11 1 c12 := by
    apply atTick f12 (by simp [permitted])
    simp only [step,f12,val12]
    simp [c12,Config.assign,pc11,Nat.add_assoc]
  have pc12 : c12.pc=(e+17) := rfl
  have seg12 : Seg p R ω c 12 c12 := chain seg11 tick12
  have m12_0 : c12.mem p=v next := by simp [c12,Config.assign]
  have m12_1 : c12.mem (p+1)=v q := by simpa [c12,Config.assign] using m11_1
  have m12_2 : c12.mem (p+2)=v 1 := by simpa [c12,Config.assign] using m11_2
  have f13 : R[c12.pc]?=some (.jmp (e+1)) := by rw [pc12];simpa [code] using box 17 (by decide)
  let c13 : Config w := {c12 with pc:=(e+1)}
  have tick13 : Seg p R ω c12 1 c13 := by
    apply atTick f13 (by simp [permitted])
    simp only [step,f13]
    simp [c13,Config.assign,pc12,Nat.add_assoc]
  have pc13 : c13.pc=(e+1) := rfl
  have seg13 : Seg p R ω c 13 c13 := chain seg12 tick13
  have m13_0 : c13.mem p=v next := by simpa [c13,Config.assign] using m12_0
  have m13_1 : c13.mem (p+1)=v q := by simpa [c13,Config.assign] using m12_1
  have m13_2 : c13.mem (p+2)=v 1 := by simpa [c13,Config.assign] using m12_2
  exact ⟨c13,seg13,pc13,m13_0,m13_1,m13_2⟩

private theorem block_hit {w p e done : ℕ} {R : Program} (box : Box p e done R) (ω : ℕ → BitVec w) (c : Config w) (b q : ℕ) (safe : p+6≤b) (bound : b+3<2^w) (word : 1<2^(w-1)) (key : ℕ) (keyBound : key<2^(w-1)) (qBound : q<2^(w-1)) (hk : q=key) (start : c.pc=(e+1)) (node : c.mem p=BitVec.ofNat w b) (query : c.mem (p+1)=BitVec.ofNat w q) (unit : c.mem (p+2)=1) (tag : c.mem b=BitVec.ofNat w 1) (pivot : c.mem (b+1)=BitVec.ofNat w key) :
    ∃ d, Seg p R ω c 10 d ∧ d.pc=done ∧ d.mem p=BitVec.ofNat w b ∧ d.mem (p+1)=BitVec.ofNat w q ∧ d.mem (p+2)=1 := by
  let v := BitVec.ofNat w
  have small (i : ℕ) (hi : i≤3) : (v (b+i)).toNat=b+i := Nat.mod_eq_of_lt (by omega)
  have f1 : R[c.pc]?=some (.load (p+3) p) := by rw [start];simpa [code] using box 1 (by decide)
  have val1 : c.mem (c.mem p).toNat=v 1 := by
    rw [node]
    rw [show (v b).toNat=b from Nat.mod_eq_of_lt (by omega)]
    exact tag
  let c1 : Config w := {c.assign (p+3) (v 1) with pc:=(e+2)}
  have tick1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1,val1]
    simp [c1,Config.assign,start,Nat.add_assoc]
  have pc1 : c1.pc=(e+2) := rfl
  have seg1 : Seg p R ω c 1 c1 := tick1
  have m1_0 : c1.mem p=v b := by simpa [c1,Config.assign] using node
  have m1_1 : c1.mem (p+1)=v q := by simpa [c1,Config.assign] using query
  have m1_2 : c1.mem (p+2)=v 1 := by simpa [c1,Config.assign] using unit
  have m1_3 : c1.mem (p+3)=v 1 := by simp [c1,Config.assign]
  have f2 : R[c1.pc]?=some (.sub (p+3) (p+3) (p+2)) := by rw [pc1];simpa [code] using box 2 (by decide)
  have val2 : c1.mem (p+3)-c1.mem (p+2)=(v 1-v 1) := by rw [m1_3,m1_2]
  let c2 : Config w := {c1.assign (p+3) ((v 1-v 1)) with pc:=(e+3)}
  have tick2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,val2]
    simp [c2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+3) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 tick2
  have m2_0 : c2.mem p=v b := by simpa [c2,Config.assign] using m1_0
  have m2_1 : c2.mem (p+1)=v q := by simpa [c2,Config.assign] using m1_1
  have m2_2 : c2.mem (p+2)=v 1 := by simpa [c2,Config.assign] using m1_2
  have m2_3 : c2.mem (p+3)=(v 1-v 1) := by simp [c2,Config.assign]
  have f3 : R[c2.pc]?=some (.bltz (p+3) done) := by rw [pc2];simpa [code] using box 3 (by decide)
  let c3 : Config w := {c2 with pc:=(e+4)}
  have val3 : (c2.mem (p+3)).msb=false := by
    rw [m2_3]; change ((BitVec.ofNat w 1)-(BitVec.ofNat w 1)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick3 : Seg p R ω c2 1 c3 := by
    apply atTick f3 (by simp [permitted])
    simp only [step,f3,val3]
    simp [c3,Config.assign,pc2,Nat.add_assoc]
  have pc3 : c3.pc=(e+4) := rfl
  have seg3 : Seg p R ω c 3 c3 := chain seg2 tick3
  have m3_0 : c3.mem p=v b := by simpa [c3,Config.assign] using m2_0
  have m3_1 : c3.mem (p+1)=v q := by simpa [c3,Config.assign] using m2_1
  have m3_2 : c3.mem (p+2)=v 1 := by simpa [c3,Config.assign] using m2_2
  have f4 : R[c3.pc]?=some (.add (p+4) p (p+2)) := by rw [pc3];simpa [code] using box 4 (by decide)
  have val4 : c3.mem p+c3.mem (p+2)=v (b+1) := by
    rw [m3_0,m3_2];exact BitVec.ofNat_add_ofNat _ _
  let c4 : Config w := {c3.assign (p+4) (v (b+1)) with pc:=(e+5)}
  have tick4 : Seg p R ω c3 1 c4 := by
    apply atTick f4 (by simp [permitted])
    simp only [step,f4,val4]
    simp [c4,Config.assign,pc3,Nat.add_assoc]
  have pc4 : c4.pc=(e+5) := rfl
  have seg4 : Seg p R ω c 4 c4 := chain seg3 tick4
  have m4_0 : c4.mem p=v b := by simpa [c4,Config.assign] using m3_0
  have m4_1 : c4.mem (p+1)=v q := by simpa [c4,Config.assign] using m3_1
  have m4_2 : c4.mem (p+2)=v 1 := by simpa [c4,Config.assign] using m3_2
  have m4_4 : c4.mem (p+4)=v (b+1) := by simp [c4,Config.assign]
  have f5 : R[c4.pc]?=some (.load (p+5) (p+4)) := by rw [pc4];simpa [code] using box 5 (by decide)
  have val5 : c4.mem (c4.mem (p+4)).toNat=v key := by
    rw [m4_4]
    rw [small 1 (by decide)]
    exact ((lastFrame seg4).2.2.2 _ (Or.inr (by omega))).trans pivot
  let c5 : Config w := {c4.assign (p+5) (v key) with pc:=(e+6)}
  have tick5 : Seg p R ω c4 1 c5 := by
    apply atTick f5 (by simp [permitted])
    simp only [step,f5,val5]
    simp [c5,Config.assign,pc4,Nat.add_assoc]
  have pc5 : c5.pc=(e+6) := rfl
  have seg5 : Seg p R ω c 5 c5 := chain seg4 tick5
  have m5_0 : c5.mem p=v b := by simpa [c5,Config.assign] using m4_0
  have m5_1 : c5.mem (p+1)=v q := by simpa [c5,Config.assign] using m4_1
  have m5_2 : c5.mem (p+2)=v 1 := by simpa [c5,Config.assign] using m4_2
  have m5_5 : c5.mem (p+5)=v key := by simp [c5,Config.assign]
  have f6 : R[c5.pc]?=some (.sub (p+3) (p+1) (p+5)) := by rw [pc5];simpa [code] using box 6 (by decide)
  have val6 : c5.mem (p+1)-c5.mem (p+5)=(v q-v key) := by rw [m5_1,m5_5]
  let c6 : Config w := {c5.assign (p+3) ((v q-v key)) with pc:=(e+7)}
  have tick6 : Seg p R ω c5 1 c6 := by
    apply atTick f6 (by simp [permitted])
    simp only [step,f6,val6]
    simp [c6,Config.assign,pc5,Nat.add_assoc]
  have pc6 : c6.pc=(e+7) := rfl
  have seg6 : Seg p R ω c 6 c6 := chain seg5 tick6
  have m6_0 : c6.mem p=v b := by simpa [c6,Config.assign] using m5_0
  have m6_1 : c6.mem (p+1)=v q := by simpa [c6,Config.assign] using m5_1
  have m6_2 : c6.mem (p+2)=v 1 := by simpa [c6,Config.assign] using m5_2
  have m6_3 : c6.mem (p+3)=(v q-v key) := by simp [c6,Config.assign]
  have m6_5 : c6.mem (p+5)=v key := by simpa [c6,Config.assign] using m5_5
  have f7 : R[c6.pc]?=some (.bltz (p+3) (e+11)) := by rw [pc6];simpa [code] using box 7 (by decide)
  let c7 : Config w := {c6 with pc:=(e+8)}
  have val7 : (c6.mem (p+3)).msb=false := by
    rw [m6_3]; change ((BitVec.ofNat w q)-(BitVec.ofNat w key)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick7 : Seg p R ω c6 1 c7 := by
    apply atTick f7 (by simp [permitted])
    simp only [step,f7,val7]
    simp [c7,Config.assign,pc6,Nat.add_assoc]
  have pc7 : c7.pc=(e+8) := rfl
  have seg7 : Seg p R ω c 7 c7 := chain seg6 tick7
  have m7_0 : c7.mem p=v b := by simpa [c7,Config.assign] using m6_0
  have m7_1 : c7.mem (p+1)=v q := by simpa [c7,Config.assign] using m6_1
  have m7_2 : c7.mem (p+2)=v 1 := by simpa [c7,Config.assign] using m6_2
  have m7_5 : c7.mem (p+5)=v key := by simpa [c7,Config.assign] using m6_5
  have f8 : R[c7.pc]?=some (.sub (p+3) (p+5) (p+1)) := by rw [pc7];simpa [code] using box 8 (by decide)
  have val8 : c7.mem (p+5)-c7.mem (p+1)=(v key-v q) := by rw [m7_5,m7_1]
  let c8 : Config w := {c7.assign (p+3) ((v key-v q)) with pc:=(e+9)}
  have tick8 : Seg p R ω c7 1 c8 := by
    apply atTick f8 (by simp [permitted])
    simp only [step,f8,val8]
    simp [c8,Config.assign,pc7,Nat.add_assoc]
  have pc8 : c8.pc=(e+9) := rfl
  have seg8 : Seg p R ω c 8 c8 := chain seg7 tick8
  have m8_0 : c8.mem p=v b := by simpa [c8,Config.assign] using m7_0
  have m8_1 : c8.mem (p+1)=v q := by simpa [c8,Config.assign] using m7_1
  have m8_2 : c8.mem (p+2)=v 1 := by simpa [c8,Config.assign] using m7_2
  have m8_3 : c8.mem (p+3)=(v key-v q) := by simp [c8,Config.assign]
  have f9 : R[c8.pc]?=some (.bltz (p+3) (e+14)) := by rw [pc8];simpa [code] using box 9 (by decide)
  let c9 : Config w := {c8 with pc:=(e+10)}
  have val9 : (c8.mem (p+3)).msb=false := by
    rw [m8_3]; change ((BitVec.ofNat w key)-(BitVec.ofNat w q)).msb=_
    rw [natSign _ _ (by omega) (by omega)];simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  have tick9 : Seg p R ω c8 1 c9 := by
    apply atTick f9 (by simp [permitted])
    simp only [step,f9,val9]
    simp [c9,Config.assign,pc8,Nat.add_assoc]
  have pc9 : c9.pc=(e+10) := rfl
  have seg9 : Seg p R ω c 9 c9 := chain seg8 tick9
  have m9_0 : c9.mem p=v b := by simpa [c9,Config.assign] using m8_0
  have m9_1 : c9.mem (p+1)=v q := by simpa [c9,Config.assign] using m8_1
  have m9_2 : c9.mem (p+2)=v 1 := by simpa [c9,Config.assign] using m8_2
  have f10 : R[c9.pc]?=some (.jmp done) := by rw [pc9];simpa [code] using box 10 (by decide)
  let c10 : Config w := {c9 with pc:=done}
  have tick10 : Seg p R ω c9 1 c10 := by
    apply atTick f10 (by simp [permitted])
    simp only [step,f10]
    simp [c10,Config.assign,pc9,Nat.add_assoc]
  have pc10 : c10.pc=done := rfl
  have seg10 : Seg p R ω c 10 c10 := chain seg9 tick10
  have m10_0 : c10.mem p=v b := by simpa [c10,Config.assign] using m9_0
  have m10_1 : c10.mem (p+1)=v q := by simpa [c10,Config.assign] using m9_1
  have m10_2 : c10.mem (p+2)=v 1 := by simpa [c10,Config.assign] using m9_2
  exact ⟨c10,seg10,pc10,m10_0,m10_1,m10_2⟩
private theorem scale_four (t : Tree) (b : ℕ) (k : Route → Route) :
    words t=4*(catalog b k t).length := by
  induction t generalizing b k with
  | empty => rfl
  | node l x r il ir =>
    simp only [catalog,List.length_append,List.length_cons,List.length_nil,words]
    rw [il (b+4) (fun g => k ⟨g.lower,g.equal,g.upper++[.one x,.sub r],g.steps+1⟩),
        ir _ (fun g => k ⟨[.sub l,.one x]++g.lower,g.equal,g.upper,g.steps+1⟩)]
    ring

private theorem address_at (t : Tree) (b : ℕ) (k : Route → Route) (n : ℕ) :
    ∀ z, (catalog b k t)[n]?=some z → z.1=b+4*n := by
  induction t generalizing b k n with
  | empty =>
    cases n with
    | zero => intro z eq;obtain rfl := Option.some.inj eq.symm;simp
    | succ n => simp [catalog]
  | node l x r il ir =>
    let kl := fun g : Route => k ⟨g.lower,g.equal,g.upper++[.one x,.sub r],g.steps+1⟩
    let kr := fun g : Route => k ⟨[.sub l,.one x]++g.lower,g.equal,g.upper,g.steps+1⟩
    let L := catalog (b+4) kl l
    let H := catalog (b+4+words l) kr r
    cases n with
    | zero => intro z eq;obtain rfl := Option.some.inj eq.symm;simp
    | succ n =>
      intro z eq
      change (L++H)[n]?=some z at eq
      by_cases h : n<L.length
      · rw [List.getElem?_append_left h] at eq
        have v := il _ kl n z eq
        omega
      · rw [List.getElem?_append_right (by omega : L.length≤n)] at eq
        have v := ir (b+4+words l) kr (n-L.length) z eq
        have s : words l=4*L.length := scale_four .. 
        omega

private theorem route_lookup (t : Tree) (b q : ℕ) :
    ((catalog b id t).map Prod.snd)[(answer q b t-b)/4]?=some (route q t) := by
  have h := known t b q id
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
  have eq' : (catalog b id t)[i]?=some (answer q b t,route q t) := by rw [List.getElem?_eq_getElem hi];exact congrArg some eq
  have atAddr := address_at t b id i _ eq'
  change answer q b t=b+4*i at atAddr
  rw [show (answer q b t-b)/4=i by omega,List.getElem?_map,eq'];rfl

private theorem nativeLoop {w p e done : ℕ} {R : Program} (box : Box p e done R)
    (ω : ℕ → BitVec w) (t : Tree) (q b : ℕ) (c : Config w)
    (safe : p+6≤b) (bound : b+words t<2^w) (word : 1<2^(w-1))
    (cap : ∀ a∈contents t,a.1<2^(w-1)) (qb : q<2^(w-1))
    (data : stored c.mem b (image b t))
    (start : c.pc=e+1) (node : c.mem p=BitVec.ofNat w b) (query : c.mem (p+1)=BitVec.ofNat w q)
    (unit : c.mem (p+2)=1) :
    ∃ n≤13*(route q t).steps+3, ∃ d, Seg p R ω c n d ∧ d.pc=done ∧ d.mem p=BitVec.ofNat w (answer q b t) := by
  induction t generalizing b c with
  | empty =>
    have tag : c.mem b=BitVec.ofNat w 0 := by simpa [image] using data 0 (by simp [image])
    obtain ⟨d,h,pc,m,_⟩ := block_leaf box ω c b q safe (by change b+4<_ at bound;omega) word start node query unit tag
    exact ⟨3,le_rfl,d,h,pc,m⟩
  | node l x r il ir =>
    let baseR := b+4+words l
    let hrow := [1,x.1,b+4,baseR]
    change stored c.mem b ((hrow++image (b+4) l)++image baseR r) at data
    obtain ⟨pl,pr⟩ := stored_append data
    obtain ⟨hh,pt⟩ := stored_append pl
    have hh0 : c.mem b=BitVec.ofNat w 1 := by simpa [hrow] using hh 0 (by simp [hrow])
    have hh1 : c.mem (b+1)=BitVec.ofNat w x.1 := hh 1 (by simp [hrow])
    have hh2 : c.mem (b+2)=BitVec.ofNat w (b+4) := hh 2 (by simp [hrow])
    have hh3 : c.mem (b+3)=BitVec.ofNat w baseR := hh 3 (by simp [hrow])
    have pos := cap x (by simp [contents])
    have limit : b+(4+words l+words r)<2^w := bound
    have boxcap : b+3<2^w := by omega
    by_cases h : q<x.1
    · obtain ⟨d,hp,pc,m0,m1,m2⟩ := block_low box ω c b q safe boxcap word x.1 pos qb h (b+4) start node query unit hh0 hh1 hh2
      have dt : stored d.mem (b+4) (image (b+4) l) :=
        stored_frame (lastFrame hp) (by omega) pt
      obtain ⟨n,lim,last,tail,endpc,ret⟩ := il (b+4) d (by omega) (by omega)
        (fun z hz => cap z (by simp [contents,hz])) dt pc m0 m1 m2
      refine ⟨10+n,?_,last,chain hp tail,endpc,?_⟩
      · simp [route,h];omega
      · simpa [answer,h] using ret
    · by_cases j : x.1<q
      · obtain ⟨d,hp,pc,m0,m1,m2⟩ := block_high box ω c b q safe boxcap word x.1 pos qb j baseR start node query unit hh0 hh1 hh3
        have len : (hrow++image (b+4) l).length=4+words l := by simp [hrow,(sizes l _).1];omega
        rw [len] at pr
        have dt : stored d.mem baseR (image baseR r) :=
          stored_frame (lastFrame hp) (by dsimp [baseR];omega) (by simpa only [baseR,Nat.add_assoc] using pr)
        obtain ⟨n,lim,last,tail,endpc,ret⟩ := ir baseR d (by dsimp [baseR];omega) (by dsimp [baseR];omega)
          (fun z hz => cap z (by simp [contents,hz])) dt pc m0 m1 m2
        refine ⟨13+n,?_,last,chain hp tail,endpc,?_⟩
        · simp [route,h,j];omega
        · simpa [answer,h,j,baseR] using ret
      · obtain ⟨d,hp,pc,m0,m1,m2⟩ := block_hit box ω c b q safe boxcap word x.1 pos qb (by omega) start node query unit hh0 hh1
        exact ⟨10,by simp [route,h,j],d,hp,pc,by simpa [answer,h,j] using m0⟩

theorem solution (R : Program) (reg entry done : ℕ)
    (block : ∀ i<18,R[entry+i]?=(code reg entry done)[i]?)
    (xs : List Item) (pos : ∀ x∈xs,0<x.2) (b q w : ℕ) (ω : ℕ → BitVec w) (c : Config w)
    (word : 1<2^(w-1)) (keys : ∀ a∈xs,a.1<2^(w-1)) (qb : q<2^(w-1))
    (safe : reg+6≤b) (bound : b+(8*xs.length+4)<2^w)
    (start : c.pc=entry) (node : c.mem reg=BitVec.ofNat w b) (query : c.mem (reg+1)=BitVec.ofNat w q)
    (data : let tr := build (Nat.log 2 (mass xs)+1) xs; stored c.mem b (image b tr)) :
    let tr := build (Nat.log 2 (mass xs)+1) xs
    (image b tr).length=8*xs.length+4 ∧
    ∃ n≤13*(route q tr).steps+4, let dest := run R ω c n
      dest.pc=done ∧ dest.mem reg=BitVec.ofNat w (answer q b tr) ∧
      ((catalog b id tr).map Prod.snd)[((dest.mem reg).toNat-b)/4]?=some (route q tr) ∧
      (∀ j<n,¬IsCompleted R (run R ω c j)) ∧ ∀ j≤n, let v := run R ω c j
        v.input=c.input ∧ v.output=c.output ∧ v.coinPos=c.coinPos ∧
        ∀ i, i<reg ∨ reg+6 ≤ i → v.mem i=c.mem i := by
  let tr := build (Nat.log 2 (mass xs)+1) xs
  have eq : contents tr=xs := (weighted_errata_group_cover xs pos).1
  have size : words tr=8*xs.length+4 := (sizes tr b).2.trans (by rw [eq])
  have imageLen := (sizes tr b).1.trans size
  refine ⟨imageLen,?_⟩
  obtain ⟨d,setup,pc,m0,m1,m2⟩ := block_init block ω c b q start node query
  have ⟨n,len,endState,seg,leave,out⟩ := nativeLoop block ω tr q b d safe (size ▸ bound) word
    (by simpa only [eq] using keys) qb (stored_frame (lastFrame setup) safe data) pc m0 m1 m2
  have path := chain setup seg
  have ah : answer q b tr < 2^w := by
    obtain ⟨i,hi,el⟩ := List.getElem_of_mem (known tr b q id)
    have h := address_at tr b id i (answer q b tr,route q tr) (by rw [List.getElem?_eq_getElem hi];exact congrArg some el)
    have s := scale_four tr b id
    change answer q b tr=b+4*i at h
    omega
  have ret : (endState.mem reg).toNat=answer q b tr := by rw [out];exact Nat.mod_eq_of_lt ah
  refine ⟨1+n,by change 1+n≤13*(route q tr).steps+4;omega,?_⟩
  simp only [path.last]
  exact ⟨leave,out,by rw [ret];exact route_lookup ..,path.ready,path.frame⟩
