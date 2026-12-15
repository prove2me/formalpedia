-- Prove2me | solution 1 for TCS500.Atlas.pratt_quadratic_guess_transducer
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:27:26.349432+00:00
-- url     : https://prove2.me/submissions/9ace1fc8-edef-488c-a9d1-41e79e5b93d0

import Mathlib
import Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold

open AtlasA AtlasPratt
namespace GuessConstruction
private inductive Phase where
  | start | count | back | copy | advance | seek | flag (r : Fin 4) | pay (r : Fin 4)
  deriving Fintype, DecidableEq
private noncomputable def enc : Phase ≃ Fin 14 :=
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Phase = 14)
  e.trans (Equiv.swap (e .start) 0)
private theorem enc_start : enc .start = 0 := by simp [enc]
private inductive Act where
  | stop
  | go (q : Phase) (input counter : Motion) (emit : Option Bool)
private inductive Cmd where
  | single (a : Act)
  | branch (a b : Act)

private def ctrl : Phase → InSym → Bool → Cmd
  | .start, _, _ => .single (.go .count .right .stay none)
  | .count, .bit _, _ => .single (.go .count .right .right (some true))
  | .count, _, _ => .single (.go .back .left .stay (some false))
  | .back, .left, _ => .single (.go .copy .right .stay none)
  | .back, _, _ => .single (.go .back .left .stay none)
  | .copy, .bit b, _ => .single (.go .copy .right .stay (some b))
  | .copy, _, _ => .single (.go (.flag 3) .stay .stay none)
  | .flag r, _, _ => .branch .stop (.go (.pay r) .stay .stay none)
  | .pay r, _, _ =>
    let q := if _h : r.val = 0 then .advance else Phase.flag ⟨r.val-1,by omega⟩
    .branch (.go q .stay .stay (some false)) (.go q .stay .stay (some true))
  | .advance, .left, true => .single .stop
  | .advance, .left, false => .single (.go .seek .stay .left none)
  | .advance, _, _ => .single (.go (.flag 3) .left .stay none)
  | .seek, .right, _ => .single (.go (.flag 3) .stay .stay none)
  | .seek, _, _ => .single (.go .seek .right .stay none)

private def ip (x : Bits) (p : Int) (d : Motion) :=
  max 0 (min ((x.length+1 : Nat) : Int) (shift p d))
private def tailCh (ch : Nat → Bool) := fun k => ch (k+1)
private def addBit : Option Bool → Bits → Bits
  | none, ys => ys
  | some b, ys => b :: ys
private def ev (x : Bits) : Nat → Phase → Int → Int → (Nat → Bool) → Option Bits
  | 0, _, _, _, _ => none
  | t+1,q,p,j,ch =>
    let run (a : Act) (c : Nat → Bool) := match a with
      | .stop => some []
      | .go q' d e b => (ev x t q' (ip x p d) (shift j e) c).map (addBit b)
    match ctrl q (symbolAt x p) (decide (j=0)) with
    | .single a => run a ch
    | .branch a b => run (if ch 0 then b else a) (tailCh ch)

private noncomputable def nativeAct (sym : Fin 2) : Act → Operation (Fin 14) (Fin 2) (Fin 1)
  | .stop => .halt true
  | .go q d e b => .step (enc q) d (fun _ => sym) (fun _ => e) b
private noncomputable abbrev machine : TM where
  states := 13
  symbols := 1
  tapes := 1
  table q a rd :=
    let phase := enc.symm q
    let sym := if phase = .start then 1 else rd 0
    match ctrl phase a (rd 0 == 1) with
    | .single u => .one (nativeAct sym u)
    | .branch u v => .two (nativeAct sym u) (nativeAct sym v)

private def marker (j : Int) : Fin 2 := if j=0 then 1 else 0
private def marked (s : Config machine) := ∀ i j, s.tape i j = marker j
private noncomputable def after (x : Bits) (s : Config machine) (q : Phase) (d e : Motion)
    (v : Fin 2) (b : Option Bool) (tr : Bits) : Config machine :=
  { q := enc q, p := ip x s.p d, head := fun i => shift (s.head i) e
    tape := fun i z => if z = s.head i then v else s.tape i z
    lo := fun i => min (s.lo i) (shift (s.head i) e)
    hi := fun i => max (s.hi i) (shift (s.head i) e)
    trail := tr, outRev := match b with | none => s.outRev | some c => c::s.outRev }
private theorem keep (x : Bits) (s : Config machine) (q d e b tr) (hm : marked s) :
    marked (after x s q d e (s.tape 0 (s.head 0)) b tr) := by
  intro i z
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [after]
  split <;> simp_all [marked]

private def Sim (s : Config machine) (v : Option Result) (o : Option Bits) :=
  v.map Result.output = o.map (s.outRev.reverse ++ ·)
private theorem lift_step {x : Bits} {s : Config machine} {q d e val b tr} {v : Option Result} {o : Option Bits}
    (h : Sim (after x s q d e val b tr) v o) :
    Sim s v (o.map (addBit b)) := by
  cases o <;> cases b <;> simpa [Sim,after,addBit,List.append_assoc] using h

private abbrev shifted (ch : Nat → Bool) (n : Nat) := fun i => ch (n+i)

private def validAct : Act → Prop
  | .stop => True
  | .go q _ _ _ => q ≠ .start
private def validCmd : Cmd → Prop
  | .single a => validAct a
  | .branch a b => validAct a ∧ validAct b
private theorem valid_ctrl (q : Phase) (a : InSym) (b : Bool) : validCmd (ctrl q a b) := by
  cases q <;> cases a <;> cases b <;> simp [ctrl,validCmd,validAct] <;> split <;> simp

private theorem replay (x : Bits) (ch : Nat → Bool) (t : Nat) (s : Config machine)
    (q : Phase) (hq : s.q = enc q) (hm : marked s) (notStart : q ≠ .start) :
    Sim s (machine.exec x ch t s) (ev x t q s.p (s.head 0) (shifted ch s.trail.length)) := by
  induction t generalizing s q with
  | zero => rfl
  | succ t ih =>
    let cmd := ctrl q (symbolAt x s.p) (decide (s.head 0 = 0))
    have rd : (s.tape 0 (s.head 0) == 1) = decide (s.head 0 = 0) := by
      rw [hm]; by_cases h : s.head 0 = 0 <;> simp [marker,h]
    have table : machine.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i)) =
        match cmd with
        | .single u => .one (nativeAct (s.tape 0 (s.head 0)) u)
        | .branch u v => .two (nativeAct (s.tape 0 (s.head 0)) u) (nativeAct (s.tape 0 (s.head 0)) v) := by
      simp [machine,hq,notStart,rd,cmd]
    have next (q' d e b tr) (hn : q' ≠ Phase.start) :
        Sim s (machine.exec x ch t (after x s q' d e (s.tape 0 (s.head 0)) b tr))
          ((ev x t q' (ip x s.p d) (shift (s.head 0) e) (shifted ch tr.length)).map (addBit b)) :=
      lift_step (ih _ q' rfl (keep _ _ _ _ _ _ _ hm) hn)
    have valid : validCmd cmd := valid_ctrl _ _ _
    rw [TM.exec,table,ev]
    simp only [← show cmd = ctrl q (symbolAt x s.p) (decide (s.head 0 = 0)) from rfl]
    have sh0 : shifted ch s.trail.length 0 = ch s.trail.length := by simp [shifted]
    cases eq : cmd with
    | single u =>
      cases u with
      | stop => simp [Sim,nativeAct]
      | go q' d e b => exact next q' d e b _ (by simpa [eq,validCmd,validAct] using valid)
    | branch a b =>
      have tail (pick : Bool) : tailCh (shifted ch s.trail.length) = shifted ch (pick :: s.trail).length := by
        funext k; simp [tailCh,shifted,Nat.add_comm,Nat.add_left_comm]
      by_cases pick : ch s.trail.length
      · simp only [sh0,pick,if_true,tail true]
        cases b with
        | stop => simp [Sim,nativeAct]
        | go q' d e o => exact next q' d e o _ (show validCmd (.branch a (.go q' d e o)) from eq ▸ valid).2
      · simp only [sh0,pick,Bool.false_eq_true,if_false,tail false]
        cases a with
        | stop => simp [Sim,nativeAct]
        | go q' d e o => exact next q' d e o _ (show validCmd (.branch (.go q' d e o) b) from eq ▸ valid).1

private def Generates (x : Bits) (q : Phase) (p j cost : Nat) (out : (Nat → Bool) → Bits) :=
  ∀ ch t, cost ≤ t → ev x t q p j ch = some (out ch)

private theorem go {x q p j q' d e b p' j' cost out}
    (tab : ctrl q (symbolAt x (p : Nat)) (decide ((j : Nat) = 0)) = .single (.go q' d e b))
    (pos : ip x p d = (p' : Nat)) (head : shift j e = (j' : Nat))
    (h : Generates x q' p' j' cost out) :
    Generates x q p j (cost+1) (fun ch => addBit b (out ch)) := by
  intro ch t ht
  cases t with
  | zero => omega
  | succ t =>
    simp only [ev,Nat.cast_eq_zero,tab,pos,head,h ch t (by omega),Option.map_some]
private theorem stay {x : Bits} {p : Nat} (hp : p ≤ x.length+1) :
    ip x p .stay = (p : Int) := by simp [ip,shift]; omega
private theorem right {x : Bits} {p : Nat} (hp : p < x.length+1) :
    ip x p .right = ((p+1 : Nat) : Int) := by simp [ip,shift]; omega
private theorem left {x : Bits} {p : Nat} (hp : p ≤ x.length) :
    ip x (p+1 : Nat) .left = (p : Int) := by simp [ip,shift]; omega
private theorem bitAt (x : Bits) (i : Nat) (hi : i < x.length) :
    symbolAt x (i+1 : Nat) = .bit x[i] := by simp [symbolAt,hi]
private theorem rightAt (x : Bits) : symbolAt x (x.length+1 : Nat) = .right := by simp [symbolAt]
private theorem leftAt (x : Bits) : symbolAt x 0 = .left := rfl

private theorem tick (x : Bits) (p j cost k : Nat) (hp : p ≤ x.length+1)
    (r : Fin 4) (q : Phase)
    (eq : (if _h : r.val = 0 then Phase.advance else Phase.flag ⟨r.val-1,by omega⟩) = q)
    (h : Generates x q p j cost (guess k)) :
    Generates x (.flag r) p j (cost+2) (guess (k+1)) := by
  intro ch t ht
  obtain ⟨u,rfl⟩ : ∃ u, t = u+1+1 := ⟨t-2, by omega⟩
  have rem := h (tailCh (tailCh ch)) u (by omega)
  have htwo : tailCh (tailCh ch) = fun i => ch (i+2) := rfl
  subst q
  simp [htwo] at rem
  cases c : ch 0 <;> cases b : ch 1 <;>
    simp [ev,ctrl,c,stay hp,shift,show tailCh ch 0 = ch 1 from rfl,b,guess,addBit,htwo] <;> exact rem 

private theorem flags (x : Bits) (p j cost k : Nat) (hp : p ≤ x.length+1)
    (h : Generates x .advance p j cost (guess k)) (r : Nat) (hr : r < 4) :
    Generates x (.flag ⟨r,hr⟩) p j (cost+2*(r+1)) (guess (k+(r+1))) := by
  induction r with
  | zero => exact tick x p j cost k hp 0 .advance rfl h
  | succ r ih =>
    rw [show cost+2*(r+1+1) = (cost+2*(r+1))+2 by omega]
    exact tick x p j (cost+2*(r+1)) (k+(r+1)) hp ⟨r+1,hr⟩ (.flag ⟨r,by omega⟩) (by simp) (ih (by omega))

private theorem seek (x : Bits) (p j cost : Nat) (hp : p ≤ x.length+1) (f : (Nat → Bool) → Bits)
    (h : Generates x (.flag 3) (x.length+1) j cost f) :
    Generates x .seek p j (cost+(x.length+1-p)+1) f := by
  induction hp using Nat.decreasingInduction with
  | self =>
    simpa [addBit] using go (q := Phase.seek) (p := x.length+1) (j := j)
      (by rw [rightAt]; rfl) (stay (by omega)) rfl h
  | of_succ p hp ih =>
    have notEnd : symbolAt x (p : Int) ≠ .right := by
      cases p with
      | zero => exact fun h => InSym.noConfusion h
      | succ i => rw [bitAt x i (by omega)]; exact fun h => InSym.noConfusion h
    have tab : ctrl .seek (symbolAt x p) (decide (j=0)) = .single (.go .seek .right .stay none) := by
      cases hs : symbolAt x p <;> simp_all [ctrl]
    have := go tab (right hp) rfl ih
    convert this using 1 <;> (first | rfl | omega)

private def sweepCost (n j p : Nat) := 9*(p+1) + j*(10*(n+2))
private def remaining (n j p : Nat) := 4*((p+1)+j*(n+2))

private theorem sweep (x : Bits) (j p : Nat) (hp : p ≤ x.length+1) :
    Generates x (.flag 3) p j (sweepCost x.length j p) (guess (remaining x.length j p)) := by
  induction j generalizing p with
  | zero | succ j outer =>
    induction p with
    | zero =>
      first
      | have stop : Generates x .advance 0 0 1 (guess 0) := by
          intro ch t ht; cases t <;> first | omega | rfl
        simpa [sweepCost,remaining] using flags x 0 0 1 0 (by omega) stop 3 (by decide)
      | have prev := outer (x.length+1) (by omega)
        have rew := seek x 0 j _ (by omega) _ prev
        have back := go (q := Phase.advance) (p := 0) (j := j+1)
          (by rfl : ctrl .advance (symbolAt x (0 : Nat)) (decide (j+1=0)) = .single (.go .seek .stay .left none))
          (stay (by omega)) (by simp [shift]) rew
        have hh := flags x 0 (j+1) _ _ (by omega) back 3 (by decide)
        convert hh using 2 <;> simp [sweepCost,remaining,Nat.succ_mul] <;> ring
    | succ p inner =>
      have old := inner (by omega)
      have nl : symbolAt x (p+1 : Nat) ≠ .left := by
        by_cases inb : p < x.length
        · rw [bitAt x p inb]; exact fun h => InSym.noConfusion h
        · have eq : p = x.length := by omega
          subst p; rw [rightAt]; exact fun h => InSym.noConfusion h
      have tab (m : Bool) : ctrl .advance (symbolAt x (p+1 : Nat)) m =
          .single (.go (.flag 3) .left .stay none) := by
        cases he : symbolAt x (p+1 : Nat) <;> simp_all [ctrl]
      have back := go (tab _) (left (by omega)) rfl old
      have hh := flags x (p+1) _ _ _ hp back 3 (by decide)
      convert hh using 2 <;> simp [sweepCost,remaining,Nat.succ_mul] <;> ring

private def SC (n : Nat) := sweepCost n n (n+1)
private theorem copyInput (x : Bits) (i : Nat) (hi : i ≤ x.length) :
    Generates x .copy (i+1) x.length (SC x.length+(x.length-i)+1)
      (fun ch => x.drop i ++ guess (budget x.length) ch) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have h := sweep x x.length (x.length+1) (by omega)
    have eq : remaining x.length x.length (x.length+1) = budget x.length := by
      simp [remaining,budget]; ring
    rw [eq] at h
    simpa [addBit,SC] using go (q := Phase.copy) (p := x.length+1) (j := x.length)
      (by rw [rightAt]; rfl) (stay (le_refl _)) rfl h
  | of_succ p hp ih =>
    have tab : ctrl .copy (symbolAt x (p+1 : Nat)) (decide (x.length=0)) =
        .single (.go .copy .right .stay (some x[p])) := by rw [bitAt]; rfl
    have hg := go tab (right (by omega)) rfl ih
    rw [List.drop_eq_getElem_cons hp]
    convert hg using 2 <;> first | rfl | omega

private def CC (n : Nat) := SC n+n+1
private theorem rewindInput (x : Bits) (p : Nat) (hp : p ≤ x.length) :
    Generates x .back p x.length (CC x.length+p+1)
      (fun ch => x ++ guess (budget x.length) ch) := by
  induction p with
  | zero =>
    have h := copyInput x 0 (by omega)
    simpa [CC,addBit] using go (q := Phase.back) (p := 0) (j := x.length)
      (by rfl : ctrl .back (symbolAt x (0 : Nat)) (decide (x.length=0)) =
        .single (.go .copy .right .stay none)) (right (by omega)) rfl h
  | succ p ih =>
    have tab : ctrl .back (symbolAt x (p+1 : Nat)) (decide (x.length=0)) =
        .single (.go .back .left .stay none) := by rw [bitAt x p (by omega)]; rfl
    have hg := go tab (left (by omega)) rfl (ih (by omega))
    exact hg

private def RC (n : Nat) := CC n+n+1
private theorem countInput (x : Bits) (i : Nat) (hi : i ≤ x.length) :
    Generates x .count (i+1) i (RC x.length+(x.length-i)+1)
      (fun ch => List.replicate (x.length-i) true ++ false :: (x ++ guess (budget x.length) ch)) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have h := rewindInput x x.length (by omega)
    simpa [RC,addBit] using go (q := Phase.count) (p := x.length+1) (j := x.length)
      (by rw [rightAt]; rfl) (left (le_refl _)) rfl h
  | of_succ i hi ih =>
    have tab : ctrl .count (symbolAt x (i+1 : Nat)) (decide (i=0)) =
        .single (.go .count .right .right (some true)) := by rw [bitAt x i hi]; rfl
    have hg := go tab (right (by omega)) (by simp [shift]) ih
    have eq : x.length-i = (x.length-(i+1))+1 := by omega
    rw [eq,List.replicate_succ]
    exact hg

end GuessConstruction
open GuessConstruction

theorem solution :
    ∃ M : TM, M.tapes = 1 ∧ M.symbols = 1 ∧ ∀ (x : Bits) (ch : Nat → Bool),
      ∃ r : Result, M.exec x ch (poly 63 1 x.length) (initial M) = some r ∧
        r.output = pair x (guess (budget x.length) ch) := by
  refine ⟨machine,rfl,rfl,?_⟩
  intro x ch
  let t := poly 63 1 x.length - 1
  have posClock : 0 < poly 63 1 x.length := by unfold poly; positivity
  have enough : RC x.length + (x.length-0) + 1 ≤ t := by
    simp only [RC,CC,SC,sweepCost,t,poly,Nat.sub_zero]
    apply Nat.le_sub_one_of_lt
    ring_nf; omega
  have room : t+1 = poly 63 1 x.length := by
    dsimp [t]; omega
  let s := after x (initial machine) .count .right .stay 1 none []
  have mark : marked s := by
    intro i z; change (if z = 0 then (1 : Fin 2) else 0) = marker z; rfl
  have run := replay x ch t s .count rfl mark (by decide)
  have prefixDone := countInput x 0 (by omega) ch t enough
  have ps : s.p = 1 := by change ip x 0 .right = 1; simp [ip,shift]
  have evDone : ev x t .count s.p (s.head 0) (shifted ch s.trail.length) =
      some (pair x (guess (budget x.length) ch)) := by
    rw [ps]
    change ev x t .count 1 0 (fun i => ch (0+i)) = _
    simpa only [Int.natCast_one,Int.natCast_zero,Nat.zero_add,Nat.sub_zero,pair,pack,List.append_assoc,List.cons_append] using prefixDone
  rw [show Sim s (machine.exec x ch t s) (ev x t .count s.p (s.head 0) (shifted ch s.trail.length)) ↔
    (machine.exec x ch t s).map Result.output =
    (ev x t .count s.p (s.head 0) (shifted ch s.trail.length)).map (s.outRev.reverse ++ ·) from Iff.rfl] at run
  rw [evDone] at run
  cases he : machine.exec x ch t s with
  | none => simp [he] at run
  | some r =>
    have first : machine.exec x ch (t+1) (initial machine) = machine.exec x ch t s := by
      have ez : enc.symm 0 = .start := enc.symm_apply_eq.mpr enc_start.symm
      rw [TM.exec]
      simp [machine,initial,ez,ctrl,nativeAct,s,after,ip,shift]
    rw [he] at run
    exact ⟨r,by rwa [← room,first],Option.some.inj run⟩
