-- Prove2me | solution 1 for PPSLattice.memCircuit_eval_encvec
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:44:04.101588+00:00
-- url     : https://prove2.me/submissions/5e39cb52-0f41-45e5-9176-2f3f8ddcf830

import Definitions.hex_61.hex_e3.Def_PPSLattice_memCircuit
import Definitions.hex_18.hex_26.Def_PPSLattice_encvec
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

end PPSLattice

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice

private abbrev Gates := List (ℕ × ℕ)

private def applyNand (ws : Str) (g : ℕ × ℕ) : Str :=
  ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)]

private def evalWires (x : Str) (gs : Gates) : Str := gs.foldl applyNand x

private def extG (gs gs' : Gates) : Prop := ∃ more, gs' = gs ++ more

private theorem extG_trans {g₁ g₂ g₃ : Gates} (h₁ : extG g₁ g₂) (h₂ : extG g₂ g₃) : extG g₁ g₃ := by
  obtain ⟨a,rfl⟩ := h₁
  obtain ⟨b,rfl⟩ := h₂
  exact ⟨a++b,by simp [List.append_assoc]⟩

private theorem wireLength (x : Str) (gs : Gates) : (evalWires x gs).length = x.length+gs.length := by
  unfold evalWires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, applyNand, List.length_append,List.length_cons,List.length_nil] <;> omega

private theorem wires_ext {gs gs' : Gates} (x : Str) (h : extG gs gs') :
    ∃ suffix, evalWires x gs' = evalWires x gs ++ suffix := by
  obtain ⟨more,rfl⟩ := h
  unfold evalWires
  rw [List.foldl_append]
  generalize gs.foldl applyNand x = w
  induction more generalizing w with
  | nil => exact ⟨[],by simp⟩
  | cons g gs ih =>
    obtain ⟨s,hs⟩ := ih (applyNand w g)
    exact ⟨[!(w.getD g.1 false && w.getD g.2 false)]++s,
      by simpa [applyNand,List.append_assoc] using hs⟩

private def Ok (x : Str) (gs : Gates) (ws : List ℕ) : Prop :=
  ∀ w ∈ ws, w < (evalWires x gs).length

private def readings (x : Str) (gs : Gates) (ws : List ℕ) : Str :=
  ws.map fun j => (evalWires x gs).getD j false

private theorem ok_advance {x : Str} {gs gs' : Gates} {ws : List ℕ}
    (hOk : Ok x gs ws) (h : extG gs gs') : Ok x gs' ws := by
  obtain ⟨suffix,hs⟩ := wires_ext x h
  intro j hj
  have h := hOk j hj
  simp only [hs,List.length_append]
  omega

private theorem read_advance {x : Str} {gs gs' : Gates} {ws : List ℕ}
    (hOk : Ok x gs ws) (h : extG gs gs') :
    readings x gs' ws = readings x gs ws := by
  obtain ⟨suffix,hs⟩ := wires_ext x h
  unfold readings
  apply List.map_congr_left
  intro j hj
  rw [hs,List.getD_append _ _ _ _ (hOk j hj)]

private theorem wireAppend (x : Str) (g : Gates) (a b : ℕ) :
    evalWires x (g++[(a,b)]) = evalWires x g ++ [!((evalWires x g).getD a false && (evalWires x g).getD b false)] := by
  simp [evalWires,applyNand,List.foldl_append]

private theorem gateVal (x : Str) (g : Gates) (a b : ℕ) :
    (evalWires x (g++[(a,b)])).getD (x.length+g.length) false =
      !((evalWires x g).getD a false && (evalWires x g).getD b false) := by
  rw [wireAppend, ← wireLength x g, List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem append_gate_get {x : Str} {g : Gates} {a b j : ℕ}
    (h : j < (evalWires x g).length) :
    (evalWires x (g++[(a,b)])).getD j false = (evalWires x g).getD j false := by
  rw [wireAppend,List.getD_append _ _ _ _ h]

private theorem gateOp_correct (x : Str) (g : Gates) (a b : ℕ) (op : Bool)
    (ha : a < (evalWires x g).length) (hb : b < (evalWires x g).length) :
    let r := gateOp x.length op g a b
    extG g r.1 ∧ r.2 < (evalWires x r.1).length ∧
      (evalWires x r.1).getD r.2 false =
        (if op then ((evalWires x g).getD a false || (evalWires x g).getD b false)
          else ((evalWires x g).getD a false && (evalWires x g).getD b false)) := by
  let w := x.length+g.length
  have hw : w = (evalWires x g).length := (wireLength x g).symm
  cases op
  · change extG g (g++[(a,b),(w,w)]) ∧ w+1 < (evalWires x (g++[(a,b),(w,w)])).length ∧ _
    refine ⟨⟨_,rfl⟩,by simp [wireLength,w] <;> omega,?_⟩
    have hGs : g++[(a,b),(w,w)] = (g++[(a,b)])++[(w,w)] := by simp [List.append_assoc]
    have hW : w+1 = x.length+(g++[(a,b)]).length := by simp [w] <;> omega
    change (evalWires x (g++[(a,b),(w,w)])).getD (w+1) false = _
    rw [hGs,hW,gateVal]
    have h := gateVal x g a b
    change (evalWires x (g++[(a,b)])).getD w false = _ at h
    rw [h]
    cases (evalWires x g).getD a false <;> cases (evalWires x g).getD b false <;> rfl
  · change extG g (g++[(a,a),(b,b),(w,w+1)]) ∧ w+2 < (evalWires x (g++[(a,a),(b,b),(w,w+1)])).length ∧ _
    refine ⟨⟨_,rfl⟩,by simp [wireLength,w] <;> omega,?_⟩
    have hGs : g++[(a,a),(b,b),(w,w+1)] = ((g++[(a,a)])++[(b,b)])++[(w,w+1)] := by simp [List.append_assoc]
    have hW : w+2 = x.length+((g++[(a,a)])++[(b,b)]).length := by simp [w] <;> omega
    change (evalWires x (g++[(a,a),(b,b),(w,w+1)])).getD (w+2) false = _
    rw [hGs,hW,gateVal]
    have h1 : w < (evalWires x (g++[(a,a)])).length := by simp [wireLength,w] <;> omega
    rw [append_gate_get h1]
    have h := gateVal x g a a
    change (evalWires x (g++[(a,a)])).getD w false = _ at h
    rw [h]
    have hc : w+1 = x.length+(g++[(a,a)]).length := by simp [w] <;> omega
    rw [hc,gateVal,append_gate_get hb]
    cases (evalWires x g).getD a false <;> cases (evalWires x g).getD b false <;> rfl

private def mergeBool (op : Bool) : Str → Str
  | a::b::xs => (if op then a || b else a && b) :: mergeBool op xs
  | xs => xs

private theorem treeLevel_eval (x : Str) (op : Bool) (gs : Gates) (ws : List ℕ)
    (hOk : Ok x gs ws) :
    let r := treeLevel x.length op gs ws
    extG gs r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 = mergeBool op (readings x gs ws) := by
  cases ws with
  | nil => exact ⟨⟨[],by simp [treeLevel]⟩,hOk,rfl⟩
  | cons a ws =>
    cases ws with
    | nil => exact ⟨⟨[],by simp [treeLevel]⟩,hOk,rfl⟩
    | cons b ws =>
      let gate := gateOp x.length op gs a b
      let tail := treeLevel x.length op gate.1 ws
      have ha := hOk a (by simp)
      have hb := hOk b (by simp)
      obtain ⟨hE,hGate,hBit⟩ := gateOp_correct x gs a b op ha hb
      have hOkTail : Ok x gs ws := fun j hj => hOk j (by simp [hj])
      obtain ⟨hTail,hTo,hReads⟩ := treeLevel_eval x op gate.1 ws (ok_advance hOkTail hE)
      change extG gs tail.1 ∧ Ok x tail.1 (gate.2::tail.2) ∧
        readings x tail.1 (gate.2::tail.2) = mergeBool op (readings x gs (a::b::ws))
      refine ⟨extG_trans hE hTail,?_,?_⟩
      · have hh := ok_advance (ws := [gate.2]) (fun _ h => by simpa using (List.mem_singleton.mp h ▸ hGate)) hTail
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hh gate.2 (by simp)
        · exact hTo j hj
      · have hRead := read_advance (ws := [gate.2])
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hGate) hTail
        have hRead' : (evalWires x tail.1).getD gate.2 false = (evalWires x gate.1).getD gate.2 false := by
          simpa [readings] using hRead
        change (evalWires x tail.1).getD gate.2 false :: readings x tail.1 tail.2 = _
        rw [hRead', hReads, read_advance hOkTail hE]
        rw [show (evalWires x gate.1).getD gate.2 false = _ from hBit]
        rfl
termination_by ws.length

private def foldBool (op : Bool) (xs : Str) : Bool :=
  if op then xs.any id else xs.all id

private theorem foldBool_merge (op : Bool) (xs : Str) : foldBool op (mergeBool op xs) = foldBool op xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      have h := foldBool_merge op xs
      cases op <;> simp [mergeBool,foldBool,List.any_cons,List.all_cons,Bool.and_assoc,Bool.or_assoc] at h ⊢ <;> rw [h]
termination_by xs.length

private theorem merge_length (op : Bool) (xs : Str) : (mergeBool op xs).length = (xs.length+1)/2 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp [mergeBool]
    | cons b xs =>
      simp only [mergeBool,List.length_cons,merge_length op xs]
      omega
termination_by xs.length

private theorem treeReduce_eval (x : Str) (op : Bool) (k : ℕ) (gs : Gates) (ws : List ℕ)
    (hOk : Ok x gs ws) (hne : 0 < ws.length) (hSize : ws.length ≤ 2^k) :
    let r := treeReduce x.length op k gs ws
    extG gs r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 = [foldBool op (readings x gs ws)] := by
  induction k generalizing gs ws with
  | zero =>
    have h : ws.length = 1 := by simp at hSize <;> omega
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp h
    refine ⟨⟨[],by simp [treeReduce]⟩,hOk,?_⟩
    cases op <;> simp [treeReduce,readings,foldBool]
  | succ k ih =>
    let level := treeLevel x.length op gs ws
    have ⟨he,hL,hR⟩ := treeLevel_eval x op gs ws hOk
    have hLen : level.2.length = (ws.length+1)/2 := by
      change readings x level.1 level.2 = _ at hR
      simpa only [readings,List.length_map,merge_length] using congrArg List.length hR
    have hP : 0 < level.2.length := by omega
    have hS : level.2.length ≤ 2^k := by rw [pow_succ] at hSize <;> omega
    have ⟨he',hL',hR'⟩ := ih level.1 level.2 hL hP hS
    simp only [treeReduce]
    refine ⟨extG_trans he he',hL',?_⟩
    rw [hR',hR,foldBool_merge]

private def literal (k s : ℕ) (p : Gates × List ℕ) (j : ℕ) : Gates × List ℕ :=
  if (s-1).testBit j then (p.1,p.2++[j])
  else (p.1++[(j,j)],p.2++[k+p.1.length])

private def matchBit (x : Str) (s j : ℕ) : Bool :=
  decide (x.getD j false = (s-1).testBit j)

private theorem readInput {x : Str} {gs : Gates} {j : ℕ} (hj : j < x.length) :
    (evalWires x gs).getD j false = x.getD j false := by
  obtain ⟨s,hs⟩ := wires_ext x (show extG [] gs from ⟨gs,by simp⟩)
  change evalWires x gs = x ++ s at hs
  rw [hs,List.getD_append _ _ _ _ hj]

private theorem literal_eval (x : Str) (s : ℕ) (acc : Gates × List ℕ) (j : ℕ)
    (hOk : Ok x acc.1 acc.2) (hj : j < x.length) :
    let r := literal x.length s acc j
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ [matchBit x s j] := by
  cases h : (s-1).testBit j
  · simp only [literal,h,Bool.false_eq_true,↓reduceIte]
    change extG acc.1 (acc.1++[(j,j)]) ∧ Ok x (acc.1++[(j,j)]) (acc.2++[x.length+acc.1.length]) ∧ _
    have hE : extG acc.1 (acc.1++[(j,j)]) := ⟨_,rfl⟩
    refine ⟨hE,?_,?_⟩
    · intro u hu
      rcases (List.mem_append.mp hu) with h | h
      · exact ok_advance hOk hE u h
      · obtain rfl := List.mem_singleton.mp h
        simp [wireLength]
    · have he := read_advance hOk hE
      have hv := gateVal x acc.1 j j
      change readings x (acc.1++[(j,j)]) (acc.2++[x.length+acc.1.length]) = _
      simp only [readings,List.map_append,List.map_cons,List.map_nil] at he ⊢
      rw [he,hv,readInput hj]
      cases hX : x.getD j false <;> simp only [matchBit,h,hX] <;> rfl
  · simp only [literal,h,↓reduceIte]
    change extG acc.1 acc.1 ∧ Ok x acc.1 (acc.2++[j]) ∧ _
    refine ⟨⟨[],by simp⟩,?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with ha | ha
      · exact hOk u ha
      · obtain rfl := List.mem_singleton.mp ha
        rw [wireLength]
        omega
    · change readings x acc.1 (acc.2++[j]) = _
      simp only [readings,List.map_append,List.map_cons,List.map_nil,readInput hj]
      cases hX : x.getD j false <;> simp only [matchBit,h,hX] <;> rfl

private theorem literals_eval (x : Str) (s : ℕ) (acc : Gates × List ℕ) (js : List ℕ)
    (hOk : Ok x acc.1 acc.2) (hj : ∀ j ∈ js, j < x.length) :
    let r := js.foldl (literal x.length s) acc
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ js.map (matchBit x s) := by
  induction js generalizing acc with
  | nil => exact ⟨⟨[],by simp⟩,hOk,by simp⟩
  | cons j js ih =>
    obtain ⟨hE,hO,hR⟩ := literal_eval x s acc j hOk (hj j (by simp))
    obtain ⟨hE',hO',hR'⟩ := ih (literal x.length s acc j) hO (fun j hj' => hj j (by simp [hj']))
    refine ⟨extG_trans hE hE',hO',?_⟩
    simp only [List.foldl_cons,hR',hR,List.append_assoc,List.cons_append,List.nil_append,List.map_cons]

private def clause (k : ℕ) (acc : Gates × List ℕ) (s : ℕ) : Gates × List ℕ :=
  let lit := (List.range k).foldl (literal k s) (acc.1,[])
  let r := if k = 0 then
      (lit.1++[(k+lit.1.length,k+lit.1.length)],k+lit.1.length)
    else
      let t := treeReduce k false (Nat.clog 2 k) lit.1 lit.2
      (t.1,t.2.headD 0)
  (r.1,acc.2++[r.2])

private def matchesRow (x : Str) (s : ℕ) : Bool :=
  foldBool false ((List.range x.length).map (matchBit x s))

private theorem clause_extend_value {x : Str} {old : Gates × List ℕ} {gs : Gates} {j : ℕ} {bit : Bool}
    (he : extG old.1 gs) (hOld : Ok x old.1 old.2) (hj : j < (evalWires x gs).length)
    (hv : (evalWires x gs).getD j false = bit) :
    extG old.1 gs ∧ Ok x gs (old.2++[j]) ∧ readings x gs (old.2++[j]) =
      readings x old.1 old.2 ++ [bit] := by
  refine ⟨he,?_,?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact ok_advance hOld he u h
    · obtain rfl := List.mem_singleton.mp h
      exact hj
  · have hR := read_advance hOld he
    simp only [readings,List.map_append,List.map_cons,List.map_nil,hv] at hR ⊢
    rw [hR]

private theorem clause_eval (x : Str) (acc : Gates × List ℕ) (s : ℕ) (hOld : Ok x acc.1 acc.2) :
    let r := clause x.length acc s
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ [matchesRow x s] := by
  by_cases hz : x.length = 0
  · have h1 : matchesRow x s = true := by simp [matchesRow,hz,foldBool]
    simp only [clause,hz,List.range_zero,List.foldl_nil,↓reduceIte,h1]
    let w := x.length+acc.1.length
    have hw : w = (evalWires x acc.1).length := (wireLength x acc.1).symm
    have hu : w < (evalWires x (acc.1++[(w,w)])).length := by simp [wireLength,w] <;> omega
    have hv : (evalWires x (acc.1++[(w,w)])).getD w false = true := by
      have ht := gateVal x acc.1 w w
      change (evalWires x (acc.1++[(w,w)])).getD w false = _ at ht
      have hRead : (evalWires x acc.1).getD w false = false := List.getD_eq_default _ _ (by omega)
      rw [hRead] at ht
      exact ht
    simpa only [w,hz,Nat.zero_add] using clause_extend_value (old := acc) ⟨_,rfl⟩ hOld hu hv
  · let lit := (List.range x.length).foldl (literal x.length s) (acc.1,[])
    let tree := treeReduce x.length false (Nat.clog 2 x.length) lit.1 lit.2
    have ⟨he,hL,hReads⟩ := literals_eval x s (acc.1,[]) (List.range x.length)
      (fun j h => by simp at h) (fun j h => List.mem_range.mp h)
    have hl : lit.2.length = x.length := by
      simpa [lit,readings] using congrArg List.length hReads
    obtain ⟨hEt,hOk,hRt⟩ := treeReduce_eval x false (Nat.clog 2 x.length) lit.1 lit.2 hL
      (by omega) (hl ▸ Nat.le_pow_clog (by decide : 1 < 2) x.length)
    have hResultLen : tree.2.length = 1 := by
      simpa only [tree,readings,List.length_map,List.length_cons,List.length_nil] using congrArg List.length hRt
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hResultLen
    have hRead : (evalWires x tree.1).getD j false = matchesRow x s := by
      change readings x tree.1 tree.2 = _ at hRt
      rw [hj] at hRt
      change readings x lit.1 lit.2 = readings x acc.1 [] ++ _ at hReads
      rw [hReads] at hRt
      simpa [readings,matchesRow] using hRt
    have hm : j ∈ tree.2 := by simp [hj]
    have hjOk : j < (evalWires x tree.1).length := hOk j hm
    have hHead : tree.2.headD 0 = j := by simp [hj]
    simp only [clause,hz,↓reduceIte]
    change extG acc.1 tree.1 ∧ Ok x tree.1 (acc.2++[tree.2.headD 0]) ∧
      readings x tree.1 (acc.2++[tree.2.headD 0]) = _
    rw [hHead]
    exact clause_extend_value (extG_trans he hEt) hOld hjOk hRead

private theorem clauses_eval (x : Str) (js : List ℕ) (acc : Gates × List ℕ) (hOld : Ok x acc.1 acc.2) :
    let r := js.foldl (clause x.length) acc
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ js.map (matchesRow x) := by
  induction js generalizing acc with
  | nil => exact ⟨⟨[],by simp⟩,hOld,by simp⟩
  | cons j js ih =>
    obtain ⟨he,ho,hr⟩ := clause_eval x acc j hOld
    obtain ⟨he',ho',hr'⟩ := ih _ ho
    refine ⟨extG_trans he he',ho',?_⟩
    simp only [List.foldl_cons,hr',hr,List.append_assoc,List.cons_append,List.nil_append,List.map_cons]

private theorem circuitEval_readings (C : RestrictedDec.Circuit) (x : Str) :
    C.eval x = readings x C.gates C.outs := by
  unfold RestrictedDec.Circuit.eval readings evalWires applyNand
  simp only [Bool.not_and]

/-- The exact mission membership circuit evaluates to a single output, the OR over the
literal matches of the fixed-width index descriptions. -/
theorem memCircuit_eval_list (N : ℕ) (S : Finset ℕ) (x : Str) (hx : x.length = Nat.clog 2 N) :
    (memCircuit N S).eval x = [(S.sort (· ≤ ·)).any (matchesRow x)] := by
  rw [circuitEval_readings]
  unfold memCircuit
  rw [← hx]
  let js := S.sort (· ≤ ·)
  let acc := js.foldl (clause x.length) ([],[])
  change readings x (if S = ∅ then ({gates := acc.1, outs := [x.length+acc.1.length]} : RestrictedDec.Circuit)
    else let t := treeReduce x.length true (Nat.clog 2 S.card) acc.1 acc.2
         ({gates := t.1, outs := [t.2.headD 0]} : RestrictedDec.Circuit)).gates _ = _
  by_cases hs : S = ∅
  · subst S
    simp [acc,js,clause,readings,evalWires,List.getD_eq_default]
  · simp only [if_neg hs]
    have ⟨he,ho,hr⟩ := clauses_eval x js ([],[]) (fun j h => by simp at h)
    have hc : acc.2.length = S.card := by
      have h := congrArg List.length hr
      simpa [acc,js,readings] using h
    have hn : 0 < acc.2.length := by
      rw [hc]
      exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)
    have hB : acc.2.length ≤ 2^(Nat.clog 2 S.card) := hc.trans_le (Nat.le_pow_clog (by decide) _)
    let t := treeReduce x.length true (Nat.clog 2 S.card) acc.1 acc.2
    obtain ⟨_,_,h⟩ := treeReduce_eval x true (Nat.clog 2 S.card) acc.1 acc.2 ho hn hB
    have hLen : t.2.length = 1 := by simpa [t,readings] using congrArg List.length h
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hLen
    have hfinal : readings x t.1 [t.2.headD 0] = [foldBool true (readings x acc.1 acc.2)] := by
      change readings x t.1 t.2 = _ at h
      simpa only [hj,List.headD] using h
    change readings x t.1 [t.2.headD 0] = _
    rw [hfinal]
    change readings x acc.1 acc.2 = _ at hr
    rw [hr]
    simp [readings,foldBool,js,List.any_map]

private theorem matchesRow_iff (x : Str) (s : ℕ) :
    matchesRow x s = true ↔ x = AvoidPlast.fixedBits x.length (s-1) := by
  unfold matchesRow foldBool
  simp only [Bool.false_eq_true,↓reduceIte,List.all_map,List.all_eq_true,Function.comp_def,id_eq,
    List.mem_range,matchBit,decide_eq_true_eq]
  constructor
  · intro h
    apply List.ext_getElem
    · simp [AvoidPlast.fixedBits]
    · intro i hi hj
      have hh := h i hi
      rw [List.getD_eq_getElem _ _ hi] at hh
      simpa [AvoidPlast.fixedBits] using hh
  · intro he i hi
    have hv : x.getD i false = (AvoidPlast.fixedBits x.length (s-1)).getD i false :=
      congrArg (fun w : Str => w.getD i false) he
    rw [hv]
    have hh : i < (AvoidPlast.fixedBits x.length (s-1)).length := by simpa [AvoidPlast.fixedBits] using hi
    rw [List.getD_eq_getElem _ _ hh]
    simp [AvoidPlast.fixedBits]

private theorem encvec_inj_on {N i j : ℕ} (hi : i ∈ Finset.Icc 1 N) (hj : j ∈ Finset.Icc 1 N)
    (he : encvec N i = encvec N j) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  have ht := Nat.le_pow_clog (by decide : 1 < 2) N
  have hd := congrArg decBin he
  unfold encvec at hd
  rw [decBin_fixedBits_of_lt _ _ (by omega),decBin_fixedBits_of_lt _ _ (by omega)] at hd
  omega

/-- The mission's exact membership circuit returns the membership bit on each
canonical recipient index and has exactly one output. -/
theorem _root_.solution (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
    (memCircuit N S).eval (encvec N i) = [decide (i ∈ S)] := by
  classical
  have hl : (encvec N i).length = Nat.clog 2 N := by simp [encvec,AvoidPlast.fixedBits]
  rw [memCircuit_eval_list N S _ hl]
  congr 1
  have h : (S.sort (· ≤ ·)).any (matchesRow (encvec N i)) = true ↔ i ∈ S := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,hj,hmatch⟩
      have hjS : j ∈ S := by simpa using hj
      have he : encvec N i = encvec N j := by
        have ht := (matchesRow_iff (encvec N i) j).1 hmatch
        rw [hl] at ht
        exact ht
      rwa [encvec_inj_on hi (hS hjS) he]
    · intro hiS
      exact ⟨i,by simpa using hiS,(matchesRow_iff (encvec N i) i).2 (by rw [hl]; rfl)⟩
  exact Bool.eq_iff_iff.mpr (h.trans (by simp))

end PPSLattice

#print axioms solution
