-- Prove2me | solution 1 for OracleSNARG.PublicLB.theorem_22
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:34:30.956479+00:00
-- url     : https://prove2.me/submissions/f89cf6a2-96b7-4e99-a7e0-ad2ff958e2fa

import Mathlib
import Definitions.hex_11.hex_8b.Def_OWFLocalDesc_Negligible
import Definitions.hex_47.hex_c2.Def_OracleSNARG_PublicLB_Majority
import Definitions.hex_fa.hex_ba.Def_OracleSNARG_PublicLB_Algorithms
import Definitions.hex_23.hex_80.Def_OracleSNARG_PublicLB_Scheme
import Definitions.hex_05.hex_39.Def_OracleSNARG_PublicLB_ProofObjects

section
set_option autoImplicit false

namespace OracleSNARG.Dev.Core
open OracleSNARG.PublicLB

theorem queries_length_le {α : Type} (t : QTree α) (O : Oracle) :
    (t.queries O).length ≤ t.depth := by
  induction t with
  | leaf a => simp [QTree.queries, QTree.depth]
  | query u k ih =>
    simp only [QTree.queries, QTree.depth, List.length_cons]
    have := ih (O u)
    have h2 : (k (O u)).depth ≤ max (k false).depth (k true).depth := by
      cases O u
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega

theorem eval_congr {α : Type} (t : QTree α) (O O' : Oracle)
    (h : ∀ u ∈ t.queries O, O' u = O u) : t.eval O' = t.eval O := by
  induction t with
  | leaf a => simp [QTree.eval]
  | query u k ih =>
    simp only [QTree.queries, List.mem_cons, forall_eq_or_imp] at h
    simp only [QTree.eval]
    rw [h.1]
    exact ih (O u) (fun v hv => h.2 v hv)

theorem pairEnc_inj {x y : List Bool} {i j : ℕ} (h : pairEnc x i = pairEnc y j) :
    x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [pairEnc] using h
    | succ j => simp [pairEnc, List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [pairEnc, List.replicate_succ] at h
    | succ j =>
      simp only [pairEnc, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih (j := j) (by simpa [pairEnc] using h)
      exact ⟨this.1, by omega⟩

theorem append_true_inj {l1 l2 : List Bool} {a b : ℕ}
    (h : l1 ++ true :: List.replicate a false = l2 ++ true :: List.replicate b false) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons c l2' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, h2⟩ := h
      have : true ∈ List.replicate a false := by
        rw [h2]; simp
      simp at this
  | cons c l1' ih =>
    cases l2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, h2⟩ := h
      have : true ∈ List.replicate b false := by
        rw [← h2]; simp
      simp at this
    | cons d l2' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1, ih h.2]

theorem xcrs_inj (n : ℕ) {c c' : List Bool} (h : xcrs n c = xcrs n c') : c = c' :=
  append_true_inj h

theorem xcrs_length (n : ℕ) {c : List Bool} (h : c.length < n) : (xcrs n c).length = n := by
  simp [xcrs]; omega

end OracleSNARG.Dev.Core
end

section
set_option autoImplicit false

namespace OracleSNARG.Dev.Circ
open OracleSNARG.PublicLB OracleSNARG.Dev.Core

def prevW (j : ℕ) : ℕ := if j = 0 then 0 else 2 + 6 * (j - 1)

def blk (j : ℕ) : List Gate :=
  [.inputLen 0 j, .input 0 j, .and (2 + 6 * j) (3 + 6 * j), .not (2 + 6 * j),
    .and (5 + 6 * j) (prevW j), .or (4 + 6 * j) (6 + 6 * j)]

def gatesOf (m : ℕ) : List Gate := [.const true, .const false] ++ (List.range m).flatMap blk

def chooser (m : ℕ) : RCircuit where
  coins := 0
  gates := gatesOf m
  outputs := [(List.range m).map fun j => (0, 7 + 6 * j)]

theorem evalGates_append (O : Oracle) (inp : List (List Bool)) (r : ℕ → Bool)
    (a b : List Gate) (vals : List Bool) :
    evalGates O inp r (a ++ b) vals = evalGates O inp r b (evalGates O inp r a vals) := by
  induction a generalizing vals with
  | nil => rfl
  | cons g a ih => simp only [List.cons_append, evalGates]; exact ih _

/-- bit `j` of `x_crs`. -/
def bitf (crs : List Bool) (j : ℕ) : Bool :=
  (decide (j < crs.length) && crs.getD j false) || (!decide (j < crs.length) && decide (j ≤ crs.length))

theorem xcrs_getD (m : ℕ) (crs : List Bool) (j : ℕ) :
    (xcrs m crs).getD j false = bitf crs j := by
  unfold xcrs bitf
  rcases lt_trichotomy j crs.length with h | h | h
  · simp [h, List.getElem?_append_left h]
  · subst h
    simp [List.getD_append_right]
  · have h1 : ¬ j < crs.length := by omega
    have h2 : ¬ j ≤ crs.length := by omega
    simp only [h1, h2, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.or_false]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    obtain ⟨t, ht⟩ : ∃ t, j - crs.length = t + 1 := ⟨j - crs.length - 1, by omega⟩
    rw [ht]
    simp [List.getD_cons_succ, List.getD_replicate]

theorem block_eval (O : Oracle) (crs : List Bool) (r : ℕ → Bool) (J : ℕ) (vals : List Bool)
    (hs : vals.length = 2 + 6 * J) (hprev : vals.getD (prevW J) false = decide (J ≤ crs.length)) :
    evalGates O [crs] r (blk J) vals =
      vals ++ [decide (J < crs.length), crs.getD J false,
        decide (J < crs.length) && crs.getD J false, !decide (J < crs.length),
        !decide (J < crs.length) && decide (J ≤ crs.length), bitf crs J] := by
  have hp : prevW J < vals.length := by
    unfold prevW; split_ifs <;> omega
  simp only [blk, evalGates, Gate.eval, List.append_assoc, List.cons_append, List.nil_append]
  simp (disch := omega) only [List.getD_append, List.getD_append_right]
  rw [hs]
  have hprev' : vals[prevW J]?.getD false = decide (J ≤ crs.length) := by
    simpa [List.getD_eq_getElem?_getD] using hprev
  simp [hprev', Nat.add_sub_add_right, bitf, List.getD_eq_getElem?_getD]

theorem gatesOf_succ (J : ℕ) : gatesOf (J + 1) = gatesOf J ++ blk J := by
  simp [gatesOf, List.range_succ, List.flatMap_append]

theorem inv_eval (O : Oracle) (crs : List Bool) (r : ℕ → Bool) (J : ℕ) :
    (evalGates O [crs] r (gatesOf J) []).length = 2 + 6 * J ∧
    (evalGates O [crs] r (gatesOf J) []).getD 0 false = true ∧
    ∀ j < J, (evalGates O [crs] r (gatesOf J) []).getD (2 + 6 * j) false = decide (j < crs.length) ∧
      (evalGates O [crs] r (gatesOf J) []).getD (7 + 6 * j) false = bitf crs j := by
  induction J with
  | zero => simp [gatesOf, evalGates, Gate.eval]
  | succ J ih =>
    obtain ⟨hl, h0, hj⟩ := ih
    set V := evalGates O [crs] r (gatesOf J) [] with hV
    have hprev : V.getD (prevW J) false = decide (J ≤ crs.length) := by
      unfold prevW
      split_ifs with h
      · subst h; simpa using h0
      · have := (hj (J - 1) (by omega)).1
        rw [this]; congr 1; apply propext; omega
    have hb := block_eval O crs r J V hl hprev
    rw [gatesOf_succ, evalGates_append]
    rw [← hV, hb]
    refine ⟨by simp [hl]; ring, ?_, ?_⟩
    · rw [List.getD_append _ _ _ _ (by omega)]; exact h0
    · intro j hjJ
      by_cases hjj : j < J
      · have := hj j hjj
        constructor
        · rw [List.getD_append _ _ _ _ (by omega)]; exact this.1
        · rw [List.getD_append _ _ _ _ (by omega)]; exact this.2
      · have : j = J := by omega
        subst this
        constructor
        · rw [List.getD_append_right _ _ _ _ (by omega), hl]; simp
        · rw [List.getD_append_right _ _ _ _ (by omega), hl]
          have : 7 + 6 * j - (2 + 6 * j) = 5 := by omega
          rw [this]; simp

theorem chooser_aux (m : ℕ) (crs : List Bool) (hc : crs.length < m) (O : Oracle) (c : ℕ → Bool) :
    (List.range m).filterMap (fun x =>
      if (evalGates O [crs] c (gatesOf m) []).getD 0 false = true then
        some ((evalGates O [crs] c (gatesOf m) []).getD (7 + 6 * x) false) else none) = xcrs m crs := by
  obtain ⟨hl, h0, hj⟩ := inv_eval O crs c m
  set V := evalGates O [crs] c (gatesOf m) [] with hV
  have : (List.range m).filterMap (fun x =>
      if V.getD 0 false = true then some (V.getD (7 + 6 * x) false) else none) =
      (List.range m).map (fun x => V.getD (7 + 6 * x) false) := by
    have hf : (fun x => if V.getD 0 false = true then some (V.getD (7 + 6 * x) false) else none) =
        fun x => some (V.getD (7 + 6 * x) false) := by
      funext x; rw [if_pos h0]
    rw [hf, List.filterMap_eq_map']
  rw [this]
  apply List.ext_getElem
  · simp [xcrs_length _ hc]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have := (hj i h1).2
    rw [this]
    have h3 := xcrs_getD m crs i
    rw [List.getD_eq_getElem _ _ h2] at h3
    exact h3.symm

theorem chooser_eval (m : ℕ) (crs : List Bool) (hc : crs.length < m) (O : Oracle)
    (r : Fin (chooser m).coins → Bool) :
    (chooser m).eval O [crs] r = [xcrs m crs] := by
  unfold RCircuit.eval chooser
  simp only [List.map_cons, List.map_nil, Function.comp, List.filterMap_map]
  rw [chooser_aux m crs hc O _]

theorem weight_sum_eq (gs : List Gate) (h : ∀ g ∈ gs, g.weight = 1) :
    (gs.map Gate.weight).sum = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h g (by simp), ih (fun g' hg' => h g' (by simp [hg']))]
    omega

theorem chooser_size (m : ℕ) : (chooser m).size = 2 + 7 * m := by
  have hw : ∀ g ∈ gatesOf m, g.weight = 1 := by
    intro g hg
    simp only [gatesOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      blk] at hg
    rcases hg with (rfl | rfl) | ⟨j, _, hg⟩
    · rfl
    · rfl
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hlen : (gatesOf m).length = 2 + 6 * m := by
    simp [gatesOf, blk, List.length_flatMap, List.sum_const_nat]
    ring
  unfold RCircuit.size chooser
  simp only [weight_sum_eq _ hw, hlen]
  simp
  ring

end OracleSNARG.Dev.Circ
end

section
set_option autoImplicit false
open Classical

namespace OracleSNARG.Dev.T22
open OracleSNARG.PublicLB OracleSNARG.Dev.Core OracleSNARG.Dev.Circ

/-- the chosen input -/
def xx (m : ℕ) (crs : List Bool) : List Bool := (xcrs m crs).take m

def Good (m : ℕ) (crs : List Bool) : Prop := crs.length < m ∨ (crs = [] ∧ m = 0)

theorem xx_of_lt {m : ℕ} {crs : List Bool} (h : crs.length < m) : xx m crs = xcrs m crs :=
  List.take_of_length_le (le_of_eq (xcrs_length _ h))

theorem xx_length {m : ℕ} {crs : List Bool} (h : Good m crs) : (xx m crs).length = m := by
  rcases h with h | ⟨_, rfl⟩
  · rw [xx_of_lt h, xcrs_length _ h]
  · simp [xx]

theorem xx_inj {m : ℕ} {c c' : List Bool} (h : Good m c) (h' : Good m c')
    (e : xx m c = xx m c') : c = c' := by
  rcases h with h | ⟨h1, h2⟩
  · rcases h' with h' | ⟨h1', h2'⟩
    · rw [xx_of_lt h, xx_of_lt h'] at e
      exact xcrs_inj _ e
    · omega
  · rcases h' with h' | ⟨h1', _⟩
    · omega
    · rw [h1, h1']

theorem chooser_xx (m : ℕ) (crs : List Bool) (h : Good m crs) (O : Oracle)
    (r : Fin (chooser m).coins → Bool) : (chooser m).eval O [crs] r = [xx m crs] := by
  rcases h with h | ⟨rfl, rfl⟩
  · rw [chooser_eval m crs h O r, xx_of_lt h]
  · rfl

/-! ### The adversary circuit -/

def coinOf (A : RCircuit) (r : Fin A.coins → Bool) : ℕ → Bool :=
  fun j => if h : j < A.coins then r ⟨j, h⟩ else false

/-- translation of a prover gate into the adversary; `o` is the wire offset -/
def tr (m L o : ℕ) (c : ℕ → Bool) : Gate → Gate
  | .const b => .const b
  | .input 0 j => .input 0 j
  | .input 1 j => if j < m then .and (7 + 6 * j) (7 + 6 * j) else .const false
  | .input (_ + 2) _ => .const false
  | .inputLen 0 j => .inputLen 0 j
  | .inputLen 1 j => .const (decide (j < m))
  | .inputLen (_ + 2) _ => .const false
  | .coin j => .const (c j)
  | .not a => .not (a + o)
  | .and a b => .and (a + o) (b + o)
  | .or a b => .or (a + o) (b + o)
  | .oracle q => if q.length < L then .oracle (q.map (· + o)) else .const true

theorem tr_weight (m L o : ℕ) (c : ℕ → Bool) (g : Gate) : (tr m L o c g).weight ≤ g.weight := by
  cases g with
  | input k j =>
    rcases k with _ | _ | k
    · simp [tr, Gate.weight]
    · simp only [tr]; split_ifs <;> simp [Gate.weight]
    · simp [tr, Gate.weight]
  | inputLen k j => rcases k with _ | _ | k <;> simp [tr, Gate.weight]
  | oracle q =>
    simp only [tr]; split_ifs <;> simp [Gate.weight]
  | _ => simp [tr, Gate.weight]

theorem getD_shift (P V : List Bool) (a : ℕ) :
    (P ++ V).getD (a + P.length) false = V.getD a false := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem tr_evalGates (m L : ℕ) (c c' : ℕ → Bool) (O B : Oracle) (crs x : List Bool)
    (hx : x.length = m) (P : List Bool)
    (hP : ∀ j < m, P.getD (7 + 6 * j) false = x.getD j false)
    (hlen : ∀ j < m, 7 + 6 * j < P.length)
    (hOB : ∀ q : List Bool, q.length < L → O q = B q) (hB : ∀ q : List Bool, L ≤ q.length → B q = true)
    (gs : List Gate) (V : List Bool) :
    evalGates O [crs] c' (gs.map (tr m L P.length c)) (P ++ V) =
      P ++ evalGates B [crs, x] c gs V := by
  induction gs generalizing V with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalGates]
    have : (tr m L P.length c g).eval O [crs] c' (P ++ V) = g.eval B [crs, x] c V := by
      cases g with
      | input k j =>
        rcases k with _ | _ | k
        · rfl
        · simp only [tr]
          by_cases hj : j < m
          · rw [if_pos hj]
            simp only [Gate.eval, List.getD_append _ _ _ _ (hlen j hj), hP j hj, Bool.and_self]
            rfl
          · rw [if_neg hj]
            have : x.getD j false = false := List.getD_eq_default _ _ (by omega)
            simpa [Gate.eval] using this.symm
        · simp [tr, Gate.eval]
      | const b => rfl
      | inputLen k j =>
        rcases k with _ | _ | k
        · rfl
        · simp [tr, Gate.eval, hx]
        · simp [tr, Gate.eval]
      | coin j => rfl
      | not a => simp only [tr, Gate.eval, getD_shift]
      | and a b => simp only [tr, Gate.eval, getD_shift]
      | or a b => simp only [tr, Gate.eval, getD_shift]
      | oracle q =>
        have hm : (q.map (· + P.length)).map (fun a => (P ++ V).getD a false) =
            q.map (fun a => V.getD a false) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro a _
          exact getD_shift P V a
        simp only [tr]
        split_ifs with h
        · simp only [Gate.eval, hm]
          exact hOB _ (by simpa using h)
        · simp only [Gate.eval]
          exact (hB _ (by simpa using Nat.le_of_not_lt h)).symm
    rw [this, List.append_assoc]
    exact ih _

def adv (m L : ℕ) (A : RCircuit) (r : Fin A.coins → Bool) : RCircuit where
  coins := 0
  gates := gatesOf m ++ A.gates.map (tr m L (2 + 6 * m) (coinOf A r))
  outputs := [(List.range m).map fun j => (0, 7 + 6 * j),
    (A.outputs.getD 0 []).map fun p => (p.1 + (2 + 6 * m), p.2 + (2 + 6 * m))]

theorem eval_getD0 (A : RCircuit) (O : Oracle) (inp : List (List Bool)) (r : Fin A.coins → Bool) :
    (A.eval O inp r).getD 0 [] = (A.outputs.getD 0 []).filterMap (fun p =>
      if (evalGates O inp (coinOf A r) A.gates []).getD p.1 false then
        some ((evalGates O inp (coinOf A r) A.gates []).getD p.2 false) else none) := by
  unfold RCircuit.eval coinOf
  simp only
  cases A.outputs with
  | nil => rfl
  | cons a l => rfl

theorem adv_eval (m L : ℕ) (A : RCircuit) (r : Fin A.coins → Bool) (O B : Oracle) (crs : List Bool)
    (hg : Good m crs)
    (hOB : ∀ q : List Bool, q.length < L → O q = B q) (hB : ∀ q : List Bool, L ≤ q.length → B q = true)
    (s : Fin (adv m L A r).coins → Bool) :
    (adv m L A r).eval O [crs] s =
      [xx m crs, (A.eval B [crs, xx m crs] r).getD 0 []] := by
  set c' : ℕ → Bool := fun j => if h : j < (adv m L A r).coins then s ⟨j, h⟩ else false with hc'
  set P := evalGates O [crs] c' (gatesOf m) [] with hPdef
  obtain ⟨hl, h0, hj⟩ := inv_eval O crs c' m
  rw [← hPdef] at hl h0 hj
  have hx := xx_length hg
  have hchoose : (List.range m).filterMap (fun j =>
      if P.getD 0 false = true then some (P.getD (7 + 6 * j) false) else none) = xx m crs := by
    have := chooser_xx m crs hg O (fun i => c' i.val)
    have h2 := eval_getD0 (chooser m) O [crs] (fun i => c' i.val)
    rw [this] at h2
    have e : coinOf (chooser m) (fun i => c' i.val) = c' := by
      funext j
      simp [coinOf, chooser, hc', adv]
    rw [e] at h2
    simp only [chooser, List.getD_cons_zero, List.filterMap_map] at h2
    exact h2.symm
  have hlen : ∀ j < m, 7 + 6 * j < P.length := fun j hj => by omega
  have hP : ∀ j < m, P.getD (7 + 6 * j) false = (xx m crs).getD j false := by
    intro j hjm
    rw [(hj j hjm).2]
    rcases hg with hg | ⟨_, rfl⟩
    · rw [xx_of_lt hg, xcrs_getD]
    · omega
  set V := evalGates B [crs, xx m crs] (coinOf A r) A.gates [] with hVdef
  have hall : evalGates O [crs] c' (adv m L A r).gates [] = P ++ V := by
    show evalGates O [crs] c' (gatesOf m ++ A.gates.map (tr m L (2 + 6 * m) (coinOf A r))) [] = _
    rw [evalGates_append, ← hPdef, ← hl]
    have := tr_evalGates m L (coinOf A r) c' O B crs (xx m crs) hx P hP hlen hOB hB A.gates []
    rwa [List.append_nil] at this
  unfold RCircuit.eval
  simp only [← hc', hall]
  show List.map _ [(List.range m).map (fun j => (0, 7 + 6 * j)),
    (A.outputs.getD 0 []).map fun p => (p.1 + (2 + 6 * m), p.2 + (2 + 6 * m))] = _
  simp only [List.map_cons, List.map_nil, List.filterMap_map]
  have e1 : (List.range m).filterMap ((fun p : ℕ × ℕ =>
        if (P ++ V).getD p.1 false = true then some ((P ++ V).getD p.2 false) else none) ∘
          fun j => (0, 7 + 6 * j)) = xx m crs := by
    rw [← hchoose]
    apply List.filterMap_congr
    intro j hjm
    rw [List.mem_range] at hjm
    simp only [Function.comp]
    rw [List.getD_append _ _ _ _ (by omega : 0 < P.length),
      List.getD_append _ _ _ _ (hlen j hjm)]
  have e2 : (A.outputs.getD 0 []).filterMap ((fun p : ℕ × ℕ =>
        if (P ++ V).getD p.1 false = true then some ((P ++ V).getD p.2 false) else none) ∘
          fun p => (p.1 + (2 + 6 * m), p.2 + (2 + 6 * m))) =
      (A.eval B [crs, xx m crs] r).getD 0 [] := by
    rw [eval_getD0, ← hVdef]
    apply List.filterMap_congr
    intro p _
    simp only [Function.comp, ← hl, getD_shift]
  rw [e1, e2]
  rfl

theorem adv_size (m L : ℕ) (A : RCircuit) (r : Fin A.coins → Bool) :
    (adv m L A r).size ≤ 2 + 7 * m + A.size := by
  have h1 : ((gatesOf m).map Gate.weight).sum = 2 + 6 * m := by
    have h := chooser_size m
    unfold RCircuit.size chooser at h
    simp at h
    omega
  have h2 : ((A.gates.map (tr m L (2 + 6 * m) (coinOf A r))).map Gate.weight).sum ≤
      (A.gates.map Gate.weight).sum := by
    rw [List.map_map]
    exact List.sum_le_sum (fun g _ => tr_weight _ _ _ _ g)
  have h3 : (A.outputs.getD 0 []).length ≤ (A.outputs.map List.length).sum := by
    cases A.outputs with
    | nil => simp
    | cons a l => simp
  unfold RCircuit.size adv
  simp only [List.map_append, List.sum_append, h1, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_map, List.length_range]
  omega

/-! ### The experiments -/

noncomputable def U (S : Scheme) (lam : ℕ) : PMF (Fin (S.prover lam).coins → Bool) :=
  PMF.uniformOfFintype _

/-- the verifier run with proof computed under oracle `B` -/
def vrun (S : Scheme) (n : ℕ → ℕ) (lam : ℕ) (B : Oracle) (crs : List Bool)
    (r : Fin (S.prover lam).coins → Bool) : QTree Bool :=
  S.verifier lam crs (xx (n lam) crs)
    (((S.prover lam).eval B [crs, xx (n lam) crs] r).getD 0 [])

theorem fail_apply (S : Scheme) (n N : ℕ → ℕ) (lam : ℕ) (B : Oracle)
    (hg : ∀ crs ∈ (S.gen lam).support, Good (n lam) crs)
    (hC : ∀ crs ∈ (S.gen lam).support, C B (N lam) (xx (n lam) crs) = true) :
    completenessFail n N S B (fun lam => chooser (n lam)) lam true =
      ∑' crs, (S.gen lam) crs * ∑' r, (U S lam) r *
        (if (vrun S n lam B crs r).eval B = false then 1 else 0) := by
  show (PMF.bind (S.gen lam) fun crs => PMF.bind ((chooser (n lam)).run B [crs]) fun xs =>
    PMF.bind ((S.prover lam).run B [crs, xs.getD 0 []]) fun ps =>
      PMF.pure (decide ((xs.getD 0 []).length = n lam ∧ C B (N lam) (xs.getD 0 []) = true ∧
        (S.verifier lam crs (xs.getD 0 []) (ps.getD 0 [])).eval B = false))) true = _
  rw [PMF.bind_apply]
  refine tsum_congr (fun crs => ?_)
  by_cases h0 : (S.gen lam) crs = 0
  · simp [h0]
  congr 1
  have hs := (PMF.mem_support_iff _ _).2 h0
  have hrun : (chooser (n lam)).run B [crs] = PMF.pure [xx (n lam) crs] := by
    unfold RCircuit.run
    simp only [chooser_xx _ _ (hg crs hs)]
    exact PMF.map_const _ _
  rw [hrun, PMF.pure_bind]
  unfold RCircuit.run
  rw [PMF.bind_map]
  simp only [Function.comp, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr (fun r => ?_)
  congr 1
  have h1 : ([xx (n lam) crs].getD 0 []).length = n lam := by
    simpa using xx_length (hg crs hs)
  have h2 : C B (N lam) ([xx (n lam) crs].getD 0 []) = true := by simpa using hC crs hs
  have e : (decide (([xx (n lam) crs].getD 0 []).length = n lam ∧
              C B (N lam) ([xx (n lam) crs].getD 0 []) = true ∧
                (S.verifier lam crs ([xx (n lam) crs].getD 0 [])
                        (((S.prover lam).eval B [crs, [xx (n lam) crs].getD 0 []] r).getD 0 [])).eval
                    B = false)) = decide ((vrun S n lam B crs r).eval B = false) := by
    simp only [h1, h2, true_and]
    rfl
  rw [e]
  by_cases hv : (vrun S n lam B crs r).eval B = false <;> simp [hv]

theorem break_apply (S : Scheme) (n N : ℕ → ℕ) (ε : ℝ) (lam L : ℕ) (B O : Oracle)
    (r : Fin (S.prover lam).coins → Bool) (Adv : ℕ → RCircuit)
    (hA : Adv lam = adv (n lam) L (S.prover lam) r)
    (hg : ∀ crs ∈ (S.gen lam).support, Good (n lam) crs)
    (hOB : ∀ q : List Bool, q.length < L → O q = B q)
    (hB : ∀ q : List Bool, L ≤ q.length → B q = true) :
    soundnessBreak n N ε S O Adv lam true =
      ∑' crs, (S.gen lam) crs * (if (C O (N lam) (xx (n lam) crs) = false ∧
        Robust ε O (N lam) (xx (n lam) crs) ∧ (vrun S n lam B crs r).eval O = true) then 1 else 0) := by
  show (PMF.bind (S.gen lam) fun crs => PMF.bind ((Adv lam).run O [crs]) fun out =>
    PMF.pure (decide ((out.getD 0 []).length = n lam ∧ C O (N lam) (out.getD 0 []) = false ∧
      Robust ε O (N lam) (out.getD 0 []) ∧
      (S.verifier lam crs (out.getD 0 []) (out.getD 1 [])).eval O = true))) true = _
  rw [PMF.bind_apply]
  refine tsum_congr (fun crs => ?_)
  by_cases h0 : (S.gen lam) crs = 0
  · simp [h0]
  congr 1
  have hs := (PMF.mem_support_iff _ _).2 h0
  have hrun : (Adv lam).run O [crs] = PMF.pure [xx (n lam) crs,
      ((S.prover lam).eval B [crs, xx (n lam) crs] r).getD 0 []] := by
    rw [hA]
    unfold RCircuit.run
    simp only [adv_eval _ _ _ r O B crs (hg crs hs) hOB hB]
    exact PMF.map_const _ _
  rw [hrun, PMF.pure_bind, PMF.pure_apply]
  have h1 := xx_length (hg crs hs)
  simp only [List.getD_cons_zero, List.getD_cons_succ, h1, true_and, vrun]
  simp only [eq_comm (a := true), decide_eq_true_eq]
  exact if_congr Iff.rfl rfl rfl

theorem toReal_expect {α : Type} (p : PMF α) (R : Finset α) (hR : ∀ a, p a ≠ 0 → a ∈ R)
    (f : α → ENNReal) (hf : ∀ a, f a ≤ 1) :
    (∑' a, p a * f a).toReal = ∑ a ∈ R, (p a).toReal * (f a).toReal := by
  rw [tsum_eq_sum (s := R)]
  · rw [ENNReal.toReal_sum]
    · simp
    · intro a _
      exact ENNReal.mul_ne_top (p.apply_ne_top a) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf a))
  · intro a ha
    have : p a = 0 := by
      by_contra h
      exact ha (hR a h)
    simp [this]

theorem sum_one {α : Type} (p : PMF α) (R : Finset α) (hR : ∀ a, p a ≠ 0 → a ∈ R) :
    ∑ a ∈ R, (p a).toReal = 1 := by
  have h := toReal_expect p R hR (fun _ => 1) (fun _ => le_rfl)
  simp only [mul_one, PMF.tsum_coe, ENNReal.toReal_one] at h
  exact h.symm

/-- completeness gives acceptance with probability at least 1/2 for large `λ` -/
theorem compl_half (S : Scheme) (n N : ℕ → ℕ) (hn : PolyBounded n)
    (hc : AdaptiveComplete n N S) (B : Oracle) :
    ∃ T : ℕ, ∀ lam ≥ T, ∀ R : Finset (List Bool), (∀ crs, crs ∈ R ↔ crs ∈ (S.gen lam).support) →
      (∀ crs ∈ R, Good (n lam) crs) → (∀ crs ∈ R, C B (N lam) (xx (n lam) crs) = true) →
      1 / 2 ≤ ∑ r, (U S lam r).toReal *
        ∑ crs ∈ R, (S.gen lam crs).toReal * (if (vrun S n lam B crs r).eval B = true then 1 else 0) := by
  have hA : IsPolySize (fun lam => chooser (n lam)) := by
    obtain ⟨p, hp⟩ := hn
    refine ⟨Polynomial.C 7 * p + Polynomial.C 2, fun lam => ?_⟩
    rw [chooser_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have := hp lam
    omega
  obtain ⟨ν, hν, hf⟩ := hc B _ hA
  obtain ⟨T, hT⟩ := hν (Polynomial.C 2) (fun _ => by simp)
  refine ⟨T, fun lam hlam R hR hg hC => ?_⟩
  have hR' : ∀ a, (S.gen lam) a ≠ 0 → a ∈ R := fun a ha => (hR a).2 ((PMF.mem_support_iff _ _).2 ha)
  have hF := fail_apply S n N lam B (fun c h => hg c ((hR c).2 h)) (fun c h => hC c ((hR c).2 h))
  have hν2 : ν lam ≤ 1 / 2 := by
    have := hT lam hlam
    simpa using this
  have hle := le_trans (hf lam) hν2
  have hind : ∀ (crs : List Bool), (∑' r, (U S lam) r *
      (if (vrun S n lam B crs r).eval B = false then (1 : ENNReal) else 0)) ≤ 1 := by
    intro crs
    calc _ ≤ ∑' r, (U S lam) r := ENNReal.tsum_le_tsum (fun r => by split_ifs <;> simp)
      _ = 1 := PMF.tsum_coe _
  rw [hF, toReal_expect (S.gen lam) R hR' _ hind] at hle
  have hin : ∀ crs : List Bool, (∑' r, (U S lam) r *
      (if (vrun S n lam B crs r).eval B = false then (1 : ENNReal) else 0)).toReal =
      ∑ r, (U S lam r).toReal * (if (vrun S n lam B crs r).eval B = false then (1:ℝ) else 0) := by
    intro crs
    rw [toReal_expect (U S lam) Finset.univ (fun _ _ => Finset.mem_univ _) _
      (fun r => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs <;> simp
  simp only [hin] at hle
  have hU : ∑ r, (U S lam r).toReal = 1 :=
    sum_one (U S lam) Finset.univ (fun _ _ => Finset.mem_univ _)
  have hG : ∑ crs ∈ R, (S.gen lam crs).toReal = 1 := sum_one _ R hR'
  have key : (∑ r, (U S lam r).toReal *
        ∑ crs ∈ R, (S.gen lam crs).toReal * (if (vrun S n lam B crs r).eval B = true then (1:ℝ) else 0)) +
      (∑ crs ∈ R, (S.gen lam crs).toReal *
        ∑ r, (U S lam r).toReal * (if (vrun S n lam B crs r).eval B = false then (1:ℝ) else 0)) = 1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := R), ← Finset.sum_add_distrib]
    have : ∀ r, (∑ crs ∈ R, (U S lam r).toReal * ((S.gen lam crs).toReal *
          (if (vrun S n lam B crs r).eval B = true then (1:ℝ) else 0))) +
        (∑ crs ∈ R, (S.gen lam crs).toReal * ((U S lam r).toReal *
          (if (vrun S n lam B crs r).eval B = false then (1:ℝ) else 0))) = (U S lam r).toReal := by
      intro r
      rw [← Finset.sum_add_distrib]
      have : ∀ crs ∈ R, (U S lam r).toReal * ((S.gen lam crs).toReal *
          (if (vrun S n lam B crs r).eval B = true then (1:ℝ) else 0)) +
          (S.gen lam crs).toReal * ((U S lam r).toReal *
          (if (vrun S n lam B crs r).eval B = false then (1:ℝ) else 0)) =
          (U S lam r).toReal * (S.gen lam crs).toReal := by
        intro crs _
        cases (vrun S n lam B crs r).eval B <;> simp
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hG, mul_one]
    simp only [this, hU]
  linarith

/-- robustness and rejection from few ones -/
theorem few_ones (ε : ℝ) (hε : ε ≤ 1 / 4) (O : Oracle) (M : ℕ) (x : List Bool) (hM : 0 < M)
    (h : 4 * ones (row O M x) ≤ M) : C O M x = false ∧ Robust ε O M x := by
  refine ⟨?_, Or.inr (fun a ha => ?_)⟩
  · unfold C maj
    rw [decide_eq_false_iff_not]
    omega
  · have hm : M < 2 * ones a := by simpa [maj] using ha
    have hsub : (Finset.univ.filter fun i => a i = true) ⊆
        (Finset.univ.filter fun i => a i ≠ row O M x i) ∪
        (Finset.univ.filter fun i => row O M x i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases hr : row O M x i = true
      · exact Or.inr hr
      · left; rw [hi]; exact fun e => hr e.symm
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h3 : ones a ≤ err O M x a + ones (row O M x) := hcard
    have h4 : M ≤ 4 * err O M x a := by omega
    have h5 : (M : ℝ) ≤ 4 * (err O M x a : ℝ) := by exact_mod_cast h4
    have h6 : ε * (M : ℝ) ≤ 1 / 4 * M := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
    linarith

theorem pairEnc_length (x : List Bool) (i : ℕ) : (pairEnc x i).length = i + 1 + x.length := by
  simp [pairEnc]; omega

/-- counting hash functions -/
theorem hash_count {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 0 < M) (c : ι)
    (Bc : Finset ι) (hc : c ∉ Bc) (hB : 2 * Bc.card ≤ M) :
    (M : ℝ) ^ Fintype.card ι ≤ 2 * M *
      ((Finset.univ.filter fun h : ι → Fin M => h c = ⟨0, hM⟩ ∧ ∀ d ∈ Bc, h d ≠ ⟨0, hM⟩).card : ℝ) := by
  set t : ι → Finset (Fin M) := fun d => if d = c then {⟨0, hM⟩} else
    if d ∈ Bc then Finset.univ.erase ⟨0, hM⟩ else Finset.univ with ht
  have hset : (Finset.univ.filter fun h : ι → Fin M => h c = ⟨0, hM⟩ ∧ ∀ d ∈ Bc, h d ≠ ⟨0, hM⟩) =
      Fintype.piFinset t := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, ht]
    constructor
    · rintro ⟨h1, h2⟩ d
      split_ifs with e e'
      · simp [e, h1]
      · simpa using h2 d e'
      · simp
    · intro h'
      refine ⟨by simpa using h' c, fun d hd => ?_⟩
      have := h' d
      rw [if_neg (fun e : d = c => hc (e ▸ hd)), if_pos hd] at this
      simpa using this
  rw [hset, Fintype.card_piFinset]
  have hcard : ∀ d ∈ Finset.univ.erase c, ((t d).card : ℝ) =
      (M : ℝ) * (if d ∈ Bc then 1 - 1 / (M : ℝ) else 1) := by
    intro d hd
    have hdc : d ≠ c := (Finset.mem_erase.1 hd).1
    have hMr : (M : ℝ) ≠ 0 := by positivity
    simp only [ht, if_neg hdc]
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hM]
      field_simp
      simp
    · simp
  have htc : (t c).card = 1 := by simp [ht]
  rw [← Finset.mul_prod_erase Finset.univ (fun d => (t d).card) (Finset.mem_univ c)]
  simp only [htc, one_mul, Nat.cast_prod]
  rw [Finset.prod_congr rfl hcard, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_ite_mem, Finset.prod_const]
  have hsub : (Finset.univ.erase c) ∩ Bc = Bc := by
    apply Finset.inter_eq_right.2
    intro d hd
    exact Finset.mem_erase.2 ⟨fun e => hc (e ▸ hd), Finset.mem_univ _⟩
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨c⟩
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hbern : (1:ℝ) / 2 ≤ (1 - 1 / (M : ℝ)) ^ Bc.card := by
    have h1 : (1:ℝ) / M ≤ 1 := by
      rw [div_le_one hMr]; exact_mod_cast hM
    have := one_add_mul_le_pow (a := -(1 / (M:ℝ))) (by linarith) Bc.card
    rw [← sub_eq_add_neg] at this
    refine le_trans ?_ this
    have h2 : (Bc.card : ℝ) * (1 / M) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hMr]
      have : (2:ℝ) * Bc.card ≤ M := by exact_mod_cast hB
      linarith
    linarith
  have e : (M:ℝ) ^ Fintype.card ι = M * M ^ (Fintype.card ι - 1) := by
    rw [← pow_succ']
    congr 1; omega
  rw [e]
  have h0 : (0:ℝ) ≤ M * M ^ (Fintype.card ι - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hbern h0]

theorem exists_hash {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] (M : ℕ)
    (hM : 0 < M) (u : κ → ℝ) (hu : ∀ r, 0 ≤ u r) (g : ι → ℝ) (hg : ∀ c, 0 ≤ g c)
    (acc : ι → κ → Prop) [∀ c r, Decidable (acc c r)] (Bc : ι → κ → Finset ι)
    (hc : ∀ c r, c ∉ Bc c r) (hB : ∀ c r, 2 * (Bc c r).card ≤ M)
    (hu1 : ∑ r, u r = 1)
    (hacc : 1 / 2 ≤ ∑ r, u r * ∑ c, g c * (if acc c r then 1 else 0)) :
    ∃ r : κ, ∃ h : ι → Fin M, 1 / (4 * (M:ℝ)) ≤
      ∑ c, g c * (if acc c r ∧ h c = ⟨0, hM⟩ ∧ ∀ d ∈ Bc c r, h d ≠ ⟨0, hM⟩ then 1 else 0) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set F : (ι → Fin M) → κ → ℝ := fun h r =>
    ∑ c, g c * (if acc c r ∧ h c = ⟨0, hM⟩ ∧ ∀ d ∈ Bc c r, h d ≠ ⟨0, hM⟩ then 1 else 0) with hF
  set H : ℝ := (M : ℝ) ^ Fintype.card ι with hH
  have hHpos : 0 < H := by positivity
  have hsumr : ∀ r, H / (2 * M) * ∑ c, g c * (if acc c r then 1 else 0) ≤ ∑ h, F h r := by
    intro r
    simp only [hF]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [← Finset.mul_sum]
    by_cases ha : acc c r
    · simp only [ha, if_true, true_and, mul_one, Finset.sum_boole]
      have := hash_count M hM c (Bc c r) (hc c r) (hB c r)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hg c)
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact this
    · simp [ha]
  have htot : H / (4 * M) ≤ ∑ r, u r * ∑ h, F h r := by
    have h1 : ∑ r, u r * (H / (2 * M) * ∑ c, g c * (if acc c r then 1 else 0)) ≤
        ∑ r, u r * ∑ h, F h r :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hsumr r) (hu r))
    refine le_trans ?_ h1
    have h2 : ∑ r, u r * (H / (2 * M) * ∑ c, g c * (if acc c r then 1 else 0)) =
        H / (2 * M) * ∑ r, u r * ∑ c, g c * (if acc c r then 1 else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => by ring)
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hacc (show 0 ≤ H / (2 * M) by positivity)
    refine le_trans (le_of_eq ?_) h3
    field_simp
    ring
  by_contra hcon
  push Not at hcon
  have hne : Nonempty (ι → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  have hlt : ∀ r, ∑ h, F h r < H / (4 * M) := by
    intro r
    have : ∑ h, F h r < ∑ _h : ι → Fin M, 1 / (4 * (M:ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hcon r h)
    refine lt_of_lt_of_le this (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← hH]
    ring
  have : ∑ r, u r * ∑ h, F h r < ∑ r, u r * (H / (4 * M)) := by
    refine Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (hlt r).le (hu r)) ?_
    have : ∃ r, 0 < u r := by
      by_contra h
      push Not at h
      have : ∑ r, u r ≤ 0 := Finset.sum_nonpos (fun r _ => h r)
      linarith
    obtain ⟨r, hr⟩ := this
    exact ⟨r, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt r) hr⟩
  rw [← Finset.sum_mul, hu1, one_mul] at this
  linarith

/-- the finite set of crs's -/
theorem support_finset (S : Scheme) (n : ℕ → ℕ) (lam : ℕ)
    (hg : ∀ crs ∈ (S.gen lam).support, Good (n lam) crs) :
    ∃ R : Finset (List Bool), ∀ crs, crs ∈ R ↔ crs ∈ (S.gen lam).support := by
  have : (S.gen lam).support.Finite := by
    refine (List.finite_length_le Bool (n lam)).subset (fun c hc => ?_)
    rcases hg c hc with h | ⟨h, _⟩
    · exact h.le
    · simp [h]
  exact ⟨this.toFinset, fun c => this.mem_toFinset⟩

/-- the stage lemma: one security parameter of the oracle construction -/
theorem stage (S : Scheme) (n N ℓ : ℕ → ℕ) (ε : ℝ) (hε : ε ≤ 1 / 4)
    (hV : ∀ lam crs x π, (S.verifier lam crs x π).depth ≤ ℓ lam)
    (B : Oracle) (L lam : ℕ) (hB : ∀ q : List Bool, L ≤ q.length → B q = true)
    (hg : ∀ crs ∈ (S.gen lam).support, Good (n lam) crs)
    (h1 : 0 < N lam) (h8L : 8 * L ≤ N lam) (h8ℓ : 8 * ℓ lam ≤ N lam)
    (hacc : ∀ R : Finset (List Bool), (∀ crs, crs ∈ R ↔ crs ∈ (S.gen lam).support) →
      (∀ crs ∈ R, Good (n lam) crs) → (∀ crs ∈ R, C B (N lam) (xx (n lam) crs) = true) →
      1 / 2 ≤ ∑ r, (U S lam r).toReal *
        ∑ crs ∈ R, (S.gen lam crs).toReal * (if (vrun S n lam B crs r).eval B = true then 1 else 0)) :
    ∃ (r : Fin (S.prover lam).coins → Bool) (O' : Oracle) (L' : ℕ), L < L' ∧
      (∀ q : List Bool, q.length < L → O' q = B q) ∧
      (∀ q : List Bool, L' ≤ q.length → O' q = true) ∧
      ∀ (O : Oracle) (Adv : ℕ → RCircuit), (∀ q : List Bool, q.length < L' → O q = O' q) →
        Adv lam = adv (n lam) L (S.prover lam) r →
        1 / (4 * (2 * (ℓ lam : ℝ) + 2)) ≤ (soundnessBreak n N ε S O Adv lam true).toReal := by
  obtain ⟨R, hR⟩ := support_finset S n lam hg
  have hgR : ∀ crs ∈ R, Good (n lam) crs := fun c hc => hg c ((hR c).1 hc)
  have hR' : ∀ a, (S.gen lam) a ≠ 0 → a ∈ R := fun a ha => (hR a).2 ((PMF.mem_support_iff _ _).2 ha)
  have hrowB : ∀ crs ∈ R, C B (N lam) (xx (n lam) crs) = true := by
    intro crs _
    have hz : (Finset.univ.filter fun i : Fin (N lam) =>
        ¬ row B (N lam) (xx (n lam) crs) i = true).card ≤ L := by
      have : (Finset.univ.filter fun i : Fin (N lam) =>
          ¬ row B (N lam) (xx (n lam) crs) i = true).card ≤ (Finset.range L).card := by
        apply Finset.card_le_card_of_injOn (fun i => i.val)
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra h
          apply hi
          exact hB _ (by rw [pairEnc_length]; omega)
        · intro i _ j _ h
          exact Fin.ext h
      simpa using this
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (N lam))))
      (fun i => row B (N lam) (xx (n lam) crs) i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    unfold C maj ones
    rw [decide_eq_true_eq]
    omega
  have h12 := hacc R hR hgR hrowB
  set M := 2 * ℓ lam + 2 with hMdef
  have hM : 0 < M := by omega
  set Q : R → (Fin (S.prover lam).coins → Bool) → List (List Bool) :=
    fun c r => (vrun S n lam B c.1 r).queries B with hQ
  have hQlen : ∀ c r, (Q c r).length ≤ ℓ lam := fun c r =>
    le_trans (queries_length_le _ _) (hV _ _ _ _)
  set Bc : R → (Fin (S.prover lam).coins → Bool) → Finset R :=
    fun c r => Finset.univ.filter fun d => d ≠ c ∧
      ∃ i, i < N lam ∧ pairEnc (xx (n lam) d.1) i ∈ Q c r with hBc
  have hBcard : ∀ c r, (Bc c r).card ≤ ℓ lam := by
    intro c r
    let f : R → List Bool := fun d =>
      if h : ∃ i, i < N lam ∧ pairEnc (xx (n lam) d.1) i ∈ Q c r then
        pairEnc (xx (n lam) d.1) h.choose else []
    have : (Bc c r).card ≤ (Q c r).toFinset.card := by
      apply Finset.card_le_card_of_injOn f
      · intro d hd
        simp only [hBc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd
        simp only [f, dif_pos hd.2, List.coe_toFinset, Set.mem_setOf_eq]
        exact hd.2.choose_spec.2
      · intro d hd e he hde
        simp only [hBc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd he
        simp only [f, dif_pos hd.2, dif_pos he.2] at hde
        exact Subtype.ext (xx_inj (hgR _ d.2) (hgR _ e.2) (pairEnc_inj hde).1)
    exact le_trans this (le_trans (List.toFinset_card_le _) (hQlen c r))
  have hu1 : ∑ r, (U S lam r).toReal = 1 :=
    sum_one (U S lam) Finset.univ (fun _ _ => Finset.mem_univ _)
  have hsub : ∀ f : List Bool → ℝ, ∑ c : R, f c.1 = ∑ c ∈ R, f c :=
    fun f => Finset.sum_coe_sort R f
  obtain ⟨r, h, hh⟩ := exists_hash (ι := R) M hM (fun r => (U S lam r).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun c => (S.gen lam c.1).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun c r => (vrun S n lam B c.1 r).eval B = true) Bc
    (fun c r => by simp [hBc]) (fun c r => by have := hBcard c r; omega) hu1 (by
      refine le_trans h12 (le_of_eq (Finset.sum_congr rfl (fun r _ => ?_)))
      congr 1
      exact (hsub (fun c => (S.gen lam c).toReal *
        (if (vrun S n lam B c r).eval B = true then 1 else 0))).symm)
  set Z : List Bool → Prop := fun q => ∃ c : R, ∃ i, i < N lam ∧ q = pairEnc (xx (n lam) c.1) i ∧
    L ≤ q.length ∧ h c = ⟨0, hM⟩ ∧ q ∉ Q c r with hZ
  set O' : Oracle := fun q => if Z q then false else B q with hO'
  set Qlens : ℕ := Finset.univ.sup (fun c : R => ((Q c r).map List.length).sum) with hQl
  set L' := L + N lam + n lam + 2 + Qlens with hL'
  have hZlen : ∀ q, Z q → q.length < L' := by
    rintro q ⟨c, i, hi, rfl, _⟩
    rw [pairEnc_length, xx_length (hgR _ c.2)]
    omega
  refine ⟨r, O', L', by omega, ?_, ?_, ?_⟩
  · intro q hq
    simp only [hO']
    rw [if_neg]
    rintro ⟨c, i, _, _, hl, _⟩
    omega
  · intro q hq
    simp only [hO']
    rw [if_neg (fun hz => by have := hZlen q hz; omega)]
    exact hB q (by omega)
  · intro O Adv hO hA
    have hOB : ∀ q : List Bool, q.length < L → O q = B q := by
      intro q hq
      rw [hO q (by omega)]
      simp only [hO']
      rw [if_neg]
      rintro ⟨c, i, _, _, hl, _⟩
      omega
    rw [break_apply S n N ε lam L B O r Adv hA hg hOB hB,
      toReal_expect (S.gen lam) R hR' _ (fun _ => by split_ifs <;> simp)]
    have e : 4 * (2 * (ℓ lam : ℝ) + 2) = 4 * (M:ℝ) := by
      rw [hMdef]; push_cast; ring
    rw [e]
    refine le_trans hh ?_
    rw [← hsub (fun c => (S.gen lam c).toReal * (if (C O (N lam) (xx (n lam) c) = false ∧
        Robust ε O (N lam) (xx (n lam) c) ∧ (vrun S n lam B c r).eval O = true) then (1:ENNReal) else 0).toReal)]
    refine Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    by_cases hev : (vrun S n lam B c.1 r).eval B = true ∧ h c = ⟨0, hM⟩ ∧ ∀ d ∈ Bc c r, h d ≠ ⟨0, hM⟩
    swap
    · rw [if_neg hev]; exact ENNReal.toReal_nonneg
    rw [if_pos hev]
    obtain ⟨hv, h0, hne⟩ := hev
    have hxl : (xx (n lam) c.1).length = n lam := xx_length (hgR _ c.2)
    have hrowO : ∀ i : Fin (N lam), O (pairEnc (xx (n lam) c.1) i.val) =
        O' (pairEnc (xx (n lam) c.1) i.val) := by
      intro i
      apply hO
      rw [pairEnc_length, hxl]
      have := i.isLt
      omega
    have hones : 4 * ones (row O (N lam) (xx (n lam) c.1)) ≤ N lam := by
      have hsubs : (Finset.univ.filter fun i : Fin (N lam) =>
            row O (N lam) (xx (n lam) c.1) i = true).image (fun i => i.val) ⊆
          Finset.range L ∪ ((Finset.range (N lam)).filter fun i =>
            pairEnc (xx (n lam) c.1) i ∈ Q c r) := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
        by_cases hq : pairEnc (xx (n lam) c.1) i.val ∈ Q c r
        · exact Or.inr ⟨i.isLt, hq⟩
        left
        by_contra hlt
        have hz : Z (pairEnc (xx (n lam) c.1) i.val) :=
          ⟨c, i.val, i.isLt, rfl, by rw [pairEnc_length]; omega, h0, hq⟩
        unfold row at hi
        rw [hrowO] at hi
        simp only [hO', if_pos hz] at hi
        exact Bool.false_ne_true hi
      have hq : ((Finset.range (N lam)).filter fun i =>
          pairEnc (xx (n lam) c.1) i ∈ Q c r).card ≤ ℓ lam := by
        have : ((Finset.range (N lam)).filter fun i =>
            pairEnc (xx (n lam) c.1) i ∈ Q c r).card ≤ (Q c r).toFinset.card := by
          apply Finset.card_le_card_of_injOn (fun i => pairEnc (xx (n lam) c.1) i)
          · intro i hi
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi
            simpa using hi.2
          · intro i _ j _ hij
            exact (pairEnc_inj hij).2
        exact le_trans this (le_trans (List.toFinset_card_le _) (hQlen c r))
      have := le_trans (Finset.card_le_card hsubs) (Finset.card_union_le _ _)
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
      unfold ones
      omega
    have hfew := few_ones ε hε O (N lam) (xx (n lam) c.1) h1 hones
    have hvO : (vrun S n lam B c.1 r).eval O = true := by
      rw [← hv]
      apply eval_congr
      intro q hq
      have hqQ : q ∈ Q c r := hq
      have hqlen : q.length < L' := by
        have h2 : q.length ≤ ((Q c r).map List.length).sum :=
          List.le_sum_of_mem (List.mem_map.2 ⟨q, hqQ, rfl⟩)
        have h3 : ((Q c r).map List.length).sum ≤ Qlens :=
          Finset.le_sup (f := fun c : R => ((Q c r).map List.length).sum) (Finset.mem_univ c)
        omega
      rw [hO q hqlen]
      simp only [hO']
      rw [if_neg]
      rintro ⟨d, i, hi, hqe, _, hd0, hdq⟩
      by_cases hdc : d = c
      · subst hdc; exact hdq hqQ
      · refine hne d ?_ hd0
        simp only [hBc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hdc, i, hi, hqe ▸ hqQ⟩
    rw [if_pos ⟨hfew.1, hfew.2, hvO⟩]
    simp

end OracleSNARG.Dev.T22

namespace OracleSNARG.PublicLB
open OracleSNARG.PublicLB OracleSNARG.Dev.Core OracleSNARG.Dev.Circ OracleSNARG.Dev.T22

theorem chk_theorem_22 (n N : ℕ → ℕ) (hn : PolyBounded n) (hN : PolyBounded N)
    (hodd : ∀ lam, Odd (N lam)) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    ¬ ∃ (S : Scheme) (ℓ : ℕ → ℕ),
      (∀ lam crs x π, (S.verifier lam crs x π).depth ≤ ℓ lam) ∧
      LittleO ℓ N ∧
      CrsLittleO n S ∧
      IsPolySize S.prover ∧
      AdaptiveComplete n N S ∧
      AdaptiveSound n N ε S := by
  classical
  rintro ⟨S, ℓ, hV, hℓ, hcrs, hP, hcompl, hsound⟩
  have hgood : ∀ᶠ lam in Filter.atTop, ∀ crs ∈ (S.gen lam).support, Good (n lam) crs := by
    filter_upwards [hcrs (1/2) (by norm_num)] with lam h crs hc
    have h1 := h crs hc
    have h2 : 2 * crs.length ≤ n lam := by
      have : (2:ℝ) * crs.length ≤ n lam := by linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos (n lam) with h0 | h0
    · exact Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), h0⟩
    · exact Or.inl (by omega)
  have hbig : ∀ K : ℕ, ∀ᶠ lam in Filter.atTop, K * ℓ lam ≤ N lam := by
    intro K
    filter_upwards [hℓ (1 / (K + 1)) (by positivity)] with lam h
    have h1 : ((K:ℝ) + 1) * ℓ lam ≤ N lam := by
      have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ K + 1 by positivity)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      exact this
    have h2 : (K + 1) * ℓ lam ≤ N lam := by exact_mod_cast h1
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ K)) h2
  have hsize : ∀ Adv : ℕ → RCircuit,
      (∀ lam, Adv lam = ⟨0, [], []⟩ ∨ ∃ L r, Adv lam = adv (n lam) L (S.prover lam) r) →
      IsPolySize Adv := by
    intro Adv h
    obtain ⟨p, hp⟩ := hn
    obtain ⟨q, hq⟩ := hP
    refine ⟨Polynomial.C 7 * p + Polynomial.C 2 + q, fun lam => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rcases h lam with h | ⟨L, r, h⟩
    · rw [h]; simp [RCircuit.size]
    · rw [h]
      have := adv_size (n lam) L (S.prover lam) r
      have := hp lam
      have := hq lam
      omega
  by_cases hzero : ∀ᶠ lam in Filter.atTop, ℓ lam = 0
  · set O : Oracle := fun _ => false with hO
    obtain ⟨T, hT⟩ := compl_half S n N hn hcompl O1
    have hex : ∀ᶠ lam in Filter.atTop, ∃ r : Fin (S.prover lam).coins → Bool,
        ∀ Adv : ℕ → RCircuit, Adv lam = adv (n lam) 0 (S.prover lam) r →
          1 / 2 ≤ (soundnessBreak n N ε S O Adv lam true).toReal := by
      filter_upwards [hzero, hgood, Filter.eventually_ge_atTop T] with lam h0 hg hlam
      obtain ⟨R, hR⟩ := support_finset S n lam hg
      have hgR : ∀ crs ∈ R, Good (n lam) crs := fun c hc => hg c ((hR c).1 hc)
      have hR' : ∀ a, (S.gen lam) a ≠ 0 → a ∈ R :=
        fun a ha => (hR a).2 ((PMF.mem_support_iff _ _).2 ha)
      have hpos : 0 < N lam := (hodd lam).pos
      have h12 := hT lam hlam R hR hgR (fun c _ => by
        unfold C maj ones row O1
        simp [Finset.filter_true_of_mem]
        omega)
      have hu1 : ∑ r, (U S lam r).toReal = 1 :=
        sum_one (U S lam) Finset.univ (fun _ _ => Finset.mem_univ _)
      have : ∃ r, 1 / 2 ≤ ∑ crs ∈ R, (S.gen lam crs).toReal *
          (if (vrun S n lam O1 crs r).eval O1 = true then (1:ℝ) else 0) := by
        by_contra hcon
        push Not at hcon
        have : ∑ r, (U S lam r).toReal * ∑ crs ∈ R, (S.gen lam crs).toReal *
            (if (vrun S n lam O1 crs r).eval O1 = true then (1:ℝ) else 0) <
            ∑ r, (U S lam r).toReal * (1/2) := by
          refine Finset.sum_lt_sum
            (fun r _ => mul_le_mul_of_nonneg_left (hcon r).le ENNReal.toReal_nonneg) ?_
          have : ∃ r, 0 < (U S lam r).toReal := by
            by_contra h
            push Not at h
            have : ∑ r, (U S lam r).toReal ≤ 0 := Finset.sum_nonpos (fun r _ => h r)
            linarith
          obtain ⟨r, hr⟩ := this
          exact ⟨r, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon r) hr⟩
        rw [← Finset.sum_mul, hu1, one_mul] at this
        linarith
      obtain ⟨r, hr⟩ := this
      refine ⟨r, fun Adv hA => ?_⟩
      rw [break_apply S n N ε lam 0 O1 O r Adv hA hg (fun q h => absurd h (Nat.not_lt_zero _))
          (fun _ _ => rfl),
        toReal_expect (S.gen lam) R hR' _ (fun _ => by split_ifs <;> simp)]
      refine le_trans hr (Finset.sum_le_sum (fun c _ =>
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))
      by_cases hv : (vrun S n lam O1 c r).eval O1 = true
      swap
      · rw [if_neg hv]; exact ENNReal.toReal_nonneg
      rw [if_pos hv]
      have hfew := few_ones ε hε O (N lam) (xx (n lam) c) hpos (by
        unfold ones row
        simp [hO])
      have hvO : (vrun S n lam O1 c r).eval O = true := by
        have hd : (vrun S n lam O1 c r).depth ≤ 0 := h0 ▸ hV _ _ _ _
        have : ∀ t : QTree Bool, t.depth ≤ 0 → t.eval O = t.eval O1 := by
          intro t ht
          cases t with
          | leaf a => rfl
          | query u k => simp [QTree.depth] at ht
        rw [this _ hd]; exact hv
      rw [if_pos ⟨hfew.1, hfew.2, hvO⟩]
      simp
    obtain ⟨T', hT'⟩ := Filter.eventually_atTop.1 hex
    set Adv : ℕ → RCircuit := fun lam =>
      if h : ∃ r : Fin (S.prover lam).coins → Bool,
        ∀ Adv : ℕ → RCircuit, Adv lam = adv (n lam) 0 (S.prover lam) r →
          1 / 2 ≤ (soundnessBreak n N ε S O Adv lam true).toReal
      then adv (n lam) 0 (S.prover lam) h.choose else ⟨0, [], []⟩ with hAdv
    have hAsize : IsPolySize Adv := by
      refine hsize Adv (fun lam => ?_)
      simp only [hAdv]
      split_ifs with h
      · exact Or.inr ⟨_, _, rfl⟩
      · exact Or.inl rfl
    obtain ⟨μ, hμ, hb⟩ := hsound O Adv hAsize
    obtain ⟨n0, hn0⟩ := hμ (Polynomial.C 3) (fun _ => by simp)
    set lam := max n0 T' with hlam
    have hex' := hT' lam (le_max_right _ _)
    have h1 := hex'.choose_spec Adv (by simp only [hAdv]; rw [dif_pos hex'])
    have h2 := hn0 lam (le_max_left _ _)
    have h3 := hb lam
    simp only [Polynomial.eval_C, Nat.cast_ofNat] at h2
    linarith
  · have hfreq : ∃ᶠ lam in Filter.atTop, ℓ lam ≠ 0 := Filter.not_eventually.1 hzero
    -- the stage construction
    let St := {p : Oracle × ℕ // ∀ q : List Bool, p.2 ≤ q.length → p.1 q = true}
    have step : ∀ (s : St) (T : ℕ), ∃ (s' : St) (lam : ℕ)
        (r : Fin (S.prover lam).coins → Bool), T < lam ∧ s.1.2 < s'.1.2 ∧
        (∀ q : List Bool, q.length < s.1.2 → s'.1.1 q = s.1.1 q) ∧
        ∀ (O : Oracle) (Adv : ℕ → RCircuit), (∀ q : List Bool, q.length < s'.1.2 → O q = s'.1.1 q) →
          Adv lam = adv (n lam) s.1.2 (S.prover lam) r →
          1 / (4 * (2 * (ℓ lam : ℝ) + 2)) ≤ (soundnessBreak n N ε S O Adv lam true).toReal := by
      rintro ⟨⟨B, L⟩, hB⟩ T
      obtain ⟨T0, hT0⟩ := compl_half S n N hn hcompl B
      have hev : ∀ᶠ lam in Filter.atTop, (∀ crs ∈ (S.gen lam).support, Good (n lam) crs) ∧
          8 * ℓ lam ≤ N lam ∧ (8 * L) * ℓ lam ≤ N lam ∧ T0 ≤ lam ∧ T < lam := by
        filter_upwards [hgood, hbig 8, hbig (8 * L), Filter.eventually_ge_atTop T0,
          Filter.eventually_gt_atTop T] with lam a b c d e
        exact ⟨a, b, c, d, e⟩
      obtain ⟨lam, hl0, hg, h8ℓ, h8L, hT0', hT⟩ := (hfreq.and_eventually hev).exists
      have h8L' : 8 * L ≤ N lam :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hl0)) h8L
      obtain ⟨r, O', L', hLL, hag, htr, hbr⟩ := stage S n N ℓ ε hε hV B L lam hB hg
        (hodd lam).pos h8L' h8ℓ (fun R a b c => hT0 lam hT0' R a b c)
      exact ⟨⟨(O', L'), htr⟩, lam, r, hT, hLL, hag, hbr⟩
    choose nxt lamf rf hlt hLlt hagree hbreak using step
    let seq : ℕ → St × ℕ := fun j => Nat.rec
      (motive := fun _ => St × ℕ) (⟨(O1, 0), fun _ _ => rfl⟩, 0)
      (fun _ p => (nxt p.1 p.2, lamf p.1 p.2)) j
    let st : ℕ → St := fun j => (seq j).1
    let T : ℕ → ℕ := fun j => (seq j).2
    let lm : ℕ → ℕ := fun j => lamf (st j) (T j)
    have hst : ∀ j, st (j+1) = nxt (st j) (T j) := fun _ => rfl
    have hTs : ∀ j, T (j+1) = lm j := fun _ => rfl
    have hlm : StrictMono lm := by
      apply strictMono_nat_of_lt_succ
      intro j
      have := hlt (st (j+1)) (T (j+1))
      rw [hTs] at this
      exact this
    have hLm : StrictMono (fun j => (st j).1.2) := by
      apply strictMono_nat_of_lt_succ
      intro j
      exact hLlt (st j) (T j)
    have hmono : ∀ j j', j ≤ j' → ∀ q : List Bool, q.length < (st j).1.2 →
        (st j').1.1 q = (st j).1.1 q := by
      intro j j' h q hq
      induction j', h using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [← ih, hst]
        exact hagree _ _ q (lt_of_lt_of_le hq (hLm.monotone hk))
    set O : Oracle := fun q => (st (q.length + 1)).1.1 q with hOdef
    have hO : ∀ j, ∀ q : List Bool, q.length < (st j).1.2 → O q = (st j).1.1 q := by
      intro j q hq
      simp only [hOdef]
      rcases le_total j (q.length + 1) with h | h
      · exact hmono _ _ h q hq
      · have hl : q.length + 1 ≤ (st (q.length+1)).1.2 := hLm.id_le (q.length+1)
        exact (hmono _ _ h q (by omega)).symm
    set Adv : ℕ → RCircuit := Function.extend lm
      (fun j => adv (n (lm j)) (st j).1.2 (S.prover (lm j)) (rf (st j) (T j)))
      (fun _ => ⟨0, [], []⟩) with hAdv
    have hAj : ∀ j, Adv (lm j) = adv (n (lm j)) (st j).1.2 (S.prover (lm j)) (rf (st j) (T j)) := by
      intro j
      rw [hAdv]
      exact hlm.injective.extend_apply _ _ j
    have hAsize : IsPolySize Adv := by
      refine hsize Adv (fun lam => ?_)
      by_cases h : ∃ j, lm j = lam
      · obtain ⟨j, rfl⟩ := h
        exact Or.inr ⟨_, _, hAj j⟩
      · exact Or.inl (by rw [hAdv]; exact Function.extend_apply' _ _ _ h)
    obtain ⟨μ, hμ, hb⟩ := hsound O Adv hAsize
    obtain ⟨pN, hpN⟩ := hN
    set p : Polynomial ℕ := Polynomial.C 4 * (Polynomial.C 2 * pN + Polynomial.C 2) + Polynomial.C 1
      with hp
    have hpe : ∀ m, p.eval m = 4 * (2 * pN.eval m + 2) + 1 := fun m => by
      simp [hp]
    obtain ⟨n0, hn0⟩ := hμ p (fun m => by rw [hpe]; omega)
    obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1 (hbig 1)
    set j := max n0 T1 with hj
    have hjl : j ≤ lm j := hlm.id_le j
    have h1 := hbreak (st j) (T j) O Adv (fun q hq => hO (j+1) q hq) (hAj j)
    have h1' : 1 / (4 * (2 * (ℓ (lm j) : ℝ) + 2)) ≤ (soundnessBreak n N ε S O Adv (lm j) true).toReal := h1
    have h2 := hn0 (lm j) (le_trans (le_max_left _ _) hjl)
    have h3 := hb (lm j)
    have h4 : ℓ (lm j) ≤ pN.eval (lm j) := by
      have := hT1 (lm j) (le_trans (le_max_right _ _) hjl)
      have := hpN (lm j)
      omega
    have h5 : (1:ℝ) / (p.eval (lm j) : ℕ) < 1 / (4 * (2 * (ℓ (lm j) : ℝ) + 2)) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      rw [hpe]
      have : (ℓ (lm j) : ℝ) ≤ ((pN.eval (lm j) : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast
      linarith
    linarith

end OracleSNARG.PublicLB
end

theorem solution : type_of% @OracleSNARG.PublicLB.chk_theorem_22 := @OracleSNARG.PublicLB.chk_theorem_22
