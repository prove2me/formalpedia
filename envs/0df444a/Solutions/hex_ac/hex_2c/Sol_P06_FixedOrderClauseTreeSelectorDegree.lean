-- Prove2me | solution 1 for P06_FixedOrderClauseTreeSelectorDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:17:31.693583+00:00
-- url     : https://prove2.me/submissions/2602ee1f-c234-4ecd-aeb2-c072f36496ca

import Definitions.hex_d3.hex_9a.Def_P06_ClauseTreeSelector

namespace P06ClauseTreeDP

def plusOne : Score → Score
  | none => none
  | some n => some (n + 1)

/-- One child merge, maximizing between keep and delete for each pair of states. -/
def edgeMerge (headIsParent : Bool) (p c : State) (parentScore childScore : Score) : Score × Option State :=
  match parentScore, childScore with
  | some a, some b =>
      let kept := keepState p c
      let deleted := deleteState headIsParent p c
      match kept, deleted with
      | some ks, some ds => (some (max (a + b + 1) (a + b)), if a + b + 1 ≥ a + b then some ks else some ds)
      | some ks, none => (some (a + b + 1), some ks)
      | none, some ds => (some (a + b), some ds)
      | none, none => (none, none)
  | _, _ => (none, none)

def scoreLe : Score → Score → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

theorem scoreLe_trans {a b c : Score} (hab : scoreLe a b) (hbc : scoreLe b c) :
    scoreLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [scoreLe] <;> omega

theorem scoreLe_left (a b : Score) : scoreLe a (maxScore a b) := by
  cases a <;> cases b <;> simp [scoreLe, maxScore] <;> omega

theorem scoreLe_right (a b : Score) : scoreLe b (maxScore a b) := by
  cases a <;> cases b <;> simp [scoreLe, maxScore] <;> omega

theorem scoreMaxList_mem_le (xs : List Score) (x : Score) (hx : x ∈ xs) :
    scoreLe x (scoreMaxList xs) := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
      simp only [scoreMaxList]
      simp only [List.mem_cons] at hx
      cases hx with
      | inl hEq =>
          subst x
          exact scoreLe_left a (scoreMaxList xs)
      | inr hTail =>
          exact scoreLe_trans (ih hTail) (scoreLe_right a (scoreMaxList xs))
theorem maxScore_nonempty {a b : Score} (h : maxScore a b ≠ none) :
    a ≠ none ∨ b ≠ none := by
  cases a <;> cases b <;> simp_all [maxScore]

theorem scoreMaxList_nonempty_exists (xs : List Score)
    (h : scoreMaxList xs ≠ none) : ∃ x, x ∈ xs ∧ x ≠ none := by
  induction xs with
  | nil => simp [scoreMaxList] at h
  | cons x xs ih =>
      change maxScore x (scoreMaxList xs) ≠ none at h
      rcases maxScore_nonempty h with hx | hxs
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨y, hy, hyne⟩ := ih hxs
        exact ⟨y, by simp [hy], hyne⟩
theorem maxScore_some_witness {a b : Score} {n : ℕ}
    (h : maxScore a b = some n) : a = some n ∨ b = some n := by
  cases a with
  | none =>
      cases b with
      | none => simp [maxScore] at h
      | some b => exact Or.inr h
  | some a =>
      cases b with
      | none => exact Or.inl h
      | some b =>
          change some (max a b) = some n at h
          have hn : max a b = n := Option.some.inj h
          by_cases hab : a ≤ b
          · right
            simpa [max_eq_right hab] using hn
          · left
            have hba : b ≤ a := by omega
            simpa [max_eq_left hba] using hn

theorem scoreMaxList_attained (xs : List Score) {n : ℕ}
    (h : scoreMaxList xs = some n) : ∃ x ∈ xs, x = some n := by
  induction xs with
  | nil => simp [scoreMaxList] at h
  | cons x xs ih =>
      have hx : maxScore x (scoreMaxList xs) = some n := by
        change maxScore x (scoreMaxList xs) = some n
        exact h
      rcases maxScore_some_witness hx with hleft | hright
      · exact ⟨x, by simp, hleft⟩
      · obtain ⟨y, hy, hyval⟩ := ih hright
        exact ⟨y, by simp [hy], hyval⟩
theorem edgeOutcomes_mem (h : Bool) (p c target : State) (n : ℕ)
    (ps cs : Score) (hm : (target, n) ∈ edgeOutcomes h p c ps cs) :
    ∃ a b, ps = some a ∧ cs = some b ∧
      ((keepState p c = some target ∧ n = a + b + 1) ∨
       (deleteState h p c = some target ∧ n = a + b)) := by
  cases ps with
  | none => simp [edgeOutcomes] at hm
  | some a =>
      cases cs with
      | none => simp [edgeOutcomes] at hm
      | some b =>
          cases hk : keepState p c with
          | none =>
              cases hd : deleteState h p c with
              | none => simp [edgeOutcomes, hk, hd] at hm
              | some d =>
                  simp [edgeOutcomes, hk, hd] at hm
                  rcases hm with ⟨heq, hnum⟩
                  subst target
                  exact ⟨a, b, rfl, rfl, Or.inr (by constructor <;> simp [hd, hnum])⟩
          | some k =>
              cases hd : deleteState h p c with
              | none =>
                  simp [edgeOutcomes, hk, hd] at hm
                  rcases hm with ⟨heq, hnum⟩
                  subst target
                  exact ⟨a, b, rfl, rfl, Or.inl (by constructor <;> simp [hk, hnum])⟩
              | some d =>
                  simp [edgeOutcomes, hk, hd] at hm
                  rcases hm with hm | hm
                  · rcases hm with ⟨heq, hnum⟩
                    subst target
                    exact ⟨a, b, rfl, rfl, Or.inl (by constructor <;> simp [hk, hnum])⟩
                  · rcases hm with ⟨heq, hnum⟩
                    subst target
                    exact ⟨a, b, rfl, rfl, Or.inr (by constructor <;> simp [hd, hnum])⟩

theorem mergeEntry_witness_exact (h : Bool) (parent child : State → Score)
    (target : State) (result : ℕ)
    (hval : mergeEntry h parent child target = some result) :
    ∃ p c a b keep, parent p = some a ∧ child c = some b ∧
      edgeApply h keep p c = some target ∧
      result = a + b + edgeBonus keep := by
  obtain ⟨candidate, hmem, hcandidate⟩ :=
    scoreMaxList_attained _ hval
  cases candidate with
  | none => simp at hcandidate
  | some value =>
      have hchosen : value = result := by simpa using hcandidate
      simp only [mergeEntry, List.mem_flatMap] at hmem
      rcases hmem with ⟨p, hp, c, hc, hfiltered⟩
      simp only [List.mem_filterMap] at hfiltered
      rcases hfiltered with ⟨out, hout, hfilter⟩
      by_cases heq : out.1 = target
      · obtain ⟨a, b, hps, hcs, htrans⟩ :=
          edgeOutcomes_mem h p c out.1 out.2 (parent p) (child c) hout
        have hresult : out.2 = result := by
          simpa [heq, hchosen] using hfilter
        rcases htrans with hkeep | hdelete
        · refine ⟨p, c, a, b, true, hps, hcs, ?_, ?_⟩
          · simpa [edgeApply, heq] using hkeep.1
          · rw [← hresult]
            exact hkeep.2
        · refine ⟨p, c, a, b, false, hps, hcs, ?_, ?_⟩
          · simpa [edgeApply, heq] using hdelete.1
          · rw [← hresult]
            exact hdelete.2
      · simp [heq] at hfilter

theorem mergeEntry_witness (h : Bool) (parent child : State → Score)
    (target : State) (hval : mergeEntry h parent child target ≠ none) :
    ∃ p c a b keep, parent p = some a ∧ child c = some b ∧
      edgeApply h keep p c = some target := by
  cases hresult : mergeEntry h parent child target with
  | none => exact (hval hresult).elim
  | some result =>
      obtain ⟨p, c, a, b, keep, hp, hc, hout, hscore⟩ :=
        mergeEntry_witness_exact h parent child target result hresult
      exact ⟨p, c, a, b, keep, hp, hc, hout⟩

/-- Ordered rooted binary tree carrying intrinsic pins and each edge's head orientation. -/
inductive ClauseTree where
  | leaf (pin : Option Bool)
  | join (pin : Option Bool) (leftHead : Bool) (left : ClauseTree)
      (rightHead : Bool) (right : ClauseTree)
  deriving Repr

/-- Bottom-up four-state evaluator for the explicit finite tree representation. -/
def treeDP : ClauseTree → State → Score
  | .leaf pin => initializeRoot pin
  | .join pin leftHead left rightHead right =>
      mergeTable rightHead
        (mergeTable leftHead (initializeRoot pin) (treeDP left))
        (treeDP right)

theorem treeDP_leaf (pin : Option Bool) :
    treeDP (.leaf pin) = initializeRoot pin := rfl

theorem treeDP_join (pin : Option Bool) (leftHead : Bool) (left : ClauseTree)
    (rightHead : Bool) (right : ClauseTree) :
    treeDP (.join pin leftHead left rightHead right) =
      mergeTable rightHead
        (mergeTable leftHead (initializeRoot pin) (treeDP left))
        (treeDP right) := rfl
def rootAllowed (pin : Option Bool) (bit : Bool) : Prop :=
  match pin with
  | none => True
  | some required => bit = required

def rootState (pin : Option Bool) (bit : Bool) : State :=
  (bit, pin.isSome)

/-- Semantics of a complete edge configuration. A retained edge joins open
components; a deleted edge closes the child's component and applies its head pin. -/
inductive LegalConfiguration : ClauseTree → State → ℕ → Prop where
  | leaf (pin : Option Bool) (bit : Bool) (hroot : rootAllowed pin bit) :
      LegalConfiguration (.leaf pin) (rootState pin bit) 0
  | join (pin : Option Bool) (leftHead : Bool) (left : ClauseTree)
      (rightHead : Bool) (right : ClauseTree) (bit keepLeft keepRight : Bool)
      (leftState rightState middle finalState : State) (leftScore rightScore score : ℕ)
      (hroot : rootAllowed pin bit)
      (hl : LegalConfiguration left leftState leftScore)
      (hr : LegalConfiguration right rightState rightScore)
      (hleft : edgeApply leftHead keepLeft (rootState pin bit) leftState = some middle)
      (hright : edgeApply rightHead keepRight middle rightState = some finalState)
      (hscore : score = leftScore + rightScore + edgeBonus keepLeft + edgeBonus keepRight) :
      LegalConfiguration (.join pin leftHead left rightHead right)
        finalState score

theorem legal_leaf_iff (pin : Option Bool) (state : State) (score : ℕ) :
    LegalConfiguration (.leaf pin) state score ↔
      ∃ bit, rootAllowed pin bit ∧ state = rootState pin bit ∧ score = 0 := by
  constructor
  · intro h
    cases h with
    | leaf _ bit hroot => exact ⟨bit, hroot, rfl, rfl⟩
  · rintro ⟨bit, hroot, rfl, rfl⟩
    exact .leaf pin bit hroot

/-- Fold an ordered list of child tables, retaining the order of edge merges. -/
def foldNodeChildren : List (Bool × (State → Score)) →
    (State → Score) → (State → Score)
  | [], parent => parent
  | (head, child) :: tail, parent =>
      foldNodeChildren tail (mergeTable head parent child)

/-- A node is evaluated in postorder from its initialized table and child tables. -/
def evaluateNode (pin : Option Bool) (children : List (Bool × (State → Score))) :
    State → Score :=
  foldNodeChildren children (initializeRoot pin)

theorem edgeOutcomes_empty_of_infeasible (h : Bool) (p c : State)
    (ps cs : Score) (hp : ps = none ∨ cs = none) :
    edgeOutcomes h p c ps cs = [] := by
  cases ps <;> cases cs <;> simp [edgeOutcomes] at *

/-- Feasible-state score maximum, keeping infeasibility distinct from zero. -/
def best (scores : State → Score) : Score :=
  (([ (false, false), (false, true), (true, false), (true, true) ] : List State).foldl
    (fun acc s => maxScore acc (scores s)) none)

theorem maxScore_none_left (s : Score) : maxScore none s = s := by
  cases s <;> rfl

theorem maxScore_none_right (s : Score) : maxScore s none = s := by
  cases s <;> rfl

theorem plusOne_none : plusOne none = none := rfl

theorem keepState_exact (p c : State) :
    keepState p c = if p.1 != c.1 then some (p.1, p.2 || c.2) else none := rfl

theorem deleteState_exact (h : Bool) (p c : State) :
    deleteState h p c = if (if h then p.1 else c.1) then none else
      if !(c.2 || !h) then none else some (p.1, p.2 || h) := by
  cases h <;> cases p <;> cases c <;> rfl

/-- Four states are exactly the complete key space: bit and pin-presence. -/
theorem state_cases (s : State) :
    s = (false, false) ∨ s = (false, true) ∨
    s = (true, false) ∨ s = (true, true) := by
  rcases s with ⟨b, q⟩
  cases b <;> cases q <;> simp
theorem states_complete (s : State) : s ∈ states := by
  rcases s with ⟨b, q⟩
  cases b <;> cases q <;> simp [states]
theorem mergeEntry_keep_lower (h : Bool) (parent child : State → Score)
    (p c target : State) (a b : ℕ)
    (hp : parent p = some a) (hc : child c = some b)
    (hk : keepState p c = some target) :
    scoreLe (some (a + b + 1)) (mergeEntry h parent child target) := by
  apply scoreMaxList_mem_le
  simp only [mergeEntry, List.mem_flatMap]
  refine ⟨p, states_complete p, c, states_complete c, ?_⟩
  simp [edgeOutcomes, hp, hc, hk]

theorem mergeEntry_delete_lower (h : Bool) (parent child : State → Score)
    (p c target : State) (a b : ℕ)
    (hp : parent p = some a) (hc : child c = some b)
    (hd : deleteState h p c = some target) :
    scoreLe (some (a + b)) (mergeEntry h parent child target) := by
  apply scoreMaxList_mem_le
  simp only [mergeEntry, List.mem_flatMap]
  refine ⟨p, states_complete p, c, states_complete c, ?_⟩
  simp [edgeOutcomes, hp, hc, hd]
/-- A retained or deleted edge gives a feasible lower bound for the merge. -/
theorem mergeEntry_edge_lower (h keep : Bool) (parent child : State → Score)
    (p c target : State) (a b : ℕ)
    (hp : parent p = some a) (hc : child c = some b)
    (hout : edgeApply h keep p c = some target) :
    scoreLe (some (a + b + edgeBonus keep))
      (mergeEntry h parent child target) := by
  cases keep with
  | false =>
      have hd : deleteState h p c = some target := by
        simpa [edgeApply] using hout
      simpa [edgeBonus] using mergeEntry_delete_lower h parent child p c target a b hp hc hd
  | true =>
      have hk : keepState p c = some target := by
        simpa [edgeApply] using hout
      simpa [edgeBonus] using mergeEntry_keep_lower h parent child p c target a b hp hc hk
/-- A selected child score bounded by its table still yields the corresponding merge bound. -/
theorem mergeEntry_edge_lower_of_le (h keep : Bool)
    (parent child : State → Score) (p c target : State) (a b : ℕ)
    (hp : parent p = some a) (hc : scoreLe (some b) (child c))
    (hout : edgeApply h keep p c = some target) :
    scoreLe (some (a + b + edgeBonus keep))
      (mergeEntry h parent child target) := by
  cases hchild : child c with
  | none => simp [scoreLe, hchild] at hc
  | some childScore =>
      have hnum : b ≤ childScore := by
        simpa [scoreLe, hchild] using hc
      have hlarge := mergeEntry_edge_lower h keep parent child
        p c target a childScore hp hchild hout
      have hcompare :
          scoreLe (some (a + b + edgeBonus keep))
            (some (a + childScore + edgeBonus keep)) := by
        simp [scoreLe]
        omega
      exact scoreLe_trans hcompare hlarge

/-- A concrete ordered sequence of child transitions and its additive score. -/
inductive ChildListPlan : List (Bool × (State → Score)) →
    State → ℕ → State → ℕ → Prop where
  | nil (state : State) (base : ℕ) :
      ChildListPlan [] state base state base
  | cons (head : Bool) (child : State → Score)
      (tail : List (Bool × (State → Score)))
      (start : State) (base : ℕ) (childState middle final : State)
      (childScore total : ℕ) (keep : Bool)
      (hchild : scoreLe (some childScore) (child childState))
      (hedge : edgeApply head keep start childState = some middle)
      (htail : ChildListPlan tail middle
        (base + childScore + edgeBonus keep) final total) :
      ChildListPlan ((head, child) :: tail) start base final total

/-- Every concrete child-list plan is bounded by its sequential DP fold. -/
theorem foldNodeChildren_plan_le
    (children : List (Bool × (State → Score))) (parent : State → Score)
    (start : State) (base : ℕ) (final : State) (score : ℕ)
    (hbase : scoreLe (some base) (parent start))
    (hplan : ChildListPlan children start base final score) :
    scoreLe (some score) (foldNodeChildren children parent final) := by
  induction hplan generalizing parent with
  | nil state base =>
      simpa [foldNodeChildren] using hbase
  | @cons head child tail start base childState middle final childScore score keep
      hchild hedge htail ih =>
      change scoreLe (some score)
        (foldNodeChildren tail (mergeTable head parent child) final)
      have hparent : ∃ n, parent start = some n ∧ base ≤ n := by
        cases hp : parent start with
        | none =>
            simp [scoreLe, hp] at hbase
        | some n =>
            exact ⟨n, rfl, by simpa [scoreLe, hp] using hbase⟩
      obtain ⟨parentScore, hp, hbaseNat⟩ := hparent
      have hmid := mergeEntry_edge_lower_of_le head keep parent child
        start childState middle parentScore childScore hp hchild hedge
      have hcompare :
          scoreLe (some (base + childScore + edgeBonus keep))
            (some (parentScore + childScore + edgeBonus keep)) := by
        simp [scoreLe]
        omega
      have hmid' := scoreLe_trans hcompare hmid
      exact ih (mergeTable head parent child) hmid'

/-- Any feasible result of an arbitrary child-list fold has a witnessing plan. -/
theorem foldNodeChildren_attained
    (children : List (Bool × (State → Score))) (parent : State → Score)
    (final : State) (score : ℕ)
    (h : foldNodeChildren children parent final = some score) :
    ∃ start base, parent start = some base ∧
      ChildListPlan children start base final score := by
  induction children generalizing parent final score with
  | nil =>
      simp [foldNodeChildren] at h
      exact ⟨final, score, h, .nil final score⟩
  | cons entry tail ih =>
      rcases entry with ⟨head, child⟩
      change foldNodeChildren tail (mergeTable head parent child) final =
        some score at h
      obtain ⟨middle, base, hbase, htail⟩ :=
        ih (mergeTable head parent child) final score h
      obtain ⟨start, childState, parentScore, childScore, keep,
        hparent, hchild, hedge, hscore⟩ :=
        mergeEntry_witness_exact head parent child middle base hbase
      rw [hscore] at htail
      have hchildBound : scoreLe (some childScore) (child childState) := by
        rw [hchild]
        simp [scoreLe]
      exact ⟨start, parentScore, hparent,
        .cons head child tail start parentScore childState middle final
          childScore score keep hchildBound hedge htail⟩


theorem states_nodup : states.Nodup := by
  decide
theorem mergeEntry_transition_feasible (h keep : Bool) (parent child : State → Score)
    (p c target : State)
    (hp : parent p ≠ none) (hc : child c ≠ none)
    (hout : edgeApply h keep p c = some target) :
    mergeEntry h parent child target ≠ none := by
  cases hpa : parent p with
  | none => exact (hp hpa).elim
  | some a =>
    cases hcb : child c with
    | none => exact (hc hcb).elim
    | some b =>
      have hbnd : scoreLe
          (some (a + b + edgeBonus keep))
          (mergeEntry h parent child target) := by
        cases keep with
        | false =>
            simpa [edgeApply, edgeBonus] using
              mergeEntry_delete_lower h parent child p c target a b hpa hcb hout
        | true =>
            simpa [edgeApply, edgeBonus] using
              mergeEntry_keep_lower h parent child p c target a b hpa hcb hout
      cases hval : mergeEntry h parent child target with
      | none => simp [hval, scoreLe] at hbnd
      | some _ => simp [hval]
theorem legal_configuration_feasible {tree : ClauseTree} {state : State} {score : ℕ}
    (hcfg : LegalConfiguration tree state score) : treeDP tree state ≠ none := by
  induction hcfg with
  | leaf pin bit hroot =>
      cases pin with
      | none => simp [treeDP, initializeRoot, rootState]
      | some required =>
          have hbit : bit = required := hroot
          simp [treeDP, initializeRoot, rootState, hbit]
  | join pin leftHead left rightHead right bit keepLeft keepRight
      leftState rightState middle finalState leftScore rightScore score
      hroot hl hr hleft hright hscore ihLeft ihRight =>
      have hrootTable : initializeRoot pin (rootState pin bit) ≠ none := by
        cases pin with
        | none => simp [initializeRoot, rootState]
        | some required =>
            have hbit : bit = required := hroot
            simp [initializeRoot, rootState, hbit]
      have hmiddle := mergeEntry_transition_feasible leftHead keepLeft
        (initializeRoot pin) (treeDP left) (rootState pin bit) leftState middle
        hrootTable ihLeft hleft
      have hfinal := mergeEntry_transition_feasible rightHead keepRight
        (mergeEntry leftHead (initializeRoot pin) (treeDP left))
        (treeDP right) middle rightState finalState hmiddle ihRight hright
      simpa [treeDP, mergeTable] using hfinal




theorem scoreLe_some_inv {n : ℕ} {s : Score}
    (h : scoreLe (some n) s) : ∃ m, s = some m ∧ n ≤ m := by
  cases s with
  | none => simp [scoreLe] at h
  | some m => exact ⟨m, rfl, h⟩

theorem rootInitialize_eq (pin : Option Bool) (bit : Bool)
    (h : rootAllowed pin bit) :
    initializeRoot pin (rootState pin bit) = some 0 := by
  cases pin with
  | none => rfl
  | some required =>
      change bit = required at h
      simp [initializeRoot, rootState, h]
theorem initializeRoot_some_inv (pin : Option Bool) (s : State) (n : ℕ)
    (h : initializeRoot pin s = some n) :
    ∃ bit, rootAllowed pin bit ∧ s = rootState pin bit ∧ n = 0 := by
  rcases s with ⟨bit, flag⟩
  cases pin with
  | none =>
      cases flag <;>
        simp [initializeRoot, rootState, rootAllowed] at h ⊢ <;> omega
  | some required =>
      simp [initializeRoot, rootState, rootAllowed] at h
      rcases h with ⟨⟨hbit, hflag⟩, hzero⟩
      refine ⟨required, rfl, ?_, ?_⟩
      · simp [rootState, hbit, hflag]
      · omega

/-- Every legal configuration is bounded above by the four-state table entry. -/
theorem legal_configuration_score_le {tree : ClauseTree} {state : State} {score : ℕ}
    (hcfg : LegalConfiguration tree state score) :
    scoreLe (some score) (treeDP tree state) := by
  induction hcfg with
  | leaf pin bit hroot =>
      have hinit := rootInitialize_eq pin bit hroot
      simpa [treeDP, hinit, scoreLe]
  | join pin leftHead left rightHead right bit keepLeft keepRight
      leftState rightState middle finalState leftScore rightScore score
      hroot hl hr hleft hright hscore ihLeft ihRight =>
      obtain ⟨leftMax, hleftVal, hleftBound⟩ := scoreLe_some_inv ihLeft
      obtain ⟨rightMax, hrightVal, hrightBound⟩ := scoreLe_some_inv ihRight
      have hrootVal : initializeRoot pin (rootState pin bit) = some 0 :=
        rootInitialize_eq pin bit hroot
      have hleftLower :
          scoreLe (some (leftMax + edgeBonus keepLeft))
            (mergeEntry leftHead (initializeRoot pin) (treeDP left) middle) := by
        cases keepLeft with
        | false =>
            have hdel : deleteState leftHead (rootState pin bit) leftState = some middle := by
              simpa [edgeApply] using hleft
            have h := mergeEntry_delete_lower leftHead (initializeRoot pin) (treeDP left)
              (rootState pin bit) leftState middle 0 leftMax hrootVal hleftVal hdel
            simpa [edgeBonus, Nat.zero_add] using h
        | true =>
            have hkeep : keepState (rootState pin bit) leftState = some middle := by
              simpa [edgeApply] using hleft
            have h := mergeEntry_keep_lower leftHead (initializeRoot pin) (treeDP left)
              (rootState pin bit) leftState middle 0 leftMax hrootVal hleftVal hkeep
            simpa [edgeBonus, Nat.zero_add] using h
      obtain ⟨middleMax, hmiddleVal, hmiddleBound⟩ :=
        scoreLe_some_inv hleftLower
      have hrightLower :
          scoreLe (some (middleMax + rightMax + edgeBonus keepRight))
            (mergeEntry rightHead
              (mergeEntry leftHead (initializeRoot pin) (treeDP left))
              (treeDP right) finalState) := by
        cases keepRight with
        | false =>
            have hdel : deleteState rightHead middle rightState = some finalState := by
              simpa [edgeApply] using hright
            have h := mergeEntry_delete_lower rightHead
              (mergeEntry leftHead (initializeRoot pin) (treeDP left))
              (treeDP right) middle rightState finalState middleMax rightMax
              hmiddleVal hrightVal hdel
            simpa [edgeBonus] using h
        | true =>
            have hkeep : keepState middle rightState = some finalState := by
              simpa [edgeApply] using hright
            have h := mergeEntry_keep_lower rightHead
              (mergeEntry leftHead (initializeRoot pin) (treeDP left))
              (treeDP right) middle rightState finalState middleMax rightMax
              hmiddleVal hrightVal hkeep
            simpa [edgeBonus] using h
      obtain ⟨finalMax, hfinalVal, hfinalBound⟩ :=
        scoreLe_some_inv hrightLower
      change scoreLe (some score)
        (mergeEntry rightHead
          (mergeEntry leftHead (initializeRoot pin) (treeDP left))
          (treeDP right) finalState)
      rw [hfinalVal]
      change score ≤ finalMax
      rw [hscore]
      omega
/-- Every feasible DP state has a legal configuration realizing some score. -/
theorem treeDP_nonempty_has_config (tree : ClauseTree) (state : State)
    (h : treeDP tree state ≠ none) :
    ∃ score, LegalConfiguration tree state score := by
  induction tree generalizing state with
  | leaf pin =>
      change initializeRoot pin state ≠ none at h
      cases hval : initializeRoot pin state with
      | none => exact (h hval).elim
      | some value =>
          obtain ⟨bit, hroot, hstate, hzero⟩ :=
            initializeRoot_some_inv pin state value hval
          subst state
          subst value
          exact ⟨0, .leaf pin bit hroot⟩
  | join pin leftHead left rightHead right ihLeft ihRight =>
      change mergeEntry rightHead
        (mergeEntry leftHead (initializeRoot pin) (treeDP left))
        (treeDP right) state ≠ none at h
      obtain ⟨middle, rightState, parentScore, rightScore, keepRight,
        hparent, hrightTable, hrightEdge⟩ :=
        mergeEntry_witness rightHead
          (mergeEntry leftHead (initializeRoot pin) (treeDP left))
          (treeDP right) state h
      have hparentNe : mergeEntry leftHead (initializeRoot pin) (treeDP left) middle ≠ none := by
        rw [hparent]
        simp
      obtain ⟨rootAt, leftState, rootScore, leftScore, keepLeft,
        hrootTable, hleftTable, hleftEdge⟩ :=
        mergeEntry_witness leftHead (initializeRoot pin) (treeDP left)
          middle hparentNe
      obtain ⟨bit, hroot, hrootState, hrootScore⟩ :=
        initializeRoot_some_inv pin rootAt rootScore hrootTable
      have hleftNe : treeDP left leftState ≠ none := by
        rw [hleftTable]
        simp
      have hrightNe : treeDP right rightState ≠ none := by
        rw [hrightTable]
        simp
      obtain ⟨leftConfigScore, hleftConfig⟩ := ihLeft leftState hleftNe
      obtain ⟨rightConfigScore, hrightConfig⟩ := ihRight rightState hrightNe
      rw [hrootState] at hleftEdge
      refine ⟨leftConfigScore + rightConfigScore +
        edgeBonus keepLeft + edgeBonus keepRight, ?_⟩
      exact .join pin leftHead left rightHead right bit keepLeft keepRight
        leftState rightState middle state leftConfigScore rightConfigScore _
        hroot hleftConfig hrightConfig hleftEdge hrightEdge rfl
/-- Every finite DP table entry is attained by an actual legal edge configuration. -/
theorem treeDP_attained (tree : ClauseTree) (state : State) (score : ℕ)
    (h : treeDP tree state = some score) :
    LegalConfiguration tree state score := by
  induction tree generalizing state score with
  | leaf pin =>
      change initializeRoot pin state = some score at h
      obtain ⟨bit, hroot, hstate, hzero⟩ :=
        initializeRoot_some_inv pin state score h
      subst state
      subst score
      exact .leaf pin bit hroot
  | join pin leftHead left rightHead right ihLeft ihRight =>
      change mergeEntry rightHead
        (mergeEntry leftHead (initializeRoot pin) (treeDP left))
        (treeDP right) state = some score at h
      obtain ⟨middle, rightState, parentScore, rightScore, keepRight,
        hparent, hrightTable, hrightEdge, hrightScore⟩ :=
        mergeEntry_witness_exact rightHead
          (mergeEntry leftHead (initializeRoot pin) (treeDP left))
          (treeDP right) state score h
      obtain ⟨rootAt, leftState, rootScore, leftScore, keepLeft,
        hrootTable, hleftTable, hleftEdge, hleftScore⟩ :=
        mergeEntry_witness_exact leftHead (initializeRoot pin) (treeDP left)
          middle parentScore hparent
      obtain ⟨bit, hroot, hrootState, hrootScore⟩ :=
        initializeRoot_some_inv pin rootAt rootScore hrootTable
      have hleftConfig := ihLeft leftState leftScore hleftTable
      have hrightConfig := ihRight rightState rightScore hrightTable
      rw [hrootState] at hleftEdge
      have hscore : score =
          leftScore + rightScore + edgeBonus keepLeft + edgeBonus keepRight := by
        rw [hrightScore, hleftScore, hrootScore]
        omega
      exact .join pin leftHead left rightHead right bit keepLeft keepRight
        leftState rightState middle state leftScore rightScore score
        hroot hleftConfig hrightConfig hleftEdge hrightEdge hscore
/-- Exact feasibility and score optimality for the explicit finite binary-tree model. -/
theorem treeDP_exact_optimum (tree : ClauseTree) (state : State) :
    (treeDP tree state = none ↔
      ∀ score, ¬ LegalConfiguration tree state score) ∧
    (∀ score, LegalConfiguration tree state score →
      scoreLe (some score) (treeDP tree state)) ∧
    (∀ score, treeDP tree state = some score →
      LegalConfiguration tree state score) := by
  constructor
  · constructor
    · intro hnone score hcfg
      have hfeasible := legal_configuration_feasible hcfg
      rw [hnone] at hfeasible
      exact hfeasible rfl
    · intro hno
      cases h : treeDP tree state with
      | none => simp
      | some score =>
          have hcfg := treeDP_attained tree state score h
          exact (hno score hcfg).elim
  constructor
  · exact fun score hcfg => legal_configuration_score_le hcfg
  · exact fun score hval => treeDP_attained tree state score hval
/-- Child folds respect concatenation while preserving the fixed input order. -/
theorem foldNodeChildren_append
    (left right : List (Bool × (State → Score))) (parent : State → Score) :
    foldNodeChildren (left ++ right) parent =
      foldNodeChildren right (foldNodeChildren left parent) := by
  induction left generalizing parent with
  | nil => rfl
  | cons entry tail ih =>
      rcases entry with ⟨head, child⟩
      simp [foldNodeChildren, ih]

/-- Concatenating ordered child lists is the same as sequential evaluation. -/
theorem evaluateNode_append (pin : Option Bool)
    (left right : List (Bool × (State → Score))) :
    evaluateNode pin (left ++ right) =
      foldNodeChildren right (evaluateNode pin left) := by
  simp [evaluateNode, foldNodeChildren_append]
/-- Every feasible node-table result is witnessed by a root bit and ordered edge plan. -/
theorem evaluateNode_plan_attained (pin : Option Bool)
    (children : List (Bool × (State → Score))) (final : State) (score : ℕ)
    (h : evaluateNode pin children final = some score) :
    ∃ bit, rootAllowed pin bit ∧
      ChildListPlan children (rootState pin bit) 0 final score := by
  have hfold : foldNodeChildren children (initializeRoot pin) final =
      some score := by
    simpa [evaluateNode] using h
  obtain ⟨start, base, hbase, hplan⟩ :=
    foldNodeChildren_attained children (initializeRoot pin) final score hfold
  obtain ⟨bit, hroot, hstate, hzero⟩ :=
    initializeRoot_some_inv pin start base hbase
  rw [hstate, hzero] at hplan
  exact ⟨bit, hroot, hplan⟩

/-- For any finite ordered child-table list, the fold computes exactly the
best score of its concrete edge plans, and an infeasible list remains `none`. -/
theorem evaluateNode_exact_optimum
    (pin : Option Bool) (children : List (Bool × (State → Score)))
    (final : State) :
    (evaluateNode pin children final = none ↔
      ¬ ∃ bit score, rootAllowed pin bit ∧
        ChildListPlan children (rootState pin bit) 0 final score) ∧
    (∀ bit score, rootAllowed pin bit →
      ChildListPlan children (rootState pin bit) 0 final score →
      scoreLe (some score) (evaluateNode pin children final)) ∧
    (∀ score, evaluateNode pin children final = some score →
      ∃ bit, rootAllowed pin bit ∧
        ChildListPlan children (rootState pin bit) 0 final score) := by
  have hrootValue (bit : Bool) (hroot : rootAllowed pin bit) :
      initializeRoot pin (rootState pin bit) = some 0 := by
    cases pin with
    | none => simp [initializeRoot, rootState]
    | some required =>
        change bit = required at hroot
        simp [initializeRoot, rootState, hroot]
  constructor
  · constructor
    · intro hnone hplan
      rcases hplan with ⟨bit, score, hroot, hcfg⟩
      have hbase : scoreLe (some 0)
          (initializeRoot pin (rootState pin bit)) := by
        rw [hrootValue bit hroot]
        simp [scoreLe]
      have hbound := foldNodeChildren_plan_le children
        (initializeRoot pin) (rootState pin bit) 0 final score hbase hcfg
      have hbound' : scoreLe (some score) (evaluateNode pin children final) := by
        simpa [evaluateNode] using hbound
      rw [hnone] at hbound'
      simpa [scoreLe] using hbound'
    · intro hno
      cases h : evaluateNode pin children final with
      | none => rfl
      | some score =>
          obtain ⟨bit, hroot, hplan⟩ :=
            evaluateNode_plan_attained pin children final score h
          exact (hno ⟨bit, score, hroot, hplan⟩).elim
  constructor
  · intro bit score hroot hplan
    have hbase : scoreLe (some 0)
        (initializeRoot pin (rootState pin bit)) := by
      rw [hrootValue bit hroot]
      simp [scoreLe]
    have hbound := foldNodeChildren_plan_le children
      (initializeRoot pin) (rootState pin bit) 0 final score hbase hplan
    simpa [evaluateNode] using hbound
  · exact evaluateNode_plan_attained pin children final

/-- One parent step, directed from child toward parent. -/
def parentStep {n : ℕ} (forest : TopologicalForest n)
    (child parent : Fin n) : Prop :=
  ∃ head, forest.parent child = some (head, parent)

/-- Reflexive-transitive ancestor relation, directed child to parent. -/
abbrev ParentReachability {n : ℕ} (forest : TopologicalForest n) :=
  Relation.ReflTransGen (parentStep forest)

/-- Every proper parent step increases the topological index. -/
theorem parentStep_index_lt {n : ℕ} (forest : TopologicalForest n)
    {child parent : Fin n} (h : parentStep forest child parent) :
    child.val < parent.val := by
  rcases h with ⟨head, hparent⟩
  have hmem := (forest.child_parent parent head child).2 hparent
  exact forest.child_before_parent parent head child hmem

/-- Parent reachability never decreases the index. -/
theorem parentReachability_index_le {n : ℕ} (forest : TopologicalForest n)
    {child parent : Fin n}
    (h : ParentReachability forest child parent) :
    child.val ≤ parent.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail hxy hyz ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (parentStep_index_lt forest hyz))
/-- A non-reflexive parent path has a final direct parent step. -/
theorem parentReachability_lastStep {n : ℕ} (forest : TopologicalForest n)
    {child parent : Fin n}
    (h : ParentReachability forest child parent) :
    child = parent ∨
      ∃ middle, ParentReachability forest child middle ∧
        parentStep forest middle parent := by
  induction h with
  | refl => exact Or.inl rfl
  | tail hprefix hstep ih =>
      exact Or.inr ⟨_, hprefix, hstep⟩

/-- Distinct endpoints along a parent path are strictly ordered. -/
theorem parentReachability_index_lt_of_ne {n : ℕ}
    (forest : TopologicalForest n) {child parent : Fin n}
    (h : ParentReachability forest child parent) (hne : child ≠ parent) :
    child.val < parent.val := by
  have hle := parentReachability_index_le forest h
  have hneq : child.val ≠ parent.val := by
    intro heq
    exact hne (Fin.ext heq)
  omega

theorem parentStep_deterministic {n : ℕ} (forest : TopologicalForest n)
    {x y z : Fin n} (hxy : parentStep forest x y)
    (hxz : parentStep forest x z) : y = z := by
  rcases hxy with ⟨hy, hpy⟩
  rcases hxz with ⟨hz, hpz⟩
  have hp : (hy, y) = (hz, z) := Option.some.inj (hpy.symm.trans hpz)
  exact congrArg Prod.snd hp

private theorem parentStep_or_reach {n : ℕ}
    (forest : TopologicalForest n) {x y z : Fin n}
    (hy : parentStep forest y z)
    (hreach : ParentReachability forest y x) :
    x = y ∨ ParentReachability forest z x := by
  induction hreach with
  | refl => exact Or.inl rfl
  | tail hprefix hlast ih =>
      rcases ih with heq | htail
      · subst_vars
        have hsame := parentStep_deterministic forest hy hlast
        subst_vars
        exact Or.inr Relation.ReflTransGen.refl
      · exact Or.inr (Relation.ReflTransGen.tail htail hlast)

theorem parentReachability_comparable {n : ℕ}
    (forest : TopologicalForest n) {root left right : Fin n}
    (hleft : ParentReachability forest root left)
    (hright : ParentReachability forest root right) :
    ParentReachability forest left right ∨
      ParentReachability forest right left := by
  induction hleft generalizing right with
  | refl => exact Or.inl hright
  | tail hprefix hlast ih =>
      rcases ih hright with hmidRight | hrightMid
      · rcases parentStep_or_reach forest hlast hmidRight with hEq | hleftRight
        · subst right
          exact Or.inr (Relation.ReflTransGen.tail
            Relation.ReflTransGen.refl hlast)
        · exact Or.inl hleftRight
      · exact Or.inr (Relation.ReflTransGen.tail hrightMid hlast)

/-- Distinct direct children of one parent cannot lie on each other's parent path. -/
theorem distinct_children_not_ancestor {n : ℕ}
    (forest : TopologicalForest n) (v left right : Fin n)
    (leftHead rightHead : Bool)
    (hleft : (leftHead, left) ∈ forest.children v)
    (hright : (rightHead, right) ∈ forest.children v)
    (hne : left ≠ right) :
    ¬ ParentReachability forest left right ∧
      ¬ ParentReachability forest right left := by
  have leftStep : parentStep forest left v :=
    ⟨leftHead, (forest.child_parent v leftHead left).1 hleft⟩
  have rightStep : parentStep forest right v :=
    ⟨rightHead, (forest.child_parent v rightHead right).1 hright⟩
  constructor
  · intro hreach
    rcases parentStep_or_reach forest leftStep hreach with heq | hvRight
    · exact hne heq.symm
    · have hle := parentReachability_index_le forest hvRight
      have hlt := forest.child_before_parent v rightHead right hright
      omega
  · intro hreach
    rcases parentStep_or_reach forest rightStep hreach with heq | hvLeft
    · exact hne heq
    · have hle := parentReachability_index_le forest hvLeft
      have hlt := forest.child_before_parent v leftHead left hleft
      omega

/-- The descendant subtrees rooted at distinct children of a vertex are disjoint. -/
theorem child_subtrees_disjoint {n : ℕ}
    (forest : TopologicalForest n) (v left right : Fin n)
    (leftHead rightHead : Bool)
    (hleft : (leftHead, left) ∈ forest.children v)
    (hright : (rightHead, right) ∈ forest.children v)
    (hne : left ≠ right) :
    ¬ ∃ node, ParentReachability forest node left ∧
      ParentReachability forest node right := by
  intro hcommon
  obtain ⟨node, hnodeLeft, hnodeRight⟩ := hcommon
  rcases parentReachability_comparable forest hnodeLeft hnodeRight with hleftRight | hrightLeft
  · exact (distinct_children_not_ancestor forest v left right
      leftHead rightHead hleft hright hne).1 hleftRight
  · exact (distinct_children_not_ancestor forest v left right
      leftHead rightHead hleft hright hne).2 hrightLeft

theorem parentReachability_acyclic {n : ℕ}
    (forest : TopologicalForest n) {left right : Fin n}
    (hlr : ParentReachability forest left right)
    (hrl : ParentReachability forest right left) : left = right := by
  by_contra hne
  have hlt := parentReachability_index_lt_of_ne forest hlr hne
  have hgt := parentReachability_index_lt_of_ne forest hrl (Ne.symm hne)
  omega

/-- The vertex set of a rooted subtree, defined through parent reachability. -/
noncomputable def subtreeNodes {n : ℕ}
    (forest : TopologicalForest n) (root : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun node => ParentReachability forest node root

theorem mem_subtreeNodes {n : ℕ} (forest : TopologicalForest n)
    (root node : Fin n) :
    node ∈ subtreeNodes forest root ↔ ParentReachability forest node root := by
  classical
  simp [subtreeNodes]

/-- Union of all child-subtree vertex sets in fixed child order. -/
noncomputable def childSubtreeNodes {n : ℕ} (forest : TopologicalForest n) :
    List (Bool × Fin n) → Finset (Fin n)
  | [] => ∅
  | (_, child) :: tail =>
      subtreeNodes forest child ∪ childSubtreeNodes forest tail

theorem mem_childSubtreeNodes {n : ℕ} (forest : TopologicalForest n)
    (children : List (Bool × Fin n)) (node : Fin n) :
    node ∈ childSubtreeNodes forest children ↔
      ∃ edge ∈ children, ParentReachability forest node edge.2 := by
  induction children with
  | nil => simp [childSubtreeNodes]
  | cons edge tail ih =>
      rcases edge with ⟨head, child⟩
      simp [childSubtreeNodes, mem_subtreeNodes, ih]

/-- A subtree consists exactly of its root and the disjoint child subtrees. -/
theorem subtreeNodes_decomposition {n : ℕ}
    (forest : TopologicalForest n) (root : Fin n) :
    subtreeNodes forest root =
      {root} ∪ childSubtreeNodes forest (forest.children root) := by
  classical
  ext node
  rw [mem_subtreeNodes]
  simp only [Finset.mem_union, Finset.mem_singleton]
  constructor
  · intro h
    rcases parentReachability_lastStep forest h with heq | ⟨middle, hpre, hstep⟩
    · exact Or.inl heq
    · rcases hstep with ⟨head, hparent⟩
      have hedge : (head, middle) ∈ forest.children root :=
        (forest.child_parent root head middle).2 hparent
      exact Or.inr ((mem_childSubtreeNodes forest
        (forest.children root) node).2 ⟨(head, middle), hedge, hpre⟩)
  · intro h
    rcases h with heq | hchild
    · subst node
      exact Relation.ReflTransGen.refl
    · obtain ⟨edge, hedge, hreach⟩ :=
        (mem_childSubtreeNodes forest (forest.children root) node).1 hchild
      rcases edge with ⟨head, child⟩
      have hparent := (forest.child_parent root head child).1 hedge
      exact Relation.ReflTransGen.tail hreach ⟨head, hparent⟩

/-- A parent vertex cannot lie in the subtree rooted at its child. -/
theorem parent_not_in_child_subtree {n : ℕ}
    (forest : TopologicalForest n) (parent child : Fin n) (head : Bool)
    (hchild : (head, child) ∈ forest.children parent) :
    parent ∉ subtreeNodes forest child := by
  intro h
  have hreach := (mem_subtreeNodes forest child parent).1 h
  have hle := parentReachability_index_le forest hreach
  have hlt := forest.child_before_parent parent head child hchild
  omega

/-- A root singleton and its child subtree have disjoint bit supports. -/
theorem rootSingleton_child_disjoint {n : ℕ}
    (forest : TopologicalForest n) (parent child : Fin n) (head : Bool)
    (hchild : (head, child) ∈ forest.children parent) :
    Disjoint ({parent} : Finset (Fin n)) (subtreeNodes forest child) := by
  apply Finset.disjoint_left.mpr
  intro v hvroot hvchild
  have : v = parent := Finset.mem_singleton.mp hvroot
  subst v
  exact parent_not_in_child_subtree forest parent child head hchild hvchild


/-- A finite partial vertex-bit/edge-keep assignment, zero outside its support. -/
structure SupportedAssignment (n : ℕ) where
  bitSupport : Finset (Fin n)
  edgeSupport : Finset (Fin n)
  edgeSupport_subset : edgeSupport ⊆ bitSupport
  vertexBit : Fin n → Bool
  edgeKeep : Fin n → Bool
  vertexBit_outside : ∀ v, v ∉ bitSupport → vertexBit v = false
  edgeKeep_outside : ∀ v, v ∉ edgeSupport → edgeKeep v = false

/-- Overlay disjoint local assignments, preferring the left support. -/
noncomputable def overlayAssignment {n : ℕ}
    (left right : SupportedAssignment n)
    (hdisj : Disjoint left.bitSupport right.bitSupport) :
    SupportedAssignment n where
  bitSupport := left.bitSupport ∪ right.bitSupport
  edgeSupport := left.edgeSupport ∪ right.edgeSupport
  edgeSupport_subset := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union.mpr (.inl (left.edgeSupport_subset h))
    · exact Finset.mem_union.mpr (.inr (right.edgeSupport_subset h))
  vertexBit := fun v =>
    if v ∈ left.bitSupport then left.vertexBit v else right.vertexBit v
  edgeKeep := fun v =>
    if v ∈ left.edgeSupport then left.edgeKeep v else right.edgeKeep v
  vertexBit_outside := by
    intro v hv
    have hv' : v ∉ left.bitSupport ∧ v ∉ right.bitSupport := by
      simpa [Finset.mem_union] using hv
    simp [hv'.1, right.vertexBit_outside v hv'.2]
  edgeKeep_outside := by
    intro v hv
    have hv' : v ∉ left.edgeSupport ∧ v ∉ right.edgeSupport := by
      simpa [Finset.mem_union] using hv
    simp [hv'.1, right.edgeKeep_outside v hv'.2]

theorem overlayAssignment_bit_left {n : ℕ}
    (left right : SupportedAssignment n)
    (hdisj : Disjoint left.bitSupport right.bitSupport)
    (v : Fin n) (hv : v ∈ left.bitSupport) :
    (overlayAssignment left right hdisj).vertexBit v = left.vertexBit v := by
  simp [overlayAssignment, hv]

theorem overlayAssignment_bit_right {n : ℕ}
    (left right : SupportedAssignment n)
    (hdisj : Disjoint left.bitSupport right.bitSupport)
    (v : Fin n) (hv : v ∈ right.bitSupport) :
    (overlayAssignment left right hdisj).vertexBit v = right.vertexBit v := by
  have hnot : v ∉ left.bitSupport := by
    intro hleft
    exact Finset.disjoint_left.mp hdisj hleft hv
  simp [overlayAssignment, hnot]

theorem overlayAssignment_edge_left {n : ℕ}
    (left right : SupportedAssignment n)
    (hdisj : Disjoint left.bitSupport right.bitSupport)
    (v : Fin n) (hv : v ∈ left.edgeSupport) :
    (overlayAssignment left right hdisj).edgeKeep v = left.edgeKeep v := by
  simp [overlayAssignment, hv]

theorem overlayAssignment_edge_right {n : ℕ}
    (left right : SupportedAssignment n)
    (hdisj : Disjoint left.bitSupport right.bitSupport)
    (v : Fin n) (hv : v ∈ right.edgeSupport) :
    (overlayAssignment left right hdisj).edgeKeep v = right.edgeKeep v := by
  have hnot : v ∉ left.edgeSupport := by
    intro hleft
    have hleftBit := left.edgeSupport_subset hleft
    have hrightBit := right.edgeSupport_subset hv
    exact Finset.disjoint_left.mp hdisj hleftBit hrightBit
  simp [overlayAssignment, hnot]
/-- A partial assignment to one root bit, with no selected internal edges. -/
def rootBitAssignment {n : ℕ} (root : Fin n) (bit : Bool) :
    SupportedAssignment n where
  bitSupport := {root}
  edgeSupport := ∅
  edgeSupport_subset := by simp
  vertexBit := fun v => if v = root then bit else false
  edgeKeep := fun _ => false
  vertexBit_outside := by
    intro v hv
    have hne : v ≠ root := by
      intro h
      subst v
      exact hv (Finset.mem_singleton_self root)
    simp [hne]
  edgeKeep_outside := by simp

/-- A parent is outside the union of all of its child subtrees. -/
theorem root_childSubtreeNodes_disjoint {n : ℕ}
    (forest : TopologicalForest n) (root : Fin n) :
    Disjoint ({root} : Finset (Fin n))
      (childSubtreeNodes forest (forest.children root)) := by
  apply Finset.disjoint_left.mpr
  intro v hvroot hvchildren
  have hv : v = root := Finset.mem_singleton.mp hvroot
  subst v
  obtain ⟨edge, hedge, hreach⟩ :=
    (mem_childSubtreeNodes forest (forest.children root) root).1 hvchildren
  rcases edge with ⟨head, child⟩
  exact parent_not_in_child_subtree forest root child head hedge
    ((mem_subtreeNodes forest child root).2 hreach)

/-- Overlaying the root bit with all child-subtree data preserves the
independent root choice. -/
theorem overlay_root_bit_independent {n : ℕ}
    (forest : TopologicalForest n) (root : Fin n) (bit : Bool)
    (childrenData : SupportedAssignment n)
    (hchildren : childrenData.bitSupport =
      childSubtreeNodes forest (forest.children root)) :
    (overlayAssignment (rootBitAssignment root bit) childrenData
      (by rw [rootBitAssignment, hchildren]
          exact root_childSubtreeNodes_disjoint forest root)).vertexBit root = bit := by
  have hdisj : Disjoint (rootBitAssignment root bit).bitSupport
      childrenData.bitSupport := by
    rw [rootBitAssignment, hchildren]
    exact root_childSubtreeNodes_disjoint forest root
  rw [overlayAssignment_bit_left _ _ hdisj root (by simp [rootBitAssignment])]
  simp [rootBitAssignment]

/-- Lists of assignments are separated when every later support is disjoint
from all preceding supports. -/
def PairwiseDisjointAssignments {n : ℕ} :
    List (SupportedAssignment n) → Prop
  | [] => True
  | a :: rest =>
      (∀ b ∈ rest, Disjoint a.bitSupport b.bitSupport) ∧
        PairwiseDisjointAssignments rest

def assignmentBitUnion {n : ℕ} : List (SupportedAssignment n) → Finset (Fin n)
  | [] => ∅
  | a :: rest => a.bitSupport ∪ assignmentBitUnion rest

def assignmentEdgeUnion {n : ℕ} : List (SupportedAssignment n) → Finset (Fin n)
  | [] => ∅
  | a :: rest => a.edgeSupport ∪ assignmentEdgeUnion rest

theorem assignmentEdgeUnion_subset {n : ℕ}
    (xs : List (SupportedAssignment n)) :
    assignmentEdgeUnion xs ⊆ assignmentBitUnion xs := by
  induction xs with
  | nil => simp [assignmentEdgeUnion, assignmentBitUnion]
  | cons a rest ih =>
      intro v hv
      simp only [assignmentEdgeUnion, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact Finset.mem_union.mpr (.inl (a.edgeSupport_subset hv))
      · exact Finset.mem_union.mpr (.inr (ih hv))

def firstAssignmentBit {n : ℕ} : List (SupportedAssignment n) → Fin n → Bool
  | [], _ => false
  | a :: rest, v =>
      if v ∈ a.bitSupport then a.vertexBit v else firstAssignmentBit rest v

def firstAssignmentEdge {n : ℕ} : List (SupportedAssignment n) → Fin n → Bool
  | [], _ => false
  | a :: rest, v =>
      if v ∈ a.edgeSupport then a.edgeKeep v else firstAssignmentEdge rest v

/-- Overlay a list of partial assignments, using the first supported value. -/
def overlayAssignments {n : ℕ} (xs : List (SupportedAssignment n))
    : SupportedAssignment n where
  bitSupport := assignmentBitUnion xs
  edgeSupport := assignmentEdgeUnion xs
  edgeSupport_subset := assignmentEdgeUnion_subset xs
  vertexBit := firstAssignmentBit xs
  edgeKeep := firstAssignmentEdge xs
  vertexBit_outside := by
    intro v hv
    induction xs with
    | nil => simp [firstAssignmentBit]
    | cons a rest ih =>
        simp only [assignmentBitUnion, Finset.mem_union, not_or] at hv
        simp [firstAssignmentBit, hv.1, ih hv.2]
  edgeKeep_outside := by
    intro v hv
    induction xs with
    | nil => simp [firstAssignmentEdge]
    | cons a rest ih =>
        simp only [assignmentEdgeUnion, Finset.mem_union, not_or] at hv
        simp [firstAssignmentEdge, hv.1, ih hv.2]

/-- Every supported vertex in an overlaid list came from one of its inputs. -/
theorem overlayAssignments_bitSupport_mem {n : ℕ}
    (xs : List (SupportedAssignment n)) (v : Fin n)
    (hv : v ∈ (overlayAssignments xs).bitSupport) :
    ∃ a ∈ xs, v ∈ a.bitSupport := by
  induction xs with
  | nil => simp [overlayAssignments, assignmentBitUnion] at hv
  | cons a rest ih =>
      simp only [overlayAssignments, assignmentBitUnion, Finset.mem_union] at hv
      rcases hv with ha | hr
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨b, hb, hvb⟩ := ih hr
        exact ⟨b, by simp [hb], hvb⟩

/-- Overlay preserves every input's vertex values when supports are disjoint. -/
theorem overlayAssignments_bit {n : ℕ}
    (xs : List (SupportedAssignment n))
    (h : PairwiseDisjointAssignments xs)
    (a : SupportedAssignment n) (ha : a ∈ xs)
    (v : Fin n) (hv : v ∈ a.bitSupport) :
    (overlayAssignments xs).vertexBit v = a.vertexBit v := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons b rest ih =>
      simp only [overlayAssignments, firstAssignmentBit]
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [hv]
      · have hnot : v ∉ b.bitSupport := by
          intro hmem
          exact (Finset.disjoint_left.mp (h.1 a ha) hmem hv)
        simp [hnot]
        exact ih h.2 a ha hv

/-- Overlay preserves every input's edge values on its support. -/
theorem overlayAssignments_edge {n : ℕ}
    (xs : List (SupportedAssignment n))
    (h : PairwiseDisjointAssignments xs)
    (a : SupportedAssignment n) (ha : a ∈ xs)
    (v : Fin n) (hv : v ∈ a.edgeSupport) :
    (overlayAssignments xs).edgeKeep v = a.edgeKeep v := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons b rest ih =>
      simp only [overlayAssignments, firstAssignmentEdge]
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [hv]
      · have hnot : v ∉ b.edgeSupport := by
          intro hmem
          have hvb := b.edgeSupport_subset hmem
          have hva := a.edgeSupport_subset hv
          exact (Finset.disjoint_left.mp (h.1 a ha) hvb hva)
        simp [hnot]
        exact ih h.2 a ha hv


/-- An assignment restricted to a subtree stores bits on every vertex and
edge choices only for edges internal to that subtree. -/
structure SubtreeAssignment {n : ℕ}
    (forest : TopologicalForest n) (root : Fin n) where
  data : SupportedAssignment n
  bitSupport_eq : data.bitSupport = subtreeNodes forest root
  edgeSupport_eq : data.edgeSupport =
    (subtreeNodes forest root).erase root

/-- Add the parent-to-child edge decision; it is not part of the child's
internal edge assignment. -/
def assignIncomingEdge {n : ℕ} (data : SupportedAssignment n)
    (child : Fin n) (hchild : child ∈ data.bitSupport) (keep : Bool) :
    SupportedAssignment n where

  bitSupport := data.bitSupport
  edgeSupport := insert child data.edgeSupport
  edgeSupport_subset := by
    intro v hv
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hchild
    · exact data.edgeSupport_subset hv
  vertexBit := data.vertexBit
  edgeKeep := fun v => if v = child then keep else data.edgeKeep v
  vertexBit_outside := data.vertexBit_outside
  edgeKeep_outside := by
    intro v hv
    have hne : v ≠ child := by
      intro h
      subst v
      exact hv (Finset.mem_insert_self child data.edgeSupport)
    have hout : v ∉ data.edgeSupport := by
      intro h
      exact hv (Finset.mem_insert_of_mem h)
    simp [hne, data.edgeKeep_outside v hout]

/-- Adding a parent-child edge changes neither vertex bit. -/
theorem assignIncomingEdge_preserves_vertex {n : ℕ}
    (data : SupportedAssignment n) (child : Fin n)
    (hchild : child ∈ data.bitSupport) (keep : Bool) (v : Fin n) :
    (assignIncomingEdge data child hchild keep).vertexBit v = data.vertexBit v := rfl

/-- Adding the connector edge installs its requested keep decision. -/
theorem assignIncomingEdge_at_child {n : ℕ}
    (data : SupportedAssignment n) (child : Fin n)
    (hchild : child ∈ data.bitSupport) (keep : Bool) :
    (assignIncomingEdge data child hchild keep).edgeKeep child = keep := by
  simp [assignIncomingEdge]

/-- Adding a connector edge leaves every other edge decision untouched. -/
theorem assignIncomingEdge_at_other {n : ℕ}
    (data : SupportedAssignment n) (child v : Fin n)
    (hchild : child ∈ data.bitSupport) (keep : Bool) (hne : v ≠ child) :
    (assignIncomingEdge data child hchild keep).edgeKeep v =
      data.edgeKeep v := by
  simp [assignIncomingEdge, hne]

/-- Child subtrees are disjoint as finite sets of vertex indices. -/
theorem child_subtreeNodes_disjoint {n : ℕ}
    (forest : TopologicalForest n) (v left right : Fin n)
    (leftHead rightHead : Bool)
    (hleft : (leftHead, left) ∈ forest.children v)
    (hright : (rightHead, right) ∈ forest.children v)
    (hne : left ≠ right) :
    Disjoint (subtreeNodes forest left) (subtreeNodes forest right) := by
  classical
  apply Finset.disjoint_left.mpr
  intro node hleftNode hrightNode
  exact child_subtrees_disjoint forest v left right leftHead rightHead
    hleft hright hne ⟨node, (mem_subtreeNodes forest left node).1 hleftNode,
      (mem_subtreeNodes forest right node).1 hrightNode⟩

/-- Bottom-up DP for a finite rooted forest in topological vertex order. -/
def topologicalTableAt {n : ℕ} (forest : TopologicalForest n) :
    Fin n → State → Score
  | v =>
      evaluateNode (forest.pin v) ((forest.children v).map fun edge =>
        (edge.1, topologicalTableAt forest edge.2))
termination_by v => v.val
decreasing_by
  simp_wf
  exact forest.child_before_parent v edge.1 edge.2 (by assumption)

theorem topologicalTableAt_children {n : ℕ}
    (forest : TopologicalForest n) (v : Fin n) :
    topologicalTableAt forest v =
      evaluateNode (forest.pin v) ((forest.children v).map fun edge =>
        (edge.1, topologicalTableAt forest edge.2)) := by
  rw [topologicalTableAt.eq_1]
/-- Every indexed vertex table has exactly the local child-edge optimum. -/
theorem topologicalTableAt_local_optimum {n : ℕ}
    (forest : TopologicalForest n) (v : Fin n) (final : State) :
    (topologicalTableAt forest v final = none ↔
      ¬ ∃ bit score, rootAllowed (forest.pin v) bit ∧
        ChildListPlan (forest.children v |>.map fun edge =>
          (edge.1, topologicalTableAt forest edge.2))
          (rootState (forest.pin v) bit) 0 final score) ∧
    (∀ bit score, rootAllowed (forest.pin v) bit →
      ChildListPlan (forest.children v |>.map fun edge =>
        (edge.1, topologicalTableAt forest edge.2))
        (rootState (forest.pin v) bit) 0 final score →
      scoreLe (some score) (topologicalTableAt forest v final)) ∧
    (∀ score, topologicalTableAt forest v final = some score →
      ∃ bit, rootAllowed (forest.pin v) bit ∧
        ChildListPlan (forest.children v |>.map fun edge =>
          (edge.1, topologicalTableAt forest edge.2))
          (rootState (forest.pin v) bit) 0 final score) := by
  rw [topologicalTableAt_children]
  exact evaluateNode_exact_optimum (forest.pin v)
    ((forest.children v).map fun edge =>
      (edge.1, topologicalTableAt forest edge.2)) final

/-- A retained-edge component has either no pin, a consistent pin bit, or
inconsistent pins. The two unpinned orientations are complementary choices. -/
inductive PinStatus where
  | free
  | fixed (bit : Bool)
  | conflict
  deriving DecidableEq, Repr

/-- Number of allowed complementary orientations, reduced in F₂. -/
def componentCoefficient : PinStatus → F2
  | .free => 2
  | .fixed _ => 1
  | .conflict => 0
def orientationCount : PinStatus → ℕ
  | .free => 2
  | .fixed _ => 1
  | .conflict => 0

theorem componentCoefficient_eq_orientationCount (s : PinStatus) :
    componentCoefficient s = (orientationCount s : F2) := by
  cases s with
  | free => decide
  | fixed b => rfl
  | conflict => rfl


def allComponentsPinned : List PinStatus → Prop
  | [] => True
  | .free :: _ => False
  | .conflict :: _ => False
  | .fixed _ :: rest => allComponentsPinned rest

def componentProduct : List PinStatus → F2
  | [] => 1
  | x :: xs => componentCoefficient x * componentProduct xs

/-- Product coefficient is one exactly when every component has a consistent pin. -/
theorem componentProduct_eq_one_iff (xs : List PinStatus) :
    componentProduct xs = 1 ↔ allComponentsPinned xs := by
  induction xs with
  | nil => simp [componentProduct, allComponentsPinned]
  | cons x xs ih =>
      cases x with
      | free =>
          have htwo : (2 : F2) = 0 := by decide
          simp [componentProduct, componentCoefficient, allComponentsPinned, htwo]
      | conflict => simp [componentProduct, componentCoefficient, allComponentsPinned]
      | fixed b =>
          simpa [componentProduct, componentCoefficient, allComponentsPinned] using ih


def selectorZero {n : ℕ} (s : Support n) : Prop :=
  s = (∅ : Finset (Finset (Fin n)))

/-- The zero selector has no degree; it is not assigned degree zero. -/
theorem selectorDegree_eq_none_iff {n : ℕ} (s : Support n) :
    selectorDegree s = none ↔ selectorZero s := by
  classical
  constructor
  · intro hnone
    by_contra hne
    unfold selectorZero at hne
    have hs : s.Nonempty := by
      by_contra h
      exact hne (Finset.not_nonempty_iff_eq_empty.mp h)
    unfold selectorDegree at hnone
    simp [hs] at hnone
  · intro hz
    unfold selectorZero at hz
    subst s
    simp [selectorDegree]
/-- Allowed bits are the intersection of the selector query subcube and the
intrinsic pins carried by the forest. -/
def selectorAllowedBit {n : ℕ}
    (forest : TopologicalForest n) (queryAllowed : Fin n → Bool → Prop)
    (vertex : Fin n) (bit : Bool) : Prop :=
  queryAllowed vertex bit ∧
    match forest.pin vertex with
    | none => True
    | some required => bit = required

/-- A bit assignment together with a retained-edge set is a term of the
fixed-order selector expansion. `allowedBit` captures the query subcube and
intrinsic pins; edges are indexed by their child. -/
def SelectorAssignmentLegal {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (bits : Fin n → Bool) : Prop :=
  (∀ v, allowedBit v (bits v)) ∧
    (∀ child, match forest.parent child with
      | none => child ∉ retained
      | some (head, parent) =>
          if child ∈ retained then bits child != bits parent
          else !(if head then bits parent else bits child))

/-- Legal bit assignments map to the squarefree monomial consisting of the
retained edge variables. -/
def selectorMonomial {n : ℕ} (_bits : Fin n → Bool)
    (retained : Finset (Fin n)) : Finset (Fin n) := retained

/-- For a requested monomial, these are precisely the assignments contributing
one copy of that monomial to the selector expansion. -/
noncomputable def selectorWitnesses {n : ℕ} (forest : TopologicalForest n)
    (allowedBit : Fin n → Bool → Prop) (retained : Finset (Fin n)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun bits =>
    SelectorAssignmentLegal forest allowedBit retained bits)

/-- The selector is the sum, over all legal vertex assignments, of the
monomial indexed by the retained edges. Its coefficient is therefore the
number of assignments mapping to that monomial, reduced in F₂. -/
noncomputable def fixedOrderSelector {n : ℕ} (forest : TopologicalForest n)
    (allowedBit : Fin n → Bool → Prop) : OrdinaryBooleanPolynomial n :=
  fun retained => (selectorWitnesses forest allowedBit retained).card

theorem fixedOrderSelector_coeff_card {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    fixedOrderSelector forest allowedBit retained =
      (selectorWitnesses forest allowedBit retained).card := rfl

/-- If there is no legal assignment, the corresponding coefficient is zero. -/
theorem fixedOrderSelector_coeff_zero_of_no_witness {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n))
    (h : selectorWitnesses forest allowedBit retained = ∅) :
    fixedOrderSelector forest allowedBit retained = 0 := by
  simp [fixedOrderSelector, h]

/-- A nonzero coefficient has at least one assignment witness; this is only
the one-sided implication, since distinct witnesses may cancel in F₂. -/
theorem fixedOrderSelector_nonzero_has_witness {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n))
    (h : fixedOrderSelector forest allowedBit retained ≠ 0) :
    ∃ bits, bits ∈ selectorWitnesses forest allowedBit retained := by
  by_contra hn
  have hempty : selectorWitnesses forest allowedBit retained = ∅ := by
    ext bits
    constructor
    · intro hmem
      exact (hn ⟨bits, hmem⟩).elim
    · intro hmem
      cases hmem
  exact h (fixedOrderSelector_coeff_zero_of_no_witness forest allowedBit retained hempty)

/-- A unique legal assignment contributes coefficient one, with no cancellation. -/
theorem fixedOrderSelector_coeff_one_of_unique {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (witness : Fin n → Bool)
    (hw : witness ∈ selectorWitnesses forest allowedBit retained)
    (hunique : ∀ bits, bits ∈ selectorWitnesses forest allowedBit retained →
      bits = witness) :
    fixedOrderSelector forest allowedBit retained = 1 := by
  have hset : selectorWitnesses forest allowedBit retained = {witness} := by
    ext bits
    simp only [Finset.mem_singleton]
    constructor
    · exact hunique bits
    · intro h
      subst bits
      exact hw
  simp [fixedOrderSelector, hset]

/-- Flip all assignment bits in a selected finite vertex set. -/
def flipAssignmentOn {n : ℕ} (vertices : Finset (Fin n))
    (bits : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ vertices then !bits v else bits v

theorem flipAssignmentOn_involutive {n : ℕ}
    (vertices : Finset (Fin n)) (bits : Fin n → Bool) :
    flipAssignmentOn vertices (flipAssignmentOn vertices bits) = bits := by
  funext v
  by_cases hv : v ∈ vertices <;> simp [flipAssignmentOn, hv]

/-- Normalize a solution by making a chosen component vertex zero. -/
def normalizeAssignmentOn {n : ℕ} (vertices : Finset (Fin n))
    (root : Fin n) (bits : Fin n → Bool) : Fin n → Bool :=
  if bits root then flipAssignmentOn vertices bits else bits

/-- A free component supports a fixed-point-free involution of the full
assignment solution set whenever its boundary has no retained edge and it
contains no pin. The `preserves` premise packages these two local checks. -/
theorem assignmentCount_even_of_component_flip {n : ℕ}
    (vertices : Finset (Fin n)) (root : Fin n) (hroot : root ∈ vertices)
    (valid : (Fin n → Bool) → Prop)
    [Fintype {bits : Fin n → Bool // valid bits}]
    (preserves : ∀ bits, valid bits → valid (flipAssignmentOn vertices bits)) :
    (Fintype.card {bits : Fin n → Bool // valid bits} : F2) = 0 := by
  classical
  let normalized := {bits : Fin n → Bool // valid bits ∧ bits root = false}
  let e :
      {bits : Fin n → Bool // valid bits} ≃ Bool × normalized := {
    toFun bits :=
      (bits.val root,
        ⟨normalizeAssignmentOn vertices root bits.val,
          by
            constructor
            · by_cases hbit : bits.val root
              · simpa [normalizeAssignmentOn, hbit] using preserves bits.val bits.property
              · simpa [normalizeAssignmentOn, hbit] using bits.property
            · by_cases hbit : bits.val root <;>
                simp [normalizeAssignmentOn, hbit, flipAssignmentOn, hroot]⟩)
    invFun pair :=
      ⟨if pair.1 then flipAssignmentOn vertices pair.2.val else pair.2.val,
        by
          cases pair.1 with
          | false => exact pair.2.property.1
          | true => exact preserves pair.2.val pair.2.property.1⟩
    left_inv bits := by
      apply Subtype.ext
      funext v
      by_cases hbit : bits.val root
      · simp [normalizeAssignmentOn, hbit, flipAssignmentOn_involutive]
      · simp [normalizeAssignmentOn, hbit]
    right_inv pair := by
      rcases pair with ⟨phase, bits⟩
      apply Prod.ext
      · cases phase <;>
          simp [normalizeAssignmentOn, flipAssignmentOn, hroot, bits.property.2]
      · apply Subtype.ext
        funext v
        cases phase with
        | false => simp [normalizeAssignmentOn, bits.property.2]
        | true =>
            have hrootFlip :
                flipAssignmentOn vertices bits.val root = true := by
              simp [flipAssignmentOn, hroot, bits.property.2]
            by_cases hv : v ∈ vertices
            · simp [normalizeAssignmentOn, hrootFlip, flipAssignmentOn,
                hroot, bits.property.2, hv]
            · simp [normalizeAssignmentOn, hrootFlip, flipAssignmentOn,
                hroot, bits.property.2, hv]
  }
  have hcard :
      Fintype.card {bits : Fin n → Bool // valid bits} =
        2 * Fintype.card normalized := by
    simpa [Fintype.card_prod] using Fintype.card_congr e
  rw [hcard]
  have htwo : (2 : F2) = 0 := by decide
  simp [htwo]

/-- Local closure and pin-freeness conditions that make flipping one vertex
set preserve every legal selector assignment. -/
def selectorFlipConditions {n : ℕ} (forest : TopologicalForest n)
    (allowedBit : Fin n → Bool → Prop) (retained vertices : Finset (Fin n)) :
    Prop :=
  (∀ child head parent, forest.parent child = some (head, parent) →
      (child ∈ retained →
        (child ∈ vertices ↔ parent ∈ vertices)) ∧
      (child ∉ retained →
        selectorHeadVertex head parent child ∉ vertices)) ∧
    (∀ v, v ∈ vertices → ∀ bit,
      allowedBit v bit ↔ allowedBit v (!bit))

theorem selectorAssignmentLegal_flip {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained vertices : Finset (Fin n))
    (hcond : selectorFlipConditions forest allowedBit retained vertices)
    (bits : Fin n → Bool)
    (hlegal : SelectorAssignmentLegal forest allowedBit retained bits) :
    SelectorAssignmentLegal forest allowedBit retained
      (flipAssignmentOn vertices bits) := by
  constructor
  · intro v
    have hv := hlegal.1 v
    by_cases hmem : v ∈ vertices
    · simpa [flipAssignmentOn, hmem] using
        (hcond.2 v hmem (bits v)).mp hv
    · simpa [flipAssignmentOn, hmem] using hv
  · intro child
    cases hparent : forest.parent child with
    | none =>
        simpa [SelectorAssignmentLegal, hparent] using hlegal.2 child
    | some edge =>
        rcases edge with ⟨head, parent⟩
        simp only [hparent]
        have hlocal := hcond.1 child head parent hparent
        have hEdge := hlegal.2 child
        simp only [hparent] at hEdge
        by_cases hkeep : child ∈ retained
        · have hdiff : bits child != bits parent := by
            simpa [hkeep] using hEdge
          rcases hlocal with ⟨hclosed, _⟩
          rw [if_pos hkeep]
          by_cases hchild : child ∈ vertices
          · have hpar : parent ∈ vertices := (hclosed hkeep).mp hchild
            simpa [flipAssignmentOn, hchild, hpar] using hdiff
          · have hpar : parent ∉ vertices := by
              intro h
              exact hchild ((hclosed hkeep).mpr h)
            simpa [flipAssignmentOn, hchild, hpar] using hdiff
        · have hpin : !(if head then bits parent else bits child) := by
            simpa [hkeep] using hEdge
          have hheadOutside := hlocal.2 hkeep
          rw [if_neg hkeep]
          cases head with
          | false =>
              have hchildOutside : child ∉ vertices := by
                simpa [selectorHeadVertex] using hheadOutside
              simpa [flipAssignmentOn, hchildOutside] using hpin
          | true =>
              have hparentOutside : parent ∉ vertices := by
                simpa [selectorHeadVertex] using hheadOutside
              simpa [flipAssignmentOn, hparentOutside] using hpin

theorem fixedOrderSelector_eq_fintype_card {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n))
    [Fintype {bits : Fin n → Bool //
      SelectorAssignmentLegal forest allowedBit retained bits}] :
    fixedOrderSelector forest allowedBit retained =
      (Fintype.card {bits : Fin n → Bool //
        SelectorAssignmentLegal forest allowedBit retained bits} : F2) := by
  classical
  let e :
      {bits : Fin n → Bool //
        SelectorAssignmentLegal forest allowedBit retained bits} ≃
      {bits : Fin n → Bool //
        bits ∈ selectorWitnesses forest allowedBit retained} := {
    toFun bits :=
      ⟨bits.val, by simp [selectorWitnesses, bits.property]⟩
    invFun bits :=
      ⟨bits.val, by simpa [selectorWitnesses] using bits.property⟩
    left_inv bits := by apply Subtype.ext; rfl
    right_inv bits := by apply Subtype.ext; rfl
  }
  have hcard := Fintype.card_congr e
  have hcardCast :
      (Fintype.card {bits : Fin n → Bool //
        SelectorAssignmentLegal forest allowedBit retained bits} : F2) =
        (selectorWitnesses forest allowedBit retained).card := by
    simpa using congrArg (fun k : ℕ => (k : F2)) hcard
  change (selectorWitnesses forest allowedBit retained).card =
    (Fintype.card {bits : Fin n → Bool //
      SelectorAssignmentLegal forest allowedBit retained bits} : F2)
  exact hcardCast.symm

/-- A pin-free retained component contributes zero to the coefficient: flipping
all its bits pairs every legal assignment with a distinct legal assignment. -/
theorem fixedOrderSelector_coeff_zero_of_free_component {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained vertices : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ vertices)
    (hcond : selectorFlipConditions forest allowedBit retained vertices) :
    fixedOrderSelector forest allowedBit retained = 0 := by
  classical
  rw [fixedOrderSelector_eq_fintype_card]
  exact assignmentCount_even_of_component_flip vertices root hroot
    (SelectorAssignmentLegal forest allowedBit retained)
    (fun bits hbits =>
      selectorAssignmentLegal_flip forest allowedBit retained vertices
        hcond bits hbits)

def selectorPinsSatisfied {n : ℕ} (pins : Finset (Fin n × Bool))
    (bits : Fin n → Bool) : Prop :=
  ∀ pin, pin ∈ pins → bits pin.1 = pin.2

def retainedAdjacent {n : ℕ} (forest : TopologicalForest n)
    (retained : Finset (Fin n)) (left right : Fin n) : Prop :=
  (∃ head, forest.parent left = some (head, right) ∧ left ∈ retained) ∨
    (∃ head, forest.parent right = some (head, left) ∧ right ∈ retained)

def retainedReachability {n : ℕ} (forest : TopologicalForest n)
    (retained : Finset (Fin n)) :=
  Relation.ReflTransGen (retainedAdjacent forest retained)

def RetainedAlternating {n : ℕ} (forest : TopologicalForest n)
    (retained : Finset (Fin n)) (bits : Fin n → Bool) : Prop :=
  ∀ child head parent, forest.parent child = some (head, parent) →
    child ∈ retained → bits child ≠ bits parent

theorem bool_ne_of_bne_true {a b : Bool} (h : (a != b) = true) : a ≠ b := by
  intro hab
  subst b
  simp at h

theorem bool_eq_of_opposite_endpoints {a b x y : Bool}
    (hax : a ≠ x) (hby : b ≠ y) (hab : a = b) : x = y := by
  subst b
  cases a <;> cases x <;> cases y <;> simp_all

theorem retainedAdjacent_bits_eq {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (left right : Fin n) (h : retainedAdjacent forest retained left right)
    (bits₁ bits₂ : Fin n → Bool)
    (hleft : bits₁ left = bits₂ left)
    (halt₁ : RetainedAlternating forest retained bits₁)
    (halt₂ : RetainedAlternating forest retained bits₂) :
    bits₁ right = bits₂ right := by
  rcases h with ⟨head, hparent, hkeep⟩ | ⟨head, hparent, hkeep⟩
  · exact bool_eq_of_opposite_endpoints
      (halt₁ left head right hparent hkeep)
      (halt₂ left head right hparent hkeep) hleft
  · exact bool_eq_of_opposite_endpoints
      (Ne.symm (halt₁ right head left hparent hkeep))
      (Ne.symm (halt₂ right head left hparent hkeep)) hleft

theorem retainedReachability_bits_eq {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {root vertex : Fin n}
    (hreach : retainedReachability forest retained root vertex)
    (bits₁ bits₂ : Fin n → Bool) (hroot : bits₁ root = bits₂ root)
    (halt₁ : RetainedAlternating forest retained bits₁)
    (halt₂ : RetainedAlternating forest retained bits₂) :
    bits₁ vertex = bits₂ vertex := by
  induction hreach with
  | refl => exact hroot
  | tail hpath hstep ih =>
      exact retainedAdjacent_bits_eq forest retained _ _ hstep bits₁ bits₂ ih
        halt₁ halt₂

/-- One pin in each retained component forces all admissible assignments to
agree: equality propagates along retained paths. -/
theorem assignments_equal_if_every_component_pinned {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (pins : Finset (Fin n × Bool))
    (coverage : ∀ vertex, ∃ root bit, (root, bit) ∈ pins ∧
      retainedReachability forest retained root vertex)
    (bits₁ bits₂ : Fin n → Bool)
    (hpins₁ : selectorPinsSatisfied pins bits₁)
    (hpins₂ : selectorPinsSatisfied pins bits₂)
    (halt₁ : RetainedAlternating forest retained bits₁)
    (halt₂ : RetainedAlternating forest retained bits₂) :
    bits₁ = bits₂ := by
  funext vertex
  obtain ⟨root, bit, hpin, hreach⟩ := coverage vertex
  apply retainedReachability_bits_eq forest retained hreach bits₁ bits₂
    ((hpins₁ ⟨root, bit⟩ hpin).trans (hpins₂ ⟨root, bit⟩ hpin).symm)
    halt₁ halt₂

theorem selectorLegal_retainedAlternating {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (bits : Fin n → Bool)
    (hlegal : SelectorAssignmentLegal forest allowedBit retained bits) :
    RetainedAlternating forest retained bits := by
  intro child head parent hparent hkeep
  apply bool_ne_of_bne_true
  have h := hlegal.2 child
  simpa [SelectorAssignmentLegal, hparent, hkeep] using h

theorem selectorWitnesses_unique_of_pinned_coverage {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (pins : Finset (Fin n × Bool))
    (coverage : ∀ vertex, ∃ root bit, (root, bit) ∈ pins ∧
      retainedReachability forest retained root vertex)
    (hpins : ∀ bits, bits ∈ selectorWitnesses forest allowedBit retained →
      selectorPinsSatisfied pins bits)
    {bits₁ bits₂ : Fin n → Bool}
    (h₁ : bits₁ ∈ selectorWitnesses forest allowedBit retained)
    (h₂ : bits₂ ∈ selectorWitnesses forest allowedBit retained) :
    bits₁ = bits₂ := by
  classical
  have hlegal₁ :
      SelectorAssignmentLegal forest allowedBit retained bits₁ :=
    (Finset.mem_filter.mp h₁).2
  have hlegal₂ :
      SelectorAssignmentLegal forest allowedBit retained bits₂ :=
    (Finset.mem_filter.mp h₂).2
  exact assignments_equal_if_every_component_pinned forest retained pins
    coverage bits₁ bits₂ (hpins bits₁ h₁) (hpins bits₂ h₂)
    (selectorLegal_retainedAlternating forest allowedBit retained bits₁ hlegal₁)
    (selectorLegal_retainedAlternating forest allowedBit retained bits₂ hlegal₂)

theorem fixedOrderSelector_coeff_one_of_pinned_coverage {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (pins : Finset (Fin n × Bool))
    (witness : Fin n → Bool)
    (hwitness : witness ∈ selectorWitnesses forest allowedBit retained)
    (coverage : ∀ vertex, ∃ root bit, (root, bit) ∈ pins ∧
      retainedReachability forest retained root vertex)
    (hpins : ∀ bits, bits ∈ selectorWitnesses forest allowedBit retained →
      selectorPinsSatisfied pins bits) :
    fixedOrderSelector forest allowedBit retained = 1 := by
  apply fixedOrderSelector_coeff_one_of_unique forest allowedBit retained witness
    hwitness
  intro bits hbits
  exact selectorWitnesses_unique_of_pinned_coverage forest allowedBit retained
    pins coverage hpins hbits hwitness

/-- Pins are those intrinsic single-bit restrictions and the zero-membership
pins imposed by deleted edges. -/
noncomputable def selectorForcedPins {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) : Finset (Fin n × Bool) := by
  classical
  exact
    (Finset.univ.filter fun pin =>
      allowedBit pin.1 pin.2 ∧ ¬ allowedBit pin.1 (!pin.2)) ∪
    (Finset.univ.filter fun pin =>
      pin.2 = false ∧
        ∃ child head parent,
          forest.parent child = some (head, parent) ∧
          child ∉ retained ∧
          pin.1 = selectorHeadVertex head parent child)

/-- The vertices of one retained-edge connected component. -/
noncomputable def retainedComponent {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (root : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun vertex =>
    retainedReachability forest retained root vertex

def selectorPinsCover {n : ℕ} (forest : TopologicalForest n)
    (allowedBit : Fin n → Bool → Prop) (retained : Finset (Fin n)) : Prop :=
  ∀ vertex, ∃ pin ∈ selectorForcedPins forest allowedBit retained,
    retainedReachability forest retained pin.1 vertex

theorem retainedAdjacent_symm {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {left right : Fin n}
    (h : retainedAdjacent forest retained left right) :
    retainedAdjacent forest retained right left := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem retainedReachability_symm {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {left right : Fin n}
    (h : retainedReachability forest retained left right) :
    retainedReachability forest retained right left := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hprefix hstep ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.tail Relation.ReflTransGen.refl
          (retainedAdjacent_symm forest retained hstep)) ih

theorem retainedComponent_root_mem {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (root : Fin n) : root ∈ retainedComponent forest retained root := by
  classical
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

theorem retainedComponent_adjacent_iff {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (root left right : Fin n)
    (h : retainedAdjacent forest retained left right) :
    left ∈ retainedComponent forest retained root ↔
      right ∈ retainedComponent forest retained root := by
  classical
  constructor
  · intro hleft
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · exact Relation.ReflTransGen.tail
        ((Finset.mem_filter.mp hleft).2) h
  · intro hright
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · exact Relation.ReflTransGen.tail
        ((Finset.mem_filter.mp hright).2)
        (retainedAdjacent_symm forest retained h)

/-- Reachable vertices have the same full connected component. -/
theorem retainedComponent_eq_of_reachable {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {left right : Fin n}
    (h : retainedReachability forest retained left right) :
    retainedComponent forest retained left =
      retainedComponent forest retained right := by
  classical
  ext vertex
  simp only [retainedComponent, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hleft
    exact Relation.ReflTransGen.trans
      (retainedReachability_symm forest retained h) hleft
  · intro hright
    exact Relation.ReflTransGen.trans h hright

theorem retainedComponent_eq_iff_reachable {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (left right : Fin n) :
    retainedComponent forest retained left =
      retainedComponent forest retained right ↔
        retainedReachability forest retained left right := by
  classical
  constructor
  · intro heq
    have hmem : right ∈ retainedComponent forest retained left := by
      rw [heq]
      exact retainedComponent_root_mem forest retained right
    exact (Finset.mem_filter.mp hmem).2
  · exact retainedComponent_eq_of_reachable forest retained

/-- The finite set of all retained-edge connected components, including
isolated vertices. Its cardinality is the component count. -/
noncomputable def retainedComponents {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.image (retainedComponent forest retained)

noncomputable def retainedComponentCount {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) : ℕ :=
  (retainedComponents forest retained).card

theorem retainedComponentCount_le_vertices {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    retainedComponentCount forest retained ≤ n := by
  classical
  unfold retainedComponentCount retainedComponents
  calc
    (Finset.univ.image (retainedComponent forest retained)).card ≤
        Finset.univ.card := Finset.card_image_le
    _ = n := by simp

theorem retainedComponent_mem_retainedComponents {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (root : Fin n) :
    retainedComponent forest retained root ∈
      retainedComponents forest retained := by
  classical
  exact Finset.mem_image.mpr
    ⟨root, Finset.mem_univ _, rfl⟩

/-- Pin coverage is exactly the assertion that every component in the finite
component set contains a forced pin. -/
theorem selectorPinsCover_iff_everyComponentPinned {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    selectorPinsCover forest allowedBit retained ↔
      ∀ component ∈ retainedComponents forest retained,
        ∃ pin ∈ selectorForcedPins forest allowedBit retained,
          pin.1 ∈ component := by
  classical
  constructor
  · intro hcover component hcomponent
    obtain ⟨root, _, hEq⟩ := Finset.mem_image.mp hcomponent
    subst component
    obtain ⟨pin, hpin, hreach⟩ := hcover root
    exact ⟨pin, hpin,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        retainedReachability_symm forest retained hreach⟩⟩
  · intro hpinned vertex
    let component := retainedComponent forest retained vertex
    have hcomponent :
        component ∈ retainedComponents forest retained :=
      retainedComponent_mem_retainedComponents forest retained vertex
    obtain ⟨pin, hpin, hmem⟩ := hpinned component hcomponent
    exact ⟨pin, hpin,
      retainedReachability_symm forest retained (Finset.mem_filter.mp hmem).2⟩

/-- Every legal assignment satisfies its actual single-bit and deleted-edge
pins. -/
theorem selectorLegal_satisfies_forcedPins {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (bits : Fin n → Bool)
    (hlegal : SelectorAssignmentLegal forest allowedBit retained bits) :
    selectorPinsSatisfied (selectorForcedPins forest allowedBit retained) bits := by
  classical
  intro pin hpin
  rcases pin with ⟨vertex, bit⟩
  simp only [selectorForcedPins, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hpin
  rcases hpin with ⟨hallowed, hnot⟩ |
      ⟨hfalse, child, head, parent, hparent, hdeleted, hvertex⟩
  · have hvertexAllowed := hlegal.1 vertex
    cases bit <;> cases hbit : bits vertex <;> simp_all
  · have hedge := hlegal.2 child
    simp only [hparent] at hedge
    have hhead : !(if head then bits parent else bits child) := by
      simpa [hdeleted] using hedge
    have hheadZero : (if head then bits parent else bits child) = false := by
      cases hvalue : (if head then bits parent else bits child) <;>
        simp [hvalue] at hhead ⊢
    cases head with
    | false =>
        have hvertex' : vertex = child := by
          simpa [selectorHeadVertex] using hvertex
        rw [hvertex']
        simpa [hfalse] using hheadZero
    | true =>
        have hvertex' : vertex = parent := by
          simpa [selectorHeadVertex] using hvertex
        rw [hvertex']
        simpa [hfalse] using hheadZero

/-- If a retained component has no forced pin, flipping it preserves all
selector assignments. -/
theorem selectorFlipConditions_of_unpinnedComponent {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (root : Fin n)
    (bits : Fin n → Bool)
    (hallowed : ∀ vertex, vertex ∈ retainedComponent forest retained root →
      allowedBit vertex (bits vertex))
    (hNoPin : ∀ pin, pin ∈ selectorForcedPins forest allowedBit retained →
      pin.1 ∉ retainedComponent forest retained root) :
    selectorFlipConditions forest allowedBit retained
      (retainedComponent forest retained root) := by
  classical
  constructor
  · intro child head parent hparent
    constructor
    · intro hkeep
      exact retainedComponent_adjacent_iff forest retained root child parent
        (Or.inl ⟨head, hparent, hkeep⟩)
    · intro hdeleted hhead
      have hpin :
          (selectorHeadVertex head parent child, false) ∈
            selectorForcedPins forest allowedBit retained := by
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_univ _
        · exact ⟨rfl, child, head, parent, hparent, hdeleted, rfl⟩
      exact hNoPin _ hpin hhead
  · intro vertex hvertex bit
    have hbit : allowedBit vertex (bits vertex) := hallowed vertex hvertex
    have hother : allowedBit vertex (!(bits vertex)) := by
      by_contra hnot
      have hpin :
          (vertex, bits vertex) ∈
            selectorForcedPins forest allowedBit retained := by
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hbit, hnot⟩
      exact hNoPin _ hpin hvertex
    have hall : ∀ value : Bool, allowedBit vertex value := by
      intro value
      cases hvalue : bits vertex <;> cases value <;> simp_all
    constructor <;> intro _ <;> exact hall _

/-- No forced pin in a retained component makes its selector coefficient zero. -/
theorem fixedOrderSelector_coeff_zero_of_unpinnedComponent {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) (root : Fin n)
    (hNoPin : ∀ pin, pin ∈ selectorForcedPins forest allowedBit retained →
      pin.1 ∉ retainedComponent forest retained root) :
    fixedOrderSelector forest allowedBit retained = 0 := by
  classical
  by_cases hwitness :
      (selectorWitnesses forest allowedBit retained).Nonempty
  · obtain ⟨bits, hbits⟩ := hwitness
    have hlegal : SelectorAssignmentLegal forest allowedBit retained bits :=
      (Finset.mem_filter.mp hbits).2
    exact fixedOrderSelector_coeff_zero_of_free_component
      forest allowedBit retained (retainedComponent forest retained root) root
      (retainedComponent_root_mem forest retained root)
      (selectorFlipConditions_of_unpinnedComponent forest allowedBit retained
        root bits (fun vertex _ => hlegal.1 vertex) hNoPin)
  · have hempty : selectorWitnesses forest allowedBit retained = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hwitness
    exact fixedOrderSelector_coeff_zero_of_no_witness
      forest allowedBit retained hempty

/-- If any retained component is unpinned, its coefficient is zero. -/
theorem fixedOrderSelector_coeff_zero_of_not_pinCovering {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n))
    (hnot : ¬ selectorPinsCover forest allowedBit retained) :
    fixedOrderSelector forest allowedBit retained = 0 := by
  classical
  unfold selectorPinsCover at hnot
  push_neg at hnot
  obtain ⟨vertex, hvertex⟩ := hnot
  have hNoPin :
      ∀ pin, pin ∈ selectorForcedPins forest allowedBit retained →
        pin.1 ∉ retainedComponent forest retained vertex := by
    intro pin hpin hmem
    have hreach :=
      (Finset.mem_filter.mp hmem).2
    exact hvertex pin hpin (retainedReachability_symm forest retained hreach)
  exact fixedOrderSelector_coeff_zero_of_unpinnedComponent
    forest allowedBit retained vertex hNoPin

/-- The actual selector coefficient is one exactly when it has a legal
assignment and every retained-edge component contains an actual pin. -/
theorem fixedOrderSelector_coeff_one_iff_pinsCovering {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    fixedOrderSelector forest allowedBit retained = 1 ↔
      (selectorWitnesses forest allowedBit retained).Nonempty ∧
        selectorPinsCover forest allowedBit retained := by
  classical
  constructor
  · intro hone
    have hnonzero : fixedOrderSelector forest allowedBit retained ≠ 0 := by
      intro hz
      have h10 : (1 : F2) ≠ 0 := by decide
      exact h10 (hone.symm.trans hz)
    obtain ⟨bits, hbits⟩ :=
      fixedOrderSelector_nonzero_has_witness forest allowedBit retained hnonzero
    refine ⟨⟨bits, hbits⟩, ?_⟩
    intro vertex
    by_contra hvertex
    have hnotCover : ¬ selectorPinsCover forest allowedBit retained := by
      intro hcover
      exact hvertex (hcover vertex)
    have hzero := fixedOrderSelector_coeff_zero_of_not_pinCovering
      forest allowedBit retained hnotCover
    exact (by decide : (1 : F2) ≠ 0) (hone.symm.trans hzero)
  · rintro ⟨⟨bits, hbits⟩, hcover⟩
    have hlegal : SelectorAssignmentLegal forest allowedBit retained bits :=
      (Finset.mem_filter.mp hbits).2
    have hcoverage :
        ∀ vertex, ∃ root bit,
          (root, bit) ∈ selectorForcedPins forest allowedBit retained ∧
            retainedReachability forest retained root vertex := by
      intro vertex
      obtain ⟨pin, hpin, hreach⟩ := hcover vertex
      exact ⟨pin.1, pin.2, hpin, hreach⟩
    exact fixedOrderSelector_coeff_one_of_pinned_coverage
      forest allowedBit retained (selectorForcedPins forest allowedBit retained)
      bits hbits hcoverage
      (fun assignment hassignment =>
        selectorLegal_satisfies_forcedPins forest allowedBit retained assignment
          (Finset.mem_filter.mp hassignment).2)
/-- In this F₂ selector, every nonzero coefficient is exactly one; this is
derived from assignment parity and component pinning, not assumed. -/
theorem fixedOrderSelector_nonzero_iff_one {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    fixedOrderSelector forest allowedBit retained ≠ 0 ↔
      fixedOrderSelector forest allowedBit retained = 1 := by
  classical
  constructor
  · intro hnonzero
    obtain ⟨bits, hbits⟩ :=
      fixedOrderSelector_nonzero_has_witness forest allowedBit retained hnonzero
    have hcover : selectorPinsCover forest allowedBit retained := by
      by_contra hnot
      exact hnonzero
        (fixedOrderSelector_coeff_zero_of_not_pinCovering
          forest allowedBit retained hnot)
    exact (fixedOrderSelector_coeff_one_iff_pinsCovering
      forest allowedBit retained).2 ⟨⟨bits, hbits⟩, hcover⟩
  · intro hone hzero
    exact (by decide : (1 : F2) ≠ 0) (hone.symm.trans hzero)

/-- Exact coefficient criterion stated by the finite set of all forest
components, with isolated vertices counted as components. -/
theorem fixedOrderSelector_coeff_one_iff_everyComponentPinned {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    fixedOrderSelector forest allowedBit retained = 1 ↔
      (selectorWitnesses forest allowedBit retained).Nonempty ∧
        ∀ component ∈ retainedComponents forest retained,
          ∃ pin ∈ selectorForcedPins forest allowedBit retained,
            pin.1 ∈ component := by
  rw [fixedOrderSelector_coeff_one_iff_pinsCovering,
    selectorPinsCover_iff_everyComponentPinned]

/-- Sparse representation of a Boolean multilinear polynomial over F₂:
each listed squarefree monomial has coefficient one. -/
structure BooleanMultilinear (n : ℕ) where
  terms : Support n

def booleanCoeff {n : ℕ} (p : BooleanMultilinear n)
    (t : Finset (Fin n)) : F2 :=
  if t ∈ p.terms then 1 else 0

theorem booleanCoeff_eq_one_iff {n : ℕ} (p : BooleanMultilinear n)
    (t : Finset (Fin n)) :
    booleanCoeff p t = 1 ↔ t ∈ p.terms := by
  simp [booleanCoeff]

theorem booleanCoeff_ne_zero_iff {n : ℕ} (p : BooleanMultilinear n)
    (t : Finset (Fin n)) :
    booleanCoeff p t ≠ 0 ↔ t ∈ p.terms := by
  simp [booleanCoeff]

noncomputable def booleanDegree {n : ℕ} (p : BooleanMultilinear n) : Option ℕ :=
  selectorDegree p.terms

theorem booleanDegree_none_iff_zero {n : ℕ} (p : BooleanMultilinear n) :
    booleanDegree p = none ↔ p.terms = ∅ := by
  exact selectorDegree_eq_none_iff p.terms

/-- The finite-support polynomial whose coefficient at each monomial is the
actual fixed-order selector coefficient. -/
noncomputable def fixedOrderSelectorPolynomial {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop) :
    BooleanMultilinear n := by
  classical
  exact ⟨Finset.univ.filter fun retained =>
    fixedOrderSelector forest allowedBit retained ≠ 0⟩

theorem booleanCoeff_fixedOrderSelectorPolynomial {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    booleanCoeff (fixedOrderSelectorPolynomial forest allowedBit) retained =
      fixedOrderSelector forest allowedBit retained := by
  classical
  by_cases hzero : fixedOrderSelector forest allowedBit retained = 0
  · simp [booleanCoeff, fixedOrderSelectorPolynomial, hzero]
  · have hone := (fixedOrderSelector_nonzero_iff_one
      forest allowedBit retained).mp hzero
    simp [booleanCoeff, fixedOrderSelectorPolynomial, hzero, hone]

noncomputable def fixedOrderSelectorDegree {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop) : Option ℕ :=
  booleanDegree (fixedOrderSelectorPolynomial forest allowedBit)
theorem fixedOrderSelectorDegree_eq_nonzeroSupport {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop) :
    fixedOrderSelectorDegree forest allowedBit =
      selectorDegree (Finset.univ.filter fun retained =>
        fixedOrderSelector forest allowedBit retained ≠ 0) := rfl


theorem fixedOrderSelectorDegree_none_iff_zero {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop) :
    fixedOrderSelectorDegree forest allowedBit = none ↔
      ∀ retained, fixedOrderSelector forest allowedBit retained = 0 := by
  classical
  rw [fixedOrderSelectorDegree, booleanDegree_none_iff_zero]
  constructor
  · intro hempty retained
    by_contra hnonzero
    have hmem : retained ∈
        (fixedOrderSelectorPolynomial forest allowedBit).terms := by
      simp [fixedOrderSelectorPolynomial, hnonzero]
    simp [hempty] at hmem
  · intro hall
    ext retained
    simp [fixedOrderSelectorPolynomial, hall retained]

end P06ClauseTreeDP

/-!
Independent structural lemmas for the global forest bridge.  Every finite
functional parent forest with strictly increasing parent indices has exactly
one top root per undirected component.  This is the component accounting needed
when combining the root tables; it does not itself identify selector degree
with the DP optimum.
-/

namespace P06ClauseTreeDP

noncomputable def forestRoots {n : ℕ} (forest : TopologicalForest n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun vertex => forest.parent vertex = none

theorem mem_forestRoots_iff {n : ℕ} (forest : TopologicalForest n)
    (vertex : Fin n) :
    vertex ∈ forestRoots forest ↔ forest.parent vertex = none := by
  classical
  simp [forestRoots]

private theorem parentRoot_exists_aux {n : ℕ}
    (forest : TopologicalForest n) :
    ∀ measure : ℕ, ∀ vertex : Fin n,
      n - vertex.val = measure →
        ∃ root, forest.parent root = none ∧
          ParentReachability forest vertex root := by
  intro measure
  induction measure using Nat.strong_induction_on with
  | h measure ih =>
      intro vertex hmeasure
      cases hparent : forest.parent vertex with
      | none => exact ⟨vertex, hparent, Relation.ReflTransGen.refl⟩
      | some edge =>
          rcases edge with ⟨head, parent⟩
          have hstep : parentStep forest vertex parent := ⟨head, hparent⟩
          have hindex := parentStep_index_lt forest hstep
          have hmeasure' : n - parent.val < measure := by omega
          obtain ⟨root, hroot, hpath⟩ :=
            ih (n - parent.val) hmeasure' parent rfl
          refine ⟨root, hroot, ?_⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.tail Relation.ReflTransGen.refl hstep) hpath

theorem parentRoot_exists {n : ℕ} (forest : TopologicalForest n)
    (vertex : Fin n) :
    ∃ root, forest.parent root = none ∧
      ParentReachability forest vertex root :=
  parentRoot_exists_aux forest (n - vertex.val) vertex rfl

theorem parentReachability_from_root_eq {n : ℕ}
    (forest : TopologicalForest n) {root vertex : Fin n}
    (hroot : forest.parent root = none)
    (h : ParentReachability forest root vertex) : root = vertex := by
  induction h with
  | refl => rfl
  | tail hprefix hstep ih =>
      rw [← ih] at hstep
      rcases hstep with ⟨head, hparent⟩
      rw [hroot] at hparent
      cases hparent

theorem parentRoot_unique {n : ℕ} (forest : TopologicalForest n)
    {vertex root₁ root₂ : Fin n}
    (h₁ : ParentReachability forest vertex root₁)
    (h₂ : ParentReachability forest vertex root₂)
    (hroot₁ : forest.parent root₁ = none)
    (hroot₂ : forest.parent root₂ = none) : root₁ = root₂ := by
  rcases parentReachability_comparable forest h₁ h₂ with h | h
  · exact parentReachability_from_root_eq forest hroot₁ h
  · exact (parentReachability_from_root_eq forest hroot₂ h).symm

noncomputable def forestRootOf {n : ℕ} (forest : TopologicalForest n)
    (vertex : Fin n) : Fin n :=
  Classical.choose (parentRoot_exists forest vertex)

theorem forestRootOf_spec {n : ℕ} (forest : TopologicalForest n)
    (vertex : Fin n) :
    forest.parent (forestRootOf forest vertex) = none ∧
      ParentReachability forest vertex (forestRootOf forest vertex) :=
  Classical.choose_spec (parentRoot_exists forest vertex)

theorem forestRootOf_eq_of_parentStep {n : ℕ}
    (forest : TopologicalForest n) {child parent : Fin n}
    (h : parentStep forest child parent) :
    forestRootOf forest child = forestRootOf forest parent := by
  have hchild := forestRootOf_spec forest child
  have hparent := forestRootOf_spec forest parent
  have hpath := Relation.ReflTransGen.trans
    (Relation.ReflTransGen.tail Relation.ReflTransGen.refl h) hparent.2
  exact parentRoot_unique forest
    (h₁ := hchild.2) (h₂ := hpath)
    (hroot₁ := hchild.1) (hroot₂ := hparent.1)

theorem forestRootOf_eq_of_retainedAdjacent {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {left right : Fin n}
    (h : retainedAdjacent forest retained left right) :
    forestRootOf forest left = forestRootOf forest right := by
  rcases h with ⟨head, hparent, hkeep⟩ | ⟨head, hparent, hkeep⟩
  · exact forestRootOf_eq_of_parentStep forest ⟨head, hparent⟩
  · exact (forestRootOf_eq_of_parentStep forest ⟨head, hparent⟩).symm

theorem forestRootOf_eq_of_retainedReachability {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {left right : Fin n}
    (h : retainedReachability forest retained left right) :
    forestRootOf forest left = forestRootOf forest right := by
  induction h with
  | refl => rfl
  | tail hprefix hstep ih =>
      exact ih.trans
        (forestRootOf_eq_of_retainedAdjacent forest retained hstep)

theorem parentReachability_to_allRetained {n : ℕ}
    (forest : TopologicalForest n) {left right : Fin n}
    (h : ParentReachability forest left right) :
    retainedReachability forest Finset.univ left right := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hprefix hstep ih =>
      rcases hstep with ⟨head, hparent⟩
      have hedge : retainedAdjacent forest Finset.univ _ _ :=
        Or.inl ⟨head, hparent, Finset.mem_univ _⟩
      exact Relation.ReflTransGen.tail ih hedge

theorem retainedReachability_all_iff_rootEq {n : ℕ}
    (forest : TopologicalForest n) (left right : Fin n) :
    retainedReachability forest Finset.univ left right ↔
      forestRootOf forest left = forestRootOf forest right := by
  constructor
  · exact forestRootOf_eq_of_retainedReachability forest Finset.univ
  · intro hroot
    have hleft := forestRootOf_spec forest left
    have hright : ParentReachability forest right (forestRootOf forest left) := by
      rw [hroot]
      exact (forestRootOf_spec forest right).2
    exact Relation.ReflTransGen.trans
      (parentReachability_to_allRetained forest hleft.2)
      (retainedReachability_symm forest Finset.univ
        (parentReachability_to_allRetained forest hright))

theorem forestRootOf_eq_self_of_root {n : ℕ}
    (forest : TopologicalForest n) {root : Fin n}
    (hroot : forest.parent root = none) : forestRootOf forest root = root := by
  exact parentRoot_unique forest (forestRootOf_spec forest root).2
    Relation.ReflTransGen.refl (forestRootOf_spec forest root).1 hroot

theorem retainedComponent_allEdges_eq_subtreeNodes {n : ℕ}
    (forest : TopologicalForest n) (vertex : Fin n) :
    retainedComponent forest Finset.univ vertex =
      subtreeNodes forest (forestRootOf forest vertex) := by
  classical
  ext node
  rw [mem_subtreeNodes]
  simp only [retainedComponent, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    have hrootEq := (retainedReachability_all_iff_rootEq forest vertex node).mp h
    have hnode := forestRootOf_spec forest node
    have hvertex := forestRootOf_spec forest vertex
    rw [← hrootEq] at hnode
    exact hnode.2
  · intro h
    have hvertex := forestRootOf_spec forest vertex
    have hleft := parentReachability_to_allRetained forest hvertex.2
    have hright := parentReachability_to_allRetained forest h
    exact Relation.ReflTransGen.trans hleft
      (retainedReachability_symm forest Finset.univ hright)

theorem retainedComponents_allEdges_eq_rootSubtrees {n : ℕ}
    (forest : TopologicalForest n) :
    retainedComponents forest Finset.univ =
      (forestRoots forest).image (subtreeNodes forest) := by
  classical
  ext component
  constructor
  · intro hcomponent
    obtain ⟨vertex, _, hEq⟩ := Finset.mem_image.mp hcomponent
    rw [← hEq, retainedComponent_allEdges_eq_subtreeNodes]
    exact Finset.mem_image.mpr
      ⟨forestRootOf forest vertex,
        (mem_forestRoots_iff forest _).2
          (forestRootOf_spec forest vertex).1, rfl⟩
  · intro hcomponent
    obtain ⟨root, hroot, hEq⟩ := Finset.mem_image.mp hcomponent
    have hrootEq := forestRootOf_eq_self_of_root forest
      ((mem_forestRoots_iff forest root).1 hroot)
    have hclass :
        retainedComponent forest Finset.univ root =
          subtreeNodes forest root := by
      rw [retainedComponent_allEdges_eq_subtreeNodes, hrootEq]
    rw [← hEq, ← hclass]
    exact retainedComponent_mem_retainedComponents forest Finset.univ root

theorem retainedComponentCount_allEdges_eq_rootCount {n : ℕ}
    (forest : TopologicalForest n) :
    retainedComponentCount forest Finset.univ = (forestRoots forest).card := by
  classical
  rw [retainedComponentCount, retainedComponents_allEdges_eq_rootSubtrees]
  apply Finset.card_image_of_injOn
  intro left hleft right hright heq
  have hleftMem : left ∈ subtreeNodes forest right := by
    rw [← heq]
    exact (mem_subtreeNodes forest left left).2 Relation.ReflTransGen.refl
  exact parentRoot_unique forest Relation.ReflTransGen.refl
    ((mem_subtreeNodes forest right left).1 hleftMem)
    ((mem_forestRoots_iff forest left).1 hleft)
    ((mem_forestRoots_iff forest right).1 hright)

/-- Deleting every non-retained parent edge yields a finite forest whose
ordinary connected components are exactly the original retained components. -/
def retainedSubforest {n : ℕ} (forest : TopologicalForest n)
    (retained : Finset (Fin n)) : TopologicalForest n where
  pin := forest.pin
  parent := fun child =>
    if child ∈ retained then forest.parent child else none
  children := fun vertex =>
    (forest.children vertex).filter fun edge => edge.2 ∈ retained
  child_parent := by
    intro vertex head child
    simp [List.mem_filter, forest.child_parent, and_comm]
  children_nodup := by
    intro vertex
    exact (forest.children_nodup vertex).filter _
  child_before_parent := by
    intro vertex head child hmember
    exact forest.child_before_parent vertex head child
      (List.mem_filter.mp hmember).1

theorem mem_retainedSubforestRoots_iff {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (vertex : Fin n) :
    vertex ∈ forestRoots (retainedSubforest forest retained) ↔
      forest.parent vertex = none ∨ vertex ∉ retained := by
  rw [mem_forestRoots_iff]
  by_cases hretained : vertex ∈ retained <;>
    simp [retainedSubforest, hretained]

theorem retainedSubforest_rootOf_eq_deletedChild {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {child : Fin n} (hdeleted : child ∉ retained) :
    forestRootOf (retainedSubforest forest retained) child = child := by
  apply forestRootOf_eq_self_of_root
  simp [retainedSubforest, hdeleted]

theorem retainedSubforest_roots_separate_deletedEdge {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {child parent : Fin n} (head : Bool)
    (hparent : forest.parent child = some (head, parent))
    (hdeleted : child ∉ retained) :
    forestRootOf (retainedSubforest forest retained) child ≠
      forestRootOf (retainedSubforest forest retained) parent := by
  intro heq
  have hchildRoot := retainedSubforest_rootOf_eq_deletedChild
    forest retained hdeleted
  have hpath :=
    (forestRootOf_spec (retainedSubforest forest retained) parent).2
  rw [← heq, hchildRoot] at hpath
  have hle := parentReachability_index_le
    (retainedSubforest forest retained) hpath
  have hlt := parentStep_index_lt forest ⟨head, hparent⟩
  omega

theorem retainedSubforest_roots_join_keptEdge {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {child parent : Fin n} (head : Bool)
    (hparent : forest.parent child = some (head, parent))
    (hkept : child ∈ retained) :
    forestRootOf (retainedSubforest forest retained) child =
      forestRootOf (retainedSubforest forest retained) parent := by
  apply forestRootOf_eq_of_parentStep
  refine ⟨head, ?_⟩
  simp [retainedSubforest, hkept, hparent]

theorem retainedSubforest_edge_component_iff {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    {child parent : Fin n} (head : Bool)
    (hparent : forest.parent child = some (head, parent)) :
    forestRootOf (retainedSubforest forest retained) child =
      forestRootOf (retainedSubforest forest retained) parent ↔
      child ∈ retained := by
  constructor
  · intro heq
    by_contra hdeleted
    exact retainedSubforest_roots_separate_deletedEdge
      forest retained head hparent hdeleted heq
  · exact retainedSubforest_roots_join_keptEdge
      forest retained head hparent

theorem retainedSubforest_adjacent_iff {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (left right : Fin n) :
    retainedAdjacent (retainedSubforest forest retained) Finset.univ left right ↔
      retainedAdjacent forest retained left right := by
  classical
  simp [retainedAdjacent, retainedSubforest, and_comm]

theorem retainedSubforest_reachability_iff {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n))
    (left right : Fin n) :
    retainedReachability (retainedSubforest forest retained)
      Finset.univ left right ↔ retainedReachability forest retained left right := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprefix hstep ih =>
        exact Relation.ReflTransGen.tail ih
          ((retainedSubforest_adjacent_iff forest retained _ _).mp hstep)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprefix hstep ih =>
        exact Relation.ReflTransGen.tail ih
          ((retainedSubforest_adjacent_iff forest retained _ _).mpr hstep)

def selectorRootPinsCover {n : ℕ} (forest : TopologicalForest n)
    (allowedBit : Fin n → Bool → Prop) (retained : Finset (Fin n)) : Prop :=
  ∀ root, root ∈ forestRoots (retainedSubforest forest retained) →
    ∃ pin ∈ selectorForcedPins forest allowedBit retained,
      retainedReachability forest retained pin.1 root

theorem selectorPinsCover_iff_rootPinsCover {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    selectorPinsCover forest allowedBit retained ↔
      selectorRootPinsCover forest allowedBit retained := by
  constructor
  · intro hcover root hroot
    exact hcover root
  · intro hcover vertex
    let root := forestRootOf (retainedSubforest forest retained) vertex
    have hrootSpec := forestRootOf_spec
      (retainedSubforest forest retained) vertex
    have hroot : root ∈ forestRoots (retainedSubforest forest retained) :=
      (mem_forestRoots_iff (retainedSubforest forest retained) root).2
        hrootSpec.1
    obtain ⟨pin, hpin, hpinRoot⟩ := hcover root hroot
    have hrootVertexSub :
        retainedReachability (retainedSubforest forest retained)
          Finset.univ root vertex :=
      retainedReachability_symm (retainedSubforest forest retained) Finset.univ
        (parentReachability_to_allRetained
          (retainedSubforest forest retained) hrootSpec.2)
    have hrootVertex := (retainedSubforest_reachability_iff
      forest retained root vertex).1 hrootVertexSub
    exact ⟨pin, hpin, Relation.ReflTransGen.trans hpinRoot hrootVertex⟩

theorem fixedOrderSelector_coeff_one_iff_rootPinned {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) :
    fixedOrderSelector forest allowedBit retained = 1 ↔
      (selectorWitnesses forest allowedBit retained).Nonempty ∧
        selectorRootPinsCover forest allowedBit retained := by
  rw [fixedOrderSelector_coeff_one_iff_pinsCovering,
    selectorPinsCover_iff_rootPinsCover]

theorem retainedComponents_eq_subforestComponents {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    retainedComponents forest retained =
      retainedComponents (retainedSubforest forest retained) Finset.univ := by
  classical
  ext component
  constructor
  · intro hcomponent
    obtain ⟨vertex, _, hEq⟩ := Finset.mem_image.mp hcomponent
    apply Finset.mem_image.mpr
    refine ⟨vertex, Finset.mem_univ _, ?_⟩
    rw [← hEq]
    ext node
    simp [retainedComponent, retainedSubforest_reachability_iff]
  · intro hcomponent
    obtain ⟨vertex, _, hEq⟩ := Finset.mem_image.mp hcomponent
    apply Finset.mem_image.mpr
    refine ⟨vertex, Finset.mem_univ _, ?_⟩
    rw [← hEq]
    ext node
    simp [retainedComponent, retainedSubforest_reachability_iff]

theorem retainedComponentCount_eq_retainedSubforestRootCount {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    retainedComponentCount forest retained =
      (forestRoots (retainedSubforest forest retained)).card := by
  rw [retainedComponentCount, retainedComponents_eq_subforestComponents]
  exact retainedComponentCount_allEdges_eq_rootCount
    (retainedSubforest forest retained)

noncomputable def deletedEdgeChildren {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun vertex =>
    vertex ∉ retained ∧ forest.parent vertex ≠ none

theorem retainedSubforest_roots_eq_originalRoots_union_deleted {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    forestRoots (retainedSubforest forest retained) =
      forestRoots forest ∪ deletedEdgeChildren forest retained := by
  classical
  ext vertex
  rw [mem_retainedSubforestRoots_iff, Finset.mem_union,
    mem_forestRoots_iff]
  simp only [deletedEdgeChildren, Finset.mem_filter,
    Finset.mem_univ, true_and]
  tauto

theorem retainedComponentCount_eq_roots_add_deletedEdges {n : ℕ}
    (forest : TopologicalForest n) (retained : Finset (Fin n)) :
    retainedComponentCount forest retained =
      (forestRoots forest).card + (deletedEdgeChildren forest retained).card := by
  classical
  have hdisjoint : Disjoint (forestRoots forest)
      (deletedEdgeChildren forest retained) := by
    apply Finset.disjoint_left.mpr
    intro vertex hroot hdeleted
    exact (Finset.mem_filter.mp hdeleted).2.2
      ((mem_forestRoots_iff forest vertex).mp hroot)
  rw [retainedComponentCount_eq_retainedSubforestRootCount,
    retainedSubforest_roots_eq_originalRoots_union_deleted,
    Finset.card_union_of_disjoint hdisjoint]

theorem selectorForcedPins_deletedEdgeHead {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) {child parent : Fin n} (head : Bool)
    (hparent : forest.parent child = some (head, parent))
    (hdeleted : child ∉ retained) :
    (selectorHeadVertex head parent child, false) ∈
      selectorForcedPins forest allowedBit retained := by
  classical
  unfold selectorForcedPins
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ _
  · constructor
    · rfl
    · exact ⟨child, head, parent, hparent, hdeleted, rfl⟩

theorem selectorDeletedEdgeHead_hasPin {n : ℕ}
    (forest : TopologicalForest n) (allowedBit : Fin n → Bool → Prop)
    (retained : Finset (Fin n)) {child parent : Fin n} (head : Bool)
    (hparent : forest.parent child = some (head, parent))
    (hdeleted : child ∉ retained) :
    ∃ pin ∈ selectorForcedPins forest allowedBit retained,
      retainedReachability forest retained pin.1
        (selectorHeadVertex head parent child) :=
  ⟨(selectorHeadVertex head parent child, false),
    selectorForcedPins_deletedEdgeHead
      forest allowedBit retained head hparent hdeleted,
    Relation.ReflTransGen.refl⟩

end P06ClauseTreeDP

/-!
The fixed-order selector with intrinsic pins on a topological forest has
degree equal to the sum of its pinned-root optima. The proof identifies
nonzero coefficients with globally consistent four-state runs and routes
attaining child plans from roots to leaves. It does not assert a runtime bound.
-/

namespace P06ClauseTreeDP

/-- The four-state root table's optimum when the open component is required
already to contain a pin. -/
def rootTableBest {n : ℕ} (forest : TopologicalForest n) (root : Fin n) : Score :=
  maxScore (topologicalTableAt forest root (false, true))
    (topologicalTableAt forest root (true, true))

/-- Sum the independent pinned-root optima; an infeasible root makes the
whole forest infeasible. -/
noncomputable def forestRootDPValue {n : ℕ}
    (forest : TopologicalForest n) : Score :=
  ((forestRoots forest).toList.map (rootTableBest forest)).foldl
    scoreAdd (some 0)

def forestPinAllowedBit {n : ℕ} (forest : TopologicalForest n) :
    Fin n → Bool → Prop :=
  selectorAllowedBit forest (fun _ _ => True)

theorem topologicalTableAt_eq_initializeRoot_of_noChildren {n : ℕ}
    (forest : TopologicalForest n) (vertex : Fin n)
    (hchildren : forest.children vertex = []) :
    topologicalTableAt forest vertex = initializeRoot (forest.pin vertex) := by
  rw [topologicalTableAt_children, hchildren]
  simp [evaluateNode, foldNodeChildren]

theorem rootTableBest_eq_zero_iff_pin {n : ℕ}
    (forest : TopologicalForest n) (vertex : Fin n)
    (hchildren : forest.children vertex = []) :
    rootTableBest forest vertex = some 0 ↔ (forest.pin vertex).isSome := by
  unfold rootTableBest
  rw [topologicalTableAt_eq_initializeRoot_of_noChildren forest vertex hchildren]
  cases forest.pin vertex with
  | none => decide
  | some bit => cases bit <;> decide

private theorem foldl_scoreAdd_none (xs : List Score) :
    xs.foldl scoreAdd none = none := by
  induction xs with
  | nil => rfl
  | cons value tail ih => simp [scoreAdd, ih]

private theorem foldl_scoreAdd_none_of_mem_none {xs : List Score}
    (hnone : none ∈ xs) (a : Score) : xs.foldl scoreAdd a = none := by
  induction xs generalizing a with
  | nil => simp at hnone
  | cons head tail ih =>
      rcases List.mem_cons.mp hnone with eq | ht
      · subst head
        cases a <;> exact foldl_scoreAdd_none tail
      · exact ih ht _

theorem forestRoots_eq_univ_of_noParents {n : ℕ}
    (forest : TopologicalForest n)
    (hparent : ∀ vertex, forest.parent vertex = none) :
    forestRoots forest = Finset.univ := by
  classical
  ext vertex
  simp [forestRoots, hparent]

theorem children_nil_of_noParents {n : ℕ}
    (forest : TopologicalForest n)
    (hparent : ∀ vertex, forest.parent vertex = none)
    (vertex : Fin n) : forest.children vertex = [] := by
  cases hchildren : forest.children vertex with
  | nil => rfl
  | cons edge tail =>
      rcases edge with ⟨head, child⟩
      have hedge := (forest.child_parent vertex head child).1 (by simp [hchildren])
      rw [hparent child] at hedge
      cases hedge

theorem forestRootDPValue_eq_pins_of_noParents {n : ℕ}
    (forest : TopologicalForest n)
    (hparent : ∀ vertex, forest.parent vertex = none) :
    forestRootDPValue forest =
      if ∀ vertex, (forest.pin vertex).isSome then some 0 else none := by
  classical
  have hroots := forestRoots_eq_univ_of_noParents forest hparent
  rw [forestRootDPValue, hroots]
  by_cases hall : ∀ vertex, (forest.pin vertex).isSome
  · rw [if_pos hall]
    have hz : rootTableBest forest = fun _ => some 0 := by
      funext v
      exact (rootTableBest_eq_zero_iff_pin forest v
        (children_nil_of_noParents forest hparent v)).2 (hall v)
    rw [hz]
    generalize (Finset.univ : Finset (Fin n)).toList = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  · rw [if_neg hall]
    obtain ⟨v, hv⟩ := not_forall.mp hall
    apply foldl_scoreAdd_none_of_mem_none
    refine List.mem_map.mpr ⟨v, by simp, ?_⟩
    unfold rootTableBest
    rw [topologicalTableAt_eq_initializeRoot_of_noChildren forest v
      (children_nil_of_noParents forest hparent v)]
    cases h : forest.pin v <;> simp [initializeRoot, maxScore, h] at hv ⊢

variable {n : ℕ} (f : TopologicalForest n)

private theorem intrinsic (v : Fin n) (b : Bool) :
    (forestPinAllowedBit f v b ∧ ¬ forestPinAllowedBit f v (!b)) ↔
      f.pin v = some b := by
  unfold forestPinAllowedBit selectorAllowedBit
  cases f.pin v with
  | none => simp
  | some a => cases a <;> cases b <;> simp

theorem fixedOrderSelector_noParents (hp : ∀ v, f.parent v = none)
    (t : Finset (Fin n)) :
    fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0 ↔
      t = ∅ ∧ ∀ v, (f.pin v).isSome := by
  classical
  rw [fixedOrderSelector_nonzero_iff_one, fixedOrderSelector_coeff_one_iff_pinsCovering]
  constructor
  · rintro ⟨⟨bits, hb⟩, hc⟩
    have hl : SelectorAssignmentLegal f (forestPinAllowedBit f) t bits :=
      (Finset.mem_filter.mp hb).2
    constructor
    · exact Finset.eq_empty_iff_forall_notMem.mpr fun v => by simpa [hp] using hl.2 v
    · intro v
      obtain ⟨⟨u,b⟩, h, hr⟩ := hc v
      have he : u = v := by
        change retainedReachability f t u v at hr
        clear h
        induction hr with
        | refl => rfl
        | tail _ hs _ => simp [retainedAdjacent, hp] at hs
      subst u
      simp [selectorForcedPins, hp, intrinsic] at h
      simp [h]
  · rintro ⟨rfl, hall⟩
    constructor
    · refine ⟨fun v => (f.pin v).getD false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro v
        unfold forestPinAllowedBit selectorAllowedBit
        cases h : f.pin v <;> simp [h]
      · intro v
        simp [hp]
    · intro v
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall v)
      exact ⟨(v,b), Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (intrinsic f v b).mpr hb⟩)), Relation.ReflTransGen.refl⟩

theorem fixedOrderSelectorDegree_noParents (hp : ∀ v, f.parent v = none) :
    fixedOrderSelectorDegree f (forestPinAllowedBit f) = forestRootDPValue f := by
  classical
  rw [fixedOrderSelectorDegree_eq_nonzeroSupport, forestRootDPValue_eq_pins_of_noParents f hp]
  split
  next h =>
    have he : (Finset.univ.filter fun t =>
        fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0) = {∅} := by
      ext t
      simp [fixedOrderSelector_noParents f hp, h]
    rw [he]
    simp [selectorDegree]
  next h =>
    apply (selectorDegree_eq_none_iff _).mpr
    ext t
    simp [fixedOrderSelector_noParents f hp, h]


variable (t : Finset (Fin n))

/-- Pins available before the edge from `v` to its parent is processed. -/
def openPinned (v : Fin n) : Prop :=
  ∃ u, ParentReachability (retainedSubforest f t) u v ∧
    ((f.pin u).isSome ∨ ∃ c, f.parent c = some (true,u) ∧ c ∉ t)

theorem openPinned_step (v : Fin n) :
    openPinned f t v ↔ (f.pin v).isSome ∨
      ∃ e ∈ f.children v, if e.2 ∈ t then openPinned f t e.2 else e.1 = true := by
  constructor
  · rintro ⟨u, hr, h⟩
    rcases parentReachability_lastStep _ hr with rfl | ⟨c, hc, a, ha⟩
    · rcases h with h | ⟨c, hp, hd⟩
      · exact .inl h
      · exact .inr ⟨(true,c), (f.child_parent _ _ _).mpr hp, by simp [hd]⟩
    · by_cases hk : c ∈ t
      · simp [retainedSubforest, hk] at ha
        exact .inr ⟨(a,c), (f.child_parent _ _ _).mpr ha,
          by simpa [hk] using (show openPinned f t c from ⟨u,hc,h⟩)⟩
      · simp [retainedSubforest, hk] at ha
  · rintro (h | ⟨⟨a,c⟩, he, h⟩)
    · exact ⟨v, .refl, .inl h⟩
    have hp := (f.child_parent _ _ _).mp he
    by_cases hk : c ∈ t
    · have ho : openPinned f t c := by simpa [hk] using h
      obtain ⟨u, hr, hu⟩ := ho
      exact ⟨u, .tail hr ⟨a, by simp [retainedSubforest, hk, hp]⟩, hu⟩
    · have ha : a = true := by simpa [hk] using h
      subst a
      exact ⟨v, .refl, .inr ⟨c,hp,hk⟩⟩

private theorem root_cover (v : Fin n) (hv : v ∈ forestRoots (retainedSubforest f t)) :
    (∃ p ∈ selectorForcedPins f (forestPinAllowedBit f) t,
      retainedReachability f t p.1 v) ↔
      openPinned f t v ∨ (v ∉ t ∧ ∃ w, f.parent v = some (false,w)) := by
  classical
  let g := retainedSubforest f t
  have hroot : g.parent v = none := (mem_forestRoots_iff _ _).mp hv
  constructor
  · rintro ⟨⟨u,b⟩, hp, hr⟩
    have he := (retainedReachability_all_iff_rootEq g u v).mp
      ((retainedSubforest_reachability_iff f t u v).mpr hr)
    rw [forestRootOf_eq_self_of_root g hroot] at he
    have hu := (forestRootOf_spec g u).2
    rw [he] at hu
    rcases Finset.mem_union.mp hp with hi | hd
    · have hb := (intrinsic f u b).mp (Finset.mem_filter.mp hi).2
      exact .inl ⟨u,hu,.inl (by simp [hb])⟩
    · obtain ⟨_, c,a,w,hc,hdel,hhead⟩ := (Finset.mem_filter.mp hd).2
      cases a with
      | true =>
        have huw : u = w := hhead
        subst w
        exact .inl ⟨u,hu,.inr ⟨c,hc,hdel⟩⟩
      | false =>
        have huc : u = c := hhead
        subst c
        have huv := (retainedSubforest_rootOf_eq_deletedChild f t hdel).symm.trans he
        subst u
        exact .inr ⟨hdel,w,hc⟩
  · rintro (⟨u,hu,h⟩ | ⟨hd,w,hp⟩)
    · have hr := (retainedSubforest_reachability_iff f t u v).mp
        (parentReachability_to_allRetained g hu)
      rcases h with hi | ⟨c,hp,hd⟩
      · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hi
        exact ⟨(u,b), Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (intrinsic f u b).mpr hb⟩)), hr⟩
      · exact ⟨_, selectorForcedPins_deletedEdgeHead f _ t true hp hd, hr⟩
    · exact selectorDeletedEdgeHead_hasPin f _ t false hp hd

/-- Local constraints for a single global state assignment. -/
structure ForestRun (s : Fin n → State) : Prop where
  allowed : ∀ v, rootAllowed (f.pin v) (s v).1
  roots : ∀ v, f.parent v = none → v ∉ t ∧ (s v).2 = true
  edge : ∀ v a c, (a,c) ∈ f.children v →
    if c ∈ t then (s c).1 ≠ (s v).1
    else (if a then (s v).1 else (s c).1) = false ∧ (a = true → (s c).2 = true)
  flag : ∀ v, (s v).2 = true ↔ (f.pin v).isSome ∨
    ∃ e ∈ f.children v, if e.2 ∈ t then (s e.2).2 = true else e.1 = true

theorem ForestRun.open_iff {s : Fin n → State} (h : ForestRun f t s) (v : Fin n) :
    (s v).2 = true ↔ openPinned f t v := by
  rw [h.flag, openPinned_step]
  apply or_congr_right
  apply exists_congr
  rintro ⟨a,c⟩
  apply and_congr_right
  intro he
  by_cases hk : c ∈ t
  · have := f.child_before_parent v a c he
    simpa only [hk, if_true] using ForestRun.open_iff h c
  · simp [hk]
termination_by v.val

theorem fixedOrderSelector_iff_run :
    fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0 ↔ ∃ s, ForestRun f t s := by
  classical
  rw [fixedOrderSelector_nonzero_iff_one, fixedOrderSelector_coeff_one_iff_rootPinned]
  constructor
  · rintro ⟨⟨b,hb⟩,hc⟩
    have hl : SelectorAssignmentLegal f (forestPinAllowedBit f) t b :=
      (Finset.mem_filter.mp hb).2
    refine ⟨fun v => (b v, decide (openPinned f t v)), ?_, ?_, ?_, ?_⟩
    · intro v
      exact (hl.1 v).2
    · intro v hv
      have hr := (mem_retainedSubforestRoots_iff f t v).mpr (.inl hv)
      have ho := (root_cover f t v hr).mp (hc v hr)
      exact ⟨by simpa [hv] using hl.2 v, by simpa [hv] using ho⟩
    · intro v a c he
      have hp := (f.child_parent _ _ _).mp he
      have h := hl.2 c
      by_cases hk : c ∈ t
      · simpa [hp,hk] using h
      · rw [if_neg hk]
        refine ⟨by simpa [hp,hk] using h, ?_⟩
        rintro rfl
        have hr := (mem_retainedSubforestRoots_iff f t c).mpr (.inr hk)
        simpa [hp] using (root_cover f t c hr).mp (hc c hr)
    · intro v
      simpa using openPinned_step f t v
  · rintro ⟨s,h⟩
    constructor
    · refine ⟨fun v => (s v).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun v => ⟨trivial,h.allowed v⟩, ?_⟩⟩
      intro c
      cases hp : f.parent c with
      | none => exact (h.roots c hp).1
      | some e =>
        rcases e with ⟨a,v⟩
        have he := h.edge v a c ((f.child_parent _ _ _).mpr hp)
        by_cases hk : c ∈ t
        · simpa [hk] using he
        · rw [if_neg hk] at he
          simpa [hk] using he.1
    · intro c hr
      apply (root_cover f t c hr).mpr
      rcases (mem_retainedSubforestRoots_iff f t c).mp hr with hp | hd
      · exact .inl ((h.open_iff f t c).mp (h.roots c hp).2)
      · cases hp : f.parent c with
        | none => exact .inl ((h.open_iff f t c).mp (h.roots c hp).2)
        | some e =>
          rcases e with ⟨a,v⟩
          cases a with
          | false => exact .inr ⟨hd,v,rfl⟩
          | true =>
            have he := h.edge v true c ((f.child_parent _ _ _).mpr hp)
            rw [if_neg hd] at he
            exact .inl ((h.open_iff f t c).mp (he.2 rfl))


def Delivery.valid (d : Delivery) (a b : Bool) : Prop :=
  if d.keep then d.st.1 ≠ b
  else (if a then b else d.st.1) = false ∧ (a = true → d.st.2 = true)

def Delivery.pin (d : Delivery) (a : Bool) : Bool :=
  if d.keep then d.st.2 else a

def Delivery.cost (d : Delivery) := d.val + edgeBonus d.keep

theorem edge_spec (d : Delivery) (a : Bool) (p q : State) :
    edgeApply a d.keep p d.st = some q ↔
    d.valid a p.1 ∧ q = (p.1,p.2 || d.pin a) := by
  rcases d with ⟨⟨x,y⟩,k,m⟩
  rcases p with ⟨b,g⟩
  cases k <;> cases a <;> cases x <;> cases y <;> cases b <;>
    simp [edgeApply, keepState, deleteState, Delivery.valid, Delivery.pin, eq_comm]

structure Batch (es : List (Edge n)) (p : State) (base : ℕ) (q : State)
    (total : ℕ) (d : Edge n → Delivery) : Prop where
  feasible : ∀ e ∈ es, scoreLe (some (d e).val) (topologicalTableAt f e.2 (d e).st)
  valid : ∀ e ∈ es, (d e).valid e.1 p.1
  bit : q.1 = p.1
  flag : q.2 = true ↔ p.2 = true ∨ ∃ e ∈ es, (d e).pin e.1 = true
  cost : total = base + ∑ e ∈ es.toFinset, (d e).cost

private theorem plan_iff (es : List (Edge n)) (hn : es.Nodup)
    (p : State) (base : ℕ) (q : State) (total : ℕ) :
    ChildListPlan (es.map fun e => (e.1,topologicalTableAt f e.2)) p base q total ↔
      ∃ d, Batch f es p base q total d := by
  induction es generalizing p base with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨default, by simp, by simp, rfl, by simp, by simp⟩
    · rintro ⟨d,h⟩
      have hb := h.bit
      have hf : q.2 = p.2 := by simpa using h.flag
      have ht : total = base := by simpa using h.cost
      have he : q = p := Prod.ext hb hf
      subst q total
      exact .nil _ _
  | cons e es ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hn
    have hne' : e ∉ es.toFinset := by simpa
    constructor
    · intro h
      cases h with
      | cons _ _ _ _ _ st mid _ val _ k hf he ht =>
        let x : Delivery := ⟨st,k,val⟩
        obtain ⟨hv,hm⟩ := (edge_spec x e.1 p mid).mp he
        subst mid
        obtain ⟨d,hd⟩ := (ih hn _ _).mp ht
        let D := Function.update d e x
        have de : D e = x := Function.update_self ..
        have dr : ∀ i ∈ es, D i = d i := fun i hi =>
          Function.update_of_ne (show i ≠ e from fun h => hne (h ▸ hi)) _ _
        refine ⟨D, ?_, ?_, hd.bit, ?_, ?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · rw [de]; exact hf
          · rw [dr i hi]; exact hd.feasible _ hi
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · rw [de]; exact hv
          · rw [dr i hi]; exact hd.valid _ hi
        · have hex : (∃ i ∈ es, (D i).pin i.1 = true) ↔
              ∃ i ∈ es, (d i).pin i.1 = true := by
            apply exists_congr
            intro i
            exact and_congr_right fun hi => by rw [dr i hi]
          simp only [hd.flag, Bool.or_eq_true, List.mem_cons, or_and_right, exists_or, exists_eq_left, de, hex, or_assoc]
        · have hs : (∑ i ∈ es.toFinset, (D i).cost) = ∑ i ∈ es.toFinset, (d i).cost :=
            Finset.sum_congr rfl fun i hi => by rw [dr i (List.mem_toFinset.mp hi)]
          rw [List.toFinset_cons, Finset.sum_insert hne', de, hs, hd.cost]
          simp [x, Delivery.cost, Nat.add_assoc]
    · rintro ⟨d,h⟩
      have hm : e ∈ e :: es := by simp
      refine .cons _ _ _ _ _ (d e).st (p.1,p.2 || (d e).pin e.1) _ (d e).val _
        (d e).keep (h.feasible _ hm) ((edge_spec (d e) _ _ _).mpr ⟨h.valid _ hm,rfl⟩) ?_
      apply (ih hn _ _).mpr
      refine ⟨d, fun i hi => h.feasible _ (List.mem_cons_of_mem _ hi),
        fun i hi => h.valid _ (List.mem_cons_of_mem _ hi), h.bit, ?_, ?_⟩
      · simp only [h.flag, List.mem_cons, or_and_right, exists_or, exists_eq_left, Bool.or_eq_true, or_assoc]
      · rw [h.cost, List.toFinset_cons, Finset.sum_insert hne']
        simp [Delivery.cost, Nat.add_assoc]

theorem account (d : Fin n → Delivery)
    (hr : ∀ v ∈ forestRoots f, (d v).keep = false) :
    (∑ v ∈ forestRoots f, (d v).val) +
      (∑ v, ∑ e ∈ (f.children v).toFinset, (d e.2).cost) =
    (∑ v, (d v).val) + (Finset.univ.filter fun v => (d v).keep).card := by
  have hc : (∑ v, ∑ e ∈ (f.children v).toFinset, (d e.2).cost) =
      ∑ v ∈ (forestRoots f)ᶜ, (d v).cost := by
    rw [Finset.sum_sigma']
    apply Finset.sum_bij (fun i _ => i.2.2)
    · rintro ⟨v,a,c⟩ hi
      have hp := (f.child_parent v a c).mp
        (List.mem_toFinset.mp (Finset.mem_sigma.mp hi).2)
      simp [mem_forestRoots_iff, hp]
    · rintro ⟨v,a,c⟩ hi ⟨w,b,z⟩ hj (rfl : c = z)
      have hp := (f.child_parent v a c).mp
        (List.mem_toFinset.mp (Finset.mem_sigma.mp hi).2)
      have hq := (f.child_parent w b c).mp
        (List.mem_toFinset.mp (Finset.mem_sigma.mp hj).2)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans hq))
      rfl
    · intro c hc
      simp [mem_forestRoots_iff] at hc
      cases hp : f.parent c with
      | none => contradiction
      | some e =>
        rcases e with ⟨a,v⟩
        exact ⟨⟨v,a,c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          List.mem_toFinset.mpr ((f.child_parent _ _ _).mpr hp)⟩, rfl⟩
    · intros; rfl
  have he : (∑ v ∈ forestRoots f, (d v).val) = ∑ v ∈ forestRoots f, (d v).cost :=
    Finset.sum_congr rfl fun v hv => by simp [Delivery.cost,edgeBonus,hr v hv]
  rw [hc, he, Finset.sum_add_sum_compl]
  simp [Delivery.cost, edgeBonus, Finset.sum_add_distrib, ← Finset.sum_filter]

theorem root_sum (r : Fin n → ℕ)
    (h : ∀ v ∈ forestRoots f, rootTableBest f v = some (r v)) :
    forestRootDPValue f = some (∑ v ∈ forestRoots f, r v) := by
  have aux : ∀ xs : List (Fin n), xs.Nodup → (∀ v ∈ xs, rootTableBest f v = some (r v)) →
      ∀ a, (xs.map (rootTableBest f)).foldl scoreAdd (some a) =
        some (a + ∑ v ∈ xs.toFinset, r v) := by
    intro xs
    induction xs with
    | nil => simp
    | cons v xs ih =>
      intro hn hx a
      obtain ⟨hv,hn⟩ := List.nodup_cons.mp hn
      rw [List.map_cons, List.foldl_cons, hx v (by simp), scoreAdd,
        ih hn (fun i hi => hx i (List.mem_cons_of_mem v hi)), List.toFinset_cons,
        Finset.sum_insert (by simpa using hv), Nat.add_assoc]
  simpa [forestRootDPValue] using aux (forestRoots f).toList (Finset.nodup_toList _)
    (fun i hi => h i (Finset.mem_toList.mp hi)) 0

private noncomputable def scored (s : Fin n → State) (v : Fin n) : Delivery :=
  ⟨s v, decide (v ∈ t), (topologicalTableAt f v (s v)).getD 0⟩

private theorem forward {s : Fin n → State} (h : ForestRun f t s) (v : Fin n) :
    ∃ m, topologicalTableAt f v (s v) = some m ∧
      (∑ e ∈ (f.children v).toFinset, (scored f t s e.2).cost) ≤ m := by
  apply scoreLe_some_inv
  apply (topologicalTableAt_local_optimum f v (s v)).2.1 _ _ (h.allowed v)
  apply (plan_iff f _ (f.children_nodup v) _ _ _ _).mpr
  refine ⟨fun e => scored f t s e.2, ?_, ?_, rfl, ?_, by simp⟩
  · rintro ⟨a,c⟩ he
    have := f.child_before_parent v a c he
    obtain ⟨m,hm,_⟩ := forward h c
    simp [scored,hm,scoreLe]
  · rintro ⟨a,c⟩ he
    simpa [scored, Delivery.valid,rootState] using h.edge v a c he
  · simpa [scored, Delivery.pin,rootState, apply_ite] using h.flag v
termination_by v.val

theorem fixedOrderSelector_le_rootDP
    (hc : fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0) :
    scoreLe (some t.card) (forestRootDPValue f) := by
  obtain ⟨s,h⟩ := (fixedOrderSelector_iff_run f t).mp hc
  let d := scored f t s
  let r := fun v => (rootTableBest f v).getD 0
  have hr : ∀ v ∈ forestRoots f, rootTableBest f v = some (r v) ∧ (d v).val ≤ r v := by
    intro v hv
    obtain ⟨m,hm,_⟩ := forward f t h v
    have hf := (h.roots v ((mem_forestRoots_iff _ _).mp hv)).2
    have hl : scoreLe (some m) (rootTableBest f v) := by
      rw [← hm]
      unfold rootTableBest
      have he : s v = ((s v).1,true) := Prod.ext rfl hf
      rw [he]
      cases (s v).1
      · exact scoreLe_left _ _
      · exact scoreLe_right _ _
    obtain ⟨k,hk,hkm⟩ := scoreLe_some_inv hl
    simp [r,d,scored,hk,hm,hkm]
  rw [root_sum f r (fun v hv => (hr v hv).1)]
  change t.card ≤ ∑ v ∈ forestRoots f, r v
  apply le_trans _ (Finset.sum_le_sum (s := forestRoots f) (f := fun i => (d i).val)
    (fun i hi => (hr i hi).2))
  have ha := account f d (fun v hv => by
    simp [d,scored,(h.roots v ((mem_forestRoots_iff _ _).mp hv)).1])
  have ht : (Finset.univ.filter fun v => (d v).keep) = t := by ext; simp [d,scored]
  rw [ht] at ha
  have hl : (∑ v, ∑ e ∈ (f.children v).toFinset, (d e.2).cost) ≤ ∑ v, (d v).val := by
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨m,hm,hb⟩ := forward f t h v
    exact hb.trans (by simp [d,scored,hm])
  omega


def Served (v : Fin n) (x : Delivery) (d : Edge n → Delivery) : Prop :=
  rootAllowed (f.pin v) x.st.1 ∧
    ∃ m, x.val ≤ m ∧ Batch f (f.children v) (rootState (f.pin v) x.st.1)
      0 x.st m d

private theorem serve (v : Fin n) (x : Delivery) :
    ∃ d, scoreLe (some x.val) (topologicalTableAt f v x.st) → Served f v x d := by
  by_cases h : scoreLe (some x.val) (topologicalTableAt f v x.st)
  · obtain ⟨m,hm,hxm⟩ := scoreLe_some_inv h
    obtain ⟨b,hb,hp⟩ := (topologicalTableAt_local_optimum f v x.st).2.2 m hm
    obtain ⟨d,hd⟩ := (plan_iff f _ (f.children_nodup v) _ _ _ _).mp hp
    have he : x.st.1 = b := hd.bit
    subst b
    exact ⟨d, fun _ => ⟨hb,m,hxm,hd⟩⟩
  · exact ⟨default,fun hx => (h hx).elim⟩

/-- Route each parent's chosen plan down its unique child edges. -/
private noncomputable def route (r : Fin n → Delivery)
    (next : Fin n → Delivery → Edge n → Delivery) (c : Fin n) : Delivery :=
  match _h : f.parent c with
  | none => r c
  | some (a,v) => next v (route r next v) (a,c)
termination_by n - c.val
decreasing_by
  have := parentStep_index_lt f ⟨a,_h⟩
  omega

private theorem routed (r : Fin n → Delivery)
    (hr : ∀ v, f.parent v = none →
      scoreLe (some (r v).val) (topologicalTableAt f v (r v).st)) :
    ∃ d : Fin n → Delivery, (∀ v, f.parent v = none → d v = r v) ∧
      ∀ v, Served f v (d v) (fun e => d e.2) := by
  choose next hn using serve f
  let d := route f r next
  have root : ∀ v, f.parent v = none → d v = r v := by
    intro v hv
    unfold d
    rw [route]
    split
    · rfl
    · rename_i _ _ heq
      cases hv.symm.trans heq
  have edge : ∀ v, ∀ e ∈ f.children v, d e.2 = next v (d v) e := by
    rintro v ⟨a,c⟩ he
    change route f r next c = _
    rw [route]
    have hp := (f.child_parent _ _ _).mp he
    split
    · rename_i heq
      cases heq.symm.trans hp
    · rename_i b w hw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans hw))
      rfl
  have feasible : ∀ c, scoreLe (some (d c).val) (topologicalTableAt f c (d c).st) := by
    intro c
    induction c using WellFounded.induction (measure (fun i : Fin n => n - i.val)).wf with
    | h c ih =>
      cases hp : f.parent c with
      | none => rw [root c hp]; exact hr _ hp
      | some e =>
        rcases e with ⟨a,v⟩
        have lt := parentStep_index_lt f ⟨a,hp⟩
        obtain ⟨_,m,_,hd⟩ := hn v (d v) (ih v (by change n - v.val < n - c.val; omega))
        have he := (f.child_parent _ _ _).mpr hp
        have eq : d c = next v (d v) (a,c) := edge v _ he
        rw [eq]
        exact hd.feasible _ he
  refine ⟨d, root, ?_⟩
  intro v
  obtain ⟨ha,m,hm,hd⟩ := hn v (d v) (feasible v)
  refine ⟨ha,m,hm,?_,?_,hd.bit,?_,?_⟩
  · intro e he
    rw [edge v e he]
    exact hd.feasible _ he
  · intro e he
    rw [edge v e he]
    exact hd.valid _ he
  · rw [hd.flag]
    apply or_congr_right
    apply exists_congr
    intro e
    exact and_congr_right fun he => by rw [edge v e he]
  · rw [hd.cost]
    congr 1
    exact Finset.sum_congr rfl fun e he => by rw [edge v e (List.mem_toFinset.mp he)]

theorem served_attains {k : ℕ} (hk : forestRootDPValue f = some k)
    (d : Fin n → Delivery)
    (hr : ∀ v, f.parent v = none → (d v).keep = false ∧ (d v).st.2 = true ∧
      rootTableBest f v = some (d v).val)
    (hs : ∀ v, Served f v (d v) (fun e => d e.2)) :
    let t := Finset.univ.filter fun v => (d v).keep
    fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0 ∧ t.card = k := by
  let t := Finset.univ.filter fun v => (d v).keep
  have run : ForestRun f t (fun v => (d v).st) := by
    refine ⟨fun v => (hs v).1, ?_, ?_, ?_⟩
    · intro v hv
      exact ⟨by simp [t,(hr v hv).1], (hr v hv).2.1⟩
    · intro v a c he
      obtain ⟨_,_,_,hb⟩ := hs v
      simpa [t, Delivery.valid, rootState] using hb.valid (a,c) he
    · intro v
      obtain ⟨_,_,_,hb⟩ := hs v
      simpa [t, Delivery.pin,rootState,apply_ite] using hb.flag
  have ha := account f d (fun v hv => (hr v ((mem_forestRoots_iff _ _).mp hv)).1)
  have he := root_sum f (fun v => (d v).val)
    (fun v hv => (hr v ((mem_forestRoots_iff _ _).mp hv)).2.2)
  have hl : (∑ v, (d v).val) ≤ ∑ v, ∑ e ∈ (f.children v).toFinset, (d e.2).cost := by
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨_,m,hm,hb⟩ := hs v
    exact hm.trans (by rw [hb.cost,zero_add])
  have hc := (fixedOrderSelector_iff_run f t).mpr ⟨_,run⟩
  have hu := fixedOrderSelector_le_rootDP f t hc
  rw [hk] at hu
  change t.card ≤ k at hu
  refine ⟨hc,le_antisymm hu ?_⟩
  have hsum := Option.some.inj (hk.symm.trans he)
  change _ = _ + t.card at ha
  change k ≤ t.card
  omega

theorem forestRootDPValue_attained {k : ℕ} (hk : forestRootDPValue f = some k) :
    ∃ t, fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0 ∧ t.card = k := by
  classical
  have init : ∀ v, ∃ x : Delivery, f.parent v = none →
      x.keep = false ∧ x.st.2 = true ∧ rootTableBest f v = some x.val ∧
      scoreLe (some x.val) (topologicalTableAt f v x.st) := by
    intro v
    by_cases hv : f.parent v = none
    · cases he : rootTableBest f v with
      | none =>
        have hn : none ∈ (forestRoots f).toList.map (rootTableBest f) :=
          List.mem_map.mpr ⟨v,Finset.mem_toList.mpr ((mem_forestRoots_iff _ _).mpr hv),he⟩
        have hx : forestRootDPValue f = none := foldl_scoreAdd_none_of_mem_none hn _
        rw [hx] at hk
        contradiction
      | some m =>
        rcases maxScore_some_witness (a := topologicalTableAt f v (false,true))
            (b := topologicalTableAt f v (true,true)) he with h | h
        · exact ⟨⟨(false,true),false,m⟩, fun _ => ⟨rfl,rfl,rfl,by simp [h,scoreLe]⟩⟩
        · exact ⟨⟨(true,true),false,m⟩, fun _ => ⟨rfl,rfl,rfl,by simp [h,scoreLe]⟩⟩
    · exact ⟨default,fun hp => (hv hp).elim⟩
  choose r hr using init
  obtain ⟨d,hd,hs⟩ := routed f r (fun v hv => (hr v hv).2.2.2)
  refine ⟨_,served_attains f hk d ?_ hs⟩
  intro v hv
  rw [hd v hv]
  exact ⟨(hr v hv).1,(hr v hv).2.1,(hr v hv).2.2.1⟩

theorem fixedOrderSelectorDegree_eq_rootDP :
    fixedOrderSelectorDegree f (forestPinAllowedBit f) = forestRootDPValue f := by
  classical
  cases hk : forestRootDPValue f with
  | none =>
    apply (fixedOrderSelectorDegree_none_iff_zero _ _).mpr
    intro t
    by_contra hn
    have h := fixedOrderSelector_le_rootDP f t hn
    rw [hk] at h
    exact h
  | some k =>
    obtain ⟨t,hc,ht⟩ := forestRootDPValue_attained f hk
    rw [fixedOrderSelectorDegree_eq_nonzeroSupport]
    let u := Finset.univ.filter fun t => fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0
    have hu : t ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    change selectorDegree u = _
    rw [selectorDegree, dif_pos (show u.Nonempty from ⟨t,hu⟩)]
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      have h := fixedOrderSelector_le_rootDP f i (Finset.mem_filter.mp hi).2
      rw [hk] at h
      exact h
    · rw [← ht]
      exact Finset.le_sup (f := fun i => i.card) hu


end P06ClauseTreeDP

namespace P06SelectorMobius

open MvPolynomial P06ClauseTreeDP

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem f2_add_self (x : F2) : x + x = 0 := by
  have htwo : (2 : F2) = 0 := by decide
  calc
    x + x = (2 : F2) * x := by ring
    _ = 0 := by rw [htwo]; simp

theorem zeta_insert (f : Finset V → F2) {a : V} {s : Finset V} (ha : a ∉ s) :
    zeta f (insert a s) = zeta f s + zeta (fun t => f (insert a t)) s := by
  simpa [zeta] using Finset.sum_powerset_insert ha f

/-- Möbius inversion on the Boolean lattice in characteristic two. -/
theorem zeta_involutive (s : Finset V) (f : Finset V → F2) : zeta (zeta f) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [zeta]
  | @insert a s ha ih =>
      rw [zeta_insert _ ha]
      have hsum : zeta (fun t => zeta f (insert a t)) s =
          zeta (zeta f) s + zeta (zeta (fun t => f (insert a t))) s := by
        unfold zeta
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        have hat : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
        exact zeta_insert f hat
      rw [hsum, ih f, ih (fun t => f (insert a t))]
      rw [← add_assoc, f2_add_self, zero_add]

def coefficientFn (terms : Finset (Finset V)) (s : Finset V) : F2 :=
  if s ∈ terms then 1 else 0

def cubePoint (active : Finset V) (v : V) : F2 := if v ∈ active then 1 else 0

def polynomial (terms : Finset (Finset V)) : MvPolynomial V F2 :=
  ∑ s ∈ terms, ∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V F2)

theorem eval_squarefree_monomial (active s : Finset V) :
    MvPolynomial.eval (cubePoint active) (∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V F2)) =
      if s ⊆ active then 1 else 0 := by
  by_cases hs : s ⊆ active
  · rw [if_pos hs, map_prod]
    apply Finset.prod_eq_one
    intro v hv
    simp [cubePoint, hs hv]
  · rw [if_neg hs, map_prod]
    obtain ⟨v, hv, hvout⟩ := Finset.not_subset.mp hs
    apply Finset.prod_eq_zero hv
    simp [cubePoint, hvout]

theorem polynomial_eval_eq_zeta (terms : Finset (Finset V)) (active : Finset V) :
    MvPolynomial.eval (cubePoint active) (polynomial terms) = zeta (coefficientFn terms) active := by
  classical
  unfold polynomial zeta
  rw [map_sum]
  simp_rw [eval_squarefree_monomial]
  simp only [coefficientFn]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.mem_powerset, and_comm]

/-- Recover any formal squarefree coefficient from actual 0/1 evaluations of
the ordinary polynomial, with no assumption about selector construction. -/
theorem coefficient_from_cube_evaluations (terms : Finset (Finset V)) (s : Finset V) :
    (∑ active ∈ s.powerset, MvPolynomial.eval (cubePoint active) (polynomial terms)) =
      coefficientFn terms s := by
  simp_rw [polynomial_eval_eq_zeta]
  exact zeta_involutive s (coefficientFn terms)

end
end P06SelectorMobius

namespace P06SelectorTruth
open P06ClauseTreeDP P06SelectorMobius
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Expand independent binary edge choices without enumerating orientations. -/
theorem subset_weight_expansion (active : Finset V) (a b : V → F2) :
    (∑ t ∈ active.powerset, ∏ v, if v ∈ t then b v else a v) =
      ∏ v, (a v + if v ∈ active then b v else 0) := by
  classical
  let f : V → F2 := fun v => if v ∈ active then b v else 0
  have hrestrict :
      (∑ t ∈ active.powerset, (∏ v ∈ t, f v) * ∏ v ∈ Finset.univ \ t, a v) =
      ∑ t ∈ (Finset.univ : Finset V).powerset,
        (∏ v ∈ t, f v) * ∏ v ∈ Finset.univ \ t, a v := by
    apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ active))
    intro t _ ht
    have hn : ¬ t ⊆ active := by simpa [Finset.mem_powerset] using ht
    obtain ⟨v, hv, hnot⟩ := Finset.not_subset.mp hn
    have hzero : (∏ v ∈ t, f v) = 0 := by
      apply Finset.prod_eq_zero hv
      simp [f, hnot]
    simp [hzero]
  calc
    (∑ t ∈ active.powerset, ∏ v, if v ∈ t then b v else a v) =
        ∑ t ∈ active.powerset, (∏ v ∈ t, f v) * ∏ v ∈ Finset.univ \ t, a v := by
      apply Finset.sum_congr rfl
      intro t ht
      have hsub : t ⊆ active := Finset.mem_powerset.mp ht
      rw [Finset.prod_ite]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sdiff_eq_filter]
      congr 1
      apply Finset.prod_congr rfl
      intro v hv
      simp [f, hsub hv]
    _ = ∑ t ∈ (Finset.univ : Finset V).powerset,
        (∏ v ∈ t, f v) * ∏ v ∈ Finset.univ \ t, a v := hrestrict
    _ = ∏ v, (f v + a v) := (Finset.prod_add f a Finset.univ).symm
    _ = ∏ v, (a v + if v ∈ active then b v else 0) := by
      apply Finset.prod_congr rfl
      intro v _
      simp [f, add_comm]

end
end P06SelectorTruth

namespace P06ClauseTreeDP
open P06SelectorMobius P06SelectorTruth

variable {n : ℕ} (f : TopologicalForest n) (rank : Fin n ≃ Fin n) (v : Fin n)

def Covered (active : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ c a p, f.parent c = some (a,p) ∧ edgeHead active c a p = u

private theorem truth_and (P Q : Prop) : truth (P ∧ Q) = truth P * truth Q := by
  by_cases h : P <;> by_cases k : Q <;> simp [truth,h,k]

private theorem truth_all (P : Fin n → Prop) : truth (∀ i, P i) = ∏ i, truth (P i) := by
  by_cases h : ∀ i, P i
  · simp [truth,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [truth,hi])]
    simp [truth,h]

private noncomputable def term (b : Fin n → Bool) (k : Bool) (c : Fin n) : F2 :=
  match f.parent c with
  | none => if k then 0 else 1
  | some (a,p) => if k then truth (b c ≠ b p) else truth (b (selectorHeadVertex a p c) = false)

private theorem legal_weight (allow : Fin n → Bool → Prop) (t : Finset (Fin n))
    (b : Fin n → Bool) :
    truth (SelectorAssignmentLegal f allow t b) = truth (∀ i, allow i (b i)) *
      ∏ c, if c ∈ t then term f b true c else term f b false c := by
  unfold SelectorAssignmentLegal
  rw [truth_and]
  congr 1
  rw [truth_all]
  apply Finset.prod_congr rfl
  intro c _
  unfold term
  cases f.parent c with
  | none => by_cases h : c ∈ t <;> simp [truth,h]
  | some e =>
    rcases e with ⟨a,p⟩
    by_cases h : c ∈ t <;> cases a <;> simp [h,selectorHeadVertex]

private theorem eval_term (active : Finset (Fin n)) (b : Fin n → Bool) (c : Fin n) :
    term f b false c + (if c ∈ active then term f b true c else 0) =
      truth (∀ a p, f.parent c = some (a,p) → b (edgeHead active c a p) = false) := by
  unfold term
  cases f.parent c with
  | none => simp [truth]
  | some e =>
    rcases e with ⟨a,p⟩
    by_cases h : c ∈ active
    · cases a <;> cases hc : b c <;> cases hp : b p <;>
        simp [truth,edgeHead,selectorHeadVertex,h,hc,hp] <;> decide
    · simp [edgeHead,h]

/-- Evaluation of the coefficient expansion equals the parity of allowed
subsets of the uncovered vertices, for any forest and any local restrictions. -/
theorem fixedOrderSelector_truth (allow : Fin n → Bool → Prop) (active : Finset (Fin n)) :
    zeta (fixedOrderSelector f allow) active =
      ∑ b : Fin n → Bool, truth (∀ i, allow i (b i) ∧ (Covered f active i → b i = false)) := by
  classical
  have coef : ∀ t, fixedOrderSelector f allow t =
      ∑ b, truth (SelectorAssignmentLegal f allow t b) := by
    intro t
    rw [fixedOrderSelector_coeff_card]
    simp [selectorWitnesses,truth]
  unfold zeta
  simp_rw [coef,legal_weight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum,subset_weight_expansion]
  simp_rw [eval_term]
  rw [← truth_all,← truth_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨ha,hb⟩ i
    refine ⟨ha i,?_⟩
    rintro ⟨c,a,p,hp,rfl⟩
    exact hb c a p hp
  · intro h
    exact ⟨fun i => (h i).1, fun c a p hp => (h _).2 ⟨c,a,p,hp,rfl⟩⟩

private theorem destination_iff (u : Fin n) : destination f v u = true ↔
    (∃ a, f.parent u = some (a,v)) ∨ (∃ a, f.parent v = some (a,u)) := by
  unfold destination
  rcases f.parent u with _ | ⟨a,p⟩ <;> rcases f.parent v with _ | ⟨b,q⟩ <;> simp

private theorem queryParent (c p : Fin n) (a : Bool) :
    (queryForest f rank v).parent c = some (a,p) ↔
    f.parent c = some (a,p) ∧ c ≠ v ∧ p ≠ v := by
  simp [queryForest,Option.filter_eq_some_iff]

theorem queryCovered_iff (active : Finset (Fin n)) (u : Fin n) :
    queryCovered f v active u ↔ destination f v u = true ∨ Covered (queryForest f rank v) active u := by
  rw [destination_iff]
  constructor
  · rintro ⟨c,a,p,hp,rfl⟩
    unfold queryHead
    split
    next h => subst c; exact .inl (.inr ⟨a,hp⟩)
    next hc =>
      split
      next h => subst p; exact .inl (.inl ⟨a,hp⟩)
      next h => exact .inr ⟨c,a,p,(queryParent f rank v c p a).mpr ⟨hp,hc,h⟩,rfl⟩
  · rintro ((⟨a,hp⟩ | ⟨a,hp⟩) | ⟨c,a,p,hp,rfl⟩)
    · have h := parentStep_index_lt f ⟨a,hp⟩
      exact ⟨u,a,v,hp,by simp [queryHead,show u ≠ v by omega]⟩
    · exact ⟨v,a,u,hp,by simp [queryHead]⟩
    · obtain ⟨hp,hc,hn⟩ := (queryParent f rank v c p a).mp hp
      exact ⟨c,a,p,hp,by simp [queryHead,hc,hn]⟩

theorem query_uncovered (active : Finset (Fin n)) : ¬ queryCovered f v active v := by
  rintro ⟨c,a,p,hp,he⟩
  have h := parentStep_index_lt f ⟨a,hp⟩
  unfold queryHead edgeHead selectorHeadVertex at he
  split_ifs at he <;> omega

private theorem vertex_factor (active : Finset (Fin n)) (u : Fin n) :
    (∑ b : Bool, truth (forestPinAllowedBit (queryForest f rank v) u b ∧
      (Covered (queryForest f rank v) active u → b = false))) =
    truth (rank u < rank v → queryCovered f v active u) := by
  classical
  rw [queryCovered_iff f rank v active u]
  have expand : ∀ b, forestPinAllowedBit (queryForest f rank v) u b ↔
      rootAllowed (queryPin f rank v u) b := by
    intro b
    exact ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩
  simp only [Fintype.sum_bool,expand]
  by_cases hu : u = v
  · subst u
    have h := query_uncovered f v active
    rw [queryCovered_iff f rank v active v] at h
    simp [queryPin,rootAllowed,truth,(not_or.mp h).2]
  have ne := rank.injective.ne hu
  rcases lt_or_gt_of_ne ne with h | h
  · have hn := not_lt_of_ge h.le
    cases hd : destination f v u <;> by_cases hc : Covered (queryForest f rank v) active u <;>
      simp [truth,queryPin,rootAllowed,hd,hc,hu,h,hn]
    decide
  · have hn := not_lt_of_ge h.le
    simp [truth,queryPin,rootAllowed,hu,h,hn]

theorem queryForest_truth (active : Finset (Fin n)) :
    zeta (fixedOrderSelector (queryForest f rank v)
      (forestPinAllowedBit (queryForest f rank v))) active =
        truth (selected f rank v active) := by
  rw [fixedOrderSelector_truth]
  let g := queryForest f rank v
  let w := fun u b => truth (forestPinAllowedBit g u b ∧ (Covered g active u → b = false))
  simp_rw [truth_all]
  change (∑ b : Fin n → Bool, ∏ u, w u (b u)) = _
  rw [← Fintype.prod_sum w]
  unfold w g
  simp_rw [vertex_factor]
  rw [← truth_all,selected,and_iff_right (query_uncovered f v active)]

theorem orderedQueryPolynomial_coeff (t : Finset (Fin n)) :
    orderedQueryPolynomial f rank v t =
      fixedOrderSelector (queryForest f rank v)
        (forestPinAllowedBit (queryForest f rank v)) t := by
  unfold orderedQueryPolynomial
  simp_rw [← queryForest_truth f rank v]
  exact zeta_involutive _ _

theorem orderedQueryDegree_eq_rootDP :
    orderedQueryDegree f rank v = forestRootDPValue (queryForest f rank v) := by
  unfold orderedQueryDegree
  simp_rw [orderedQueryPolynomial_coeff]
  exact fixedOrderSelectorDegree_eq_rootDP _

end P06ClauseTreeDP

namespace P06ClauseTreeDP.Trace

variable {n : ℕ} (f : TopologicalForest n)

@[simp] theorem freeze_eq (g : Table) : freeze g = g := by
  funext s
  rcases state_cases s with rfl | rfl | rfl | rfl <;> rfl

private theorem fold_eq (es : List (Edge n)) (m : Cache n)
    (h : ∀ e ∈ es, m[e.2.val] = topologicalTableAt f e.2) (p : Table) :
    es.foldl (combine m) p = foldNodeChildren
      (es.map fun e => (e.1,topologicalTableAt f e.2)) p := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp [combine,h e (by simp),foldNodeChildren]

private theorem fill_correct (vs : List (Fin n)) (ho : vs.Pairwise (· < ·))
    (m : Cache n) (hm : ∀ v ∉ vs, m[v.val] = topologicalTableAt f v) :
    ∀ v : Fin n, (vs.foldl (fill f) m)[v.val] = topologicalTableAt f v := by
  induction vs generalizing m with
  | nil => exact fun v => hm v (by simp)
  | cons v vs ih =>
    obtain ⟨hv,ho⟩ := List.pairwise_cons.mp ho
    rw [List.foldl_cons]
    apply ih ho
    intro u hu
    by_cases h : v = u
    · subst u
      unfold fill
      rw [Vector.getElem_set_self,topologicalTableAt_children]
      apply fold_eq
      rintro ⟨a,c⟩ he
      apply hm
      have lt := f.child_before_parent v a c he
      intro hc
      rcases List.mem_cons.mp hc with eq | hc
      · exact (show c ≠ v by omega) eq
      · have := hv c hc; omega
    · unfold fill
      rw [Vector.getElem_set_ne _ _ (by omega)]
      exact hm u (by simp [hu,Ne.symm h])

@[simp] theorem tables_eq (v : Fin n) : (tables f)[v.val] = topologicalTableAt f v :=
  fill_correct f _ (List.pairwise_lt_finRange n) _ (fun i hi => (hi (List.mem_finRange i)).elim) v

private theorem pick_spec (a : Bool) (p c : Table) (q : State) (m : ℕ)
    (h : mergeTable a p c q = some m) :
    let r := pick a p c q
    ∃ b, p r.1 = some b ∧ c r.2.st = some r.2.val ∧
      edgeApply a r.2.keep r.1 r.2.st = some q ∧ m = b + r.2.cost := by
  unfold mergeTable at h
  obtain ⟨x,y,b,d,k,hx,hy,he,hm⟩ := mergeEntry_witness_exact _ _ _ _ _ h
  have hi : (x,y,k) ∈ trials := by
    apply List.mem_flatMap.mpr
    refine ⟨x,states_complete _,List.mem_flatMap.mpr ⟨y,states_complete _,?_⟩⟩
    cases k <;> simp
  have ht : matchesStep a p c q (x,y,k) = true := by
    simp [matchesStep,hx,hy,he,h,hm]
  unfold pick
  cases hf : trials.find? (matchesStep a p c q) with
  | none => exact ((List.find?_eq_none.mp hf _ hi) ht).elim
  | some i =>
    have hs := List.find?_some hf
    cases hl : p i.1 <;> cases hr : c i.2.1 <;> simp [matchesStep,h,hl,hr] at hs
    simp [hl,hr,hs.1,Delivery.cost,← Nat.add_assoc,hs.2]

private theorem unchanged (m : Cache n) (es : List (Edge n)) (p : Table) (q : State)
    (out : Output n) (v : Fin n) (hv : ∀ e ∈ es, e.2 ≠ v) :
    (recover m es p q out).2[v.val] = out[v.val] := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    have h := hv e (by simp)
    rw [recover,Vector.getElem_set_ne _ _ (by omega)]
    exact ih _ (fun i hi => hv _ (List.mem_cons_of_mem _ hi))

private theorem remap (es : List (Edge n)) {p q : State} {a b : ℕ} {d d' : Edge n → Delivery}
    (h : Batch f es p a q b d) (he : ∀ i ∈ es, d' i = d i) : Batch f es p a q b d' := by
  refine ⟨fun i hi => by rw [he i hi]; exact h.feasible _ hi,
    fun i hi => by rw [he i hi]; exact h.valid _ hi,h.bit,?_,?_⟩
  · rw [h.flag]
    apply or_congr_right
    apply exists_congr
    intro i
    exact and_congr_right fun hi => by rw [he i hi]
  · rw [h.cost]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [he i (List.mem_toFinset.mp hi)]

private theorem recover_spec (es : List (Edge n)) (hn : (es.map Prod.snd).Nodup)
    (p : Table) (q : State) (out : Output n) (m : ℕ)
    (h : es.foldl (combine (tables f)) p q = some m) :
    let r := recover (tables f) es p q out
    ∃ b, p r.1 = some b ∧ Batch f es r.1 b q m (fun i => r.2[i.2.val]) := by
  induction es generalizing p with
  | nil => exact ⟨m,h,by simp,by simp,rfl,by simp [recover],by simp⟩
  | cons e es ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    let mid := recover (tables f) es (combine (tables f) p e) q out
    let x := pick e.1 p (tables f)[e.2.val] mid.1
    obtain ⟨b,hb,ht⟩ := ih hn (combine (tables f) p e) h
    change combine (tables f) p e mid.1 = some b at hb
    rw [combine,freeze_eq] at hb
    obtain ⟨a,ha,hc,he,hm⟩ := pick_spec _ _ _ _ _ hb
    let d := fun i : Edge n => (mid.2.set e.2.val x.2)[i.2.val]
    have de : d e = x.2 := Vector.getElem_set_self _
    have ne : ∀ i ∈ es, e.2 ≠ i.2 := fun i hi eq => hne (List.mem_map.mpr ⟨i,hi,eq.symm⟩)
    have ht' : Batch f es mid.1 b q m d := remap f es ht fun i hi => by
      have := ne i hi
      exact Vector.getElem_set_ne _ _ (by omega)
    have hnot : e ∉ es.toFinset := by
      simp only [List.mem_toFinset]; exact fun hi => ne e hi rfl
    obtain ⟨hv,hmid⟩ := (edge_spec x.2 e.1 x.1 mid.1).mp he
    change ∃ a, p x.1 = some a ∧ Batch f (e::es) x.1 a q m d
    refine ⟨a,ha,?_,?_,ht'.bit.trans (by rw [hmid]),?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [de,← tables_eq]
        change (tables f)[i.2.val] x.2.st = some x.2.val at hc
        simp [hc,scoreLe]
      · exact ht'.feasible _ hi
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [de]; exact hv
      · have := ht'.valid _ hi
        rw [hmid] at this
        exact this
    · rw [ht'.flag,hmid]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,de,Bool.or_eq_true,or_assoc]
    · rw [ht'.cost, List.toFinset_cons,Finset.sum_insert hnot,de,← Nat.add_assoc]
      change b = a + x.2.cost at hm
      rw [hm]

private theorem visit_away (m : Cache n) (out : Output n) (v c : Fin n)
    (h : ¬ parentStep f c v) : (visit f m out v)[c.val] = out[c.val] := by
  apply unchanged
  rintro ⟨a,i⟩ hi (rfl : i = c)
  exact h ⟨a,(f.child_parent _ _ _).mp hi⟩

private theorem stable (vs : List (Fin n)) (out : Output n) (c : Fin n)
    (h : ∀ v ∈ vs, ¬ parentStep f c v) :
    (vs.foldl (visit f (tables f)) out)[c.val] = out[c.val] := by
  induction vs generalizing out with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons,ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    exact visit_away _ _ _ _ _ (h v (by simp))

private theorem local_spec (v : Fin n) (out : Output n)
    (h : scoreLe (some out[v.val].val) (topologicalTableAt f v out[v.val].st)) :
    Served f v out[v.val] (fun i => (visit f (tables f) out v)[i.2.val]) := by
  obtain ⟨m,hm,hle⟩ := scoreLe_some_inv h
  have hn : ((f.children v).map Prod.snd).Nodup := by
    apply (f.children_nodup v).map_on
    rintro ⟨a,c⟩ ha ⟨b,i⟩ hb (rfl : c = i)
    have h₁ := (f.child_parent _ _ _).mp ha
    have h₂ := (f.child_parent _ _ _).mp hb
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))
    rfl
  have ht : (f.children v).foldl (combine (tables f)) (initializeRoot (f.pin v))
      out[v.val].st = some m := by
    rw [fold_eq f _ _ (fun i _ => tables_eq f _)]
    rw [topologicalTableAt_children] at hm
    exact hm
  obtain ⟨a,ha,hb⟩ := recover_spec f _ hn _ _ out m ht
  obtain ⟨b,hallow,he,rfl⟩ := initializeRoot_some_inv _ _ _ ha
  have hbit : out[v.val].st.1 = b := hb.bit.trans (by rw [he]; rfl)
  exact ⟨hbit.symm ▸ hallow,m,hle,by rw [hbit,← he]; exact hb⟩

private theorem visits_spec (vs : List (Fin n)) (ho : vs.Pairwise (· > ·))
    (out : Output n) :
    let d := vs.foldl (visit f (tables f)) out
    ∀ v ∈ vs, scoreLe (some d[v.val].val) (topologicalTableAt f v d[v.val].st) →
      Served f v d[v.val] (fun i => d[i.2.val]) := by
  induction vs generalizing out with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv,ho⟩ := List.pairwise_cons.mp ho
    rw [List.foldl_cons]
    let y := visit f (tables f) out v
    let d := vs.foldl (visit f (tables f)) y
    intro _ a ha h
    rcases List.mem_cons.mp ha with eq | ha
    · subst v
      have hd : d[a.val] = out[a.val] := by
        refine (stable f vs y a ?_).trans (visit_away _ _ _ _ _ ?_)
        · intro u hu hs
          have := hv u hu
          have := parentStep_index_lt f hs
          omega
        · intro hs
          have := parentStep_index_lt f hs
          omega
      change scoreLe (some d[a.val].val) (topologicalTableAt f a d[a.val].st) at h
      change Served f a d[a.val] (fun i => d[i.2.val])
      rw [hd] at h ⊢
      obtain ⟨ha,m,hm,hb⟩ := local_spec f a out h
      refine ⟨ha,m,hm,remap f _ hb ?_⟩
      rintro ⟨k,c⟩ hc
      apply stable
      intro u hu hs
      have he := parentStep_deterministic f
        (show parentStep f c a from ⟨k,(f.child_parent _ _ _).mp hc⟩) hs
      have := hv u hu
      omega
    · exact ih ho y a ha h

private theorem root_descend (v : Fin n) (hv : f.parent v = none) :
    (descend f (tables f))[v.val] = rootChoice (topologicalTableAt f v) := by
  unfold descend
  rw [stable f _ _ _ (fun u _ => by simp [parentStep,hv])]
  simp

private theorem root_feasible {k : ℕ} (hk : forestRootDPValue f = some k)
    (v : Fin n) (hv : f.parent v = none) :
    let x := (descend f (tables f))[v.val]
    x.keep = false ∧ x.st.2 = true ∧ rootTableBest f v = some x.val ∧
      scoreLe (some x.val) (topologicalTableAt f v x.st) := by
  rw [root_descend f v hv]
  cases he : rootTableBest f v with
  | none =>
    have hn : none ∈ (forestRoots f).toList.map (rootTableBest f) :=
      List.mem_map.mpr ⟨v,Finset.mem_toList.mpr ((mem_forestRoots_iff _ _).mpr hv),he⟩
    obtain ⟨l,r,hr⟩ := List.append_of_mem hn
    unfold forestRootDPValue at hk
    rw [hr,List.foldl_append,List.foldl_cons] at hk
    have hx : ∀ s, r.foldl scoreAdd (scoreAdd s none) = none := by
      intro s
      have hz : r.foldl scoreAdd none = none := by
        clear hk hr
        induction r with
        | nil => rfl
        | cons x xs ih => exact ih
      cases s <;> exact hz
    rw [hx] at hk
    contradiction
  | some m =>
    unfold rootTableBest at he
    simp only [rootChoice,he,Option.getD_some]
    by_cases hx : topologicalTableAt f v (false,true) = some m
    · simp [hx,scoreLe]
    · have hy := (maxScore_some_witness he).resolve_left hx
      simp [hx,hy,scoreLe]

theorem descend_correct {k : ℕ} (hk : forestRootDPValue f = some k) :
    let t := support (descend f (tables f))
    fixedOrderSelector f (forestPinAllowedBit f) t ≠ 0 ∧ t.card = k := by
  let d := descend f (tables f)
  apply served_attains f hk (fun v => d[v.val])
  · intro v hv
    have h := root_feasible f hk v hv
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro v
    apply visits_spec f (List.finRange n).reverse
      (List.pairwise_reverse.mpr (List.pairwise_lt_finRange _)) _ v (by simp)
    change scoreLe (some d[v.val].val) (topologicalTableAt f v d[v.val].st)
    induction v using WellFounded.induction (measure (fun i : Fin n => n - i.val)).wf with
    | h c ih =>
      cases hp : f.parent c with
      | none => exact (root_feasible f hk c hp).2.2.2
      | some e =>
        rcases e with ⟨a,v⟩
        have lt := parentStep_index_lt f ⟨a,hp⟩
        have hh := ih v (by change n - v.val < n - c.val; omega)
        have hs : Served f v d[v.val] (fun i => d[i.2.val]) :=
          visits_spec f (List.finRange n).reverse
            (List.pairwise_reverse.mpr (List.pairwise_lt_finRange _)) _ v (by simp) hh
        obtain ⟨_,_,_,hb⟩ := hs
        exact hb.feasible (a,c) ((f.child_parent _ _ _).mpr hp)


private theorem fold_roots (xs : List (Fin n)) (hn : xs.Nodup) :
    (xs.map (rootTableBest f)).foldl scoreAdd (some 0) =
      if ∀ v ∈ xs.toFinset, rootTableBest f v ≠ none then
        some (∑ v ∈ xs.toFinset, (rootTableBest f v).getD 0) else none := by
  have zero : ∀ ys : List Score, ys.foldl scoreAdd none = none := by
    intro ys
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  -- Keep the score default fixed while varying the initial accumulator.
  suffices ∀ b, (xs.map (rootTableBest f)).foldl scoreAdd (some b) =
      if ∀ v ∈ xs.toFinset, rootTableBest f v ≠ none then
        some (b + ∑ v ∈ xs.toFinset, (rootTableBest f v).getD 0) else none by
    simpa using this 0
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp hn
    intro b
    rw [List.map_cons,List.foldl_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hv)]
    cases he : rootTableBest f v with
    | none => simp [scoreAdd,zero,he]
    | some k => simp [scoreAdd,ih hn,he,Nat.add_assoc]

theorem best_eq : best f (tables f) = forestRootDPValue f := by
  let xs := (List.finRange n).filter fun v => (f.parent v).isNone
  have hx : xs.toFinset = forestRoots f := by
    ext v
    simp [xs,mem_forestRoots_iff]
  have he : best f (tables f) = (xs.map (rootTableBest f)).foldl scoreAdd (some 0) := by
    simp [best,xs]
    rfl
  rw [he,forestRootDPValue,fold_roots f xs ((List.nodup_finRange _).filter _),
    fold_roots f _ (Finset.nodup_toList _),hx,Finset.toList_toFinset]

variable (rank : Fin n ≃ Fin n) (v : Fin n)

theorem query_degree : (query f rank v).map Prod.fst = orderedQueryDegree f rank v := by
  rw [orderedQueryDegree_eq_rootDP]
  unfold query solve
  simp [best_eq,Function.comp_def]

theorem query_support {k : ℕ} {t : Finset (Fin n)} (h : query f rank v = some (k,t)) :
    orderedQueryPolynomial f rank v t = 1 ∧ t.card = k ∧ orderedQueryDegree f rank v = some k := by
  have he := query_degree f rank v
  rw [h] at he
  let g := queryForest f rank v
  have hg : forestRootDPValue g = some k := (orderedQueryDegree_eq_rootDP f rank v).symm.trans he.symm
  change (best g (tables g)).map (fun k => (k,support (descend g (tables g)))) = some (k,t) at h
  rw [best_eq,hg,Option.map_some] at h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hs := descend_correct g hg
  rw [orderedQueryPolynomial_coeff,← fixedOrderSelector_nonzero_iff_one]
  exact ⟨hs.1,hs.2,he.symm⟩


private theorem sweep_spec {α β : Type} (step : α → β → Meter α)
    (act : α → β → α) (charge : β → ℕ)
    (h : ∀ a x, step a x = ⟨act a x,charge x⟩) (xs : List β) (a : α) :
    sweep step xs a = ⟨xs.foldl act a,(xs.map charge).sum⟩ := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [sweep,h,ih]

private theorem measuredRecover_eq (m : Cache n) (es : List (Edge n)) (p : Table)
    (q : State) (out : Output n) :
    measuredRecover m es p q out = ⟨recover m es p q out,36 * es.length⟩ := by
  induction es generalizing p with
  | nil => simp [measuredRecover,recover]
  | cons e es ih =>
    have hl : trials.length = 32 := by decide
    simp [measuredRecover,recover,ih,hl,Nat.mul_add]

def charge (k : ℕ) (u : Fin n) :=
  8 + (f.children u).length + k * ((queryForest f rank v).children u).length

private theorem forwardStep_eq (m : Cache n) (u : Fin n) :
    forwardStep f rank v m u = ⟨fill (queryForest f rank v) m u,charge f rank v 3 u⟩ := by
  unfold forwardStep
  dsimp only
  rw [sweep_spec _ (combine m) (fun _ => 3) (fun _ _ => rfl)]
  simp [fill,charge,Nat.mul_comm]

private theorem reverseStep_eq (m : Cache n) (d : Output n) (u : Fin n) :
    reverseStep f rank v m d u = ⟨visit (queryForest f rank v) m d u,charge f rank v 36 u⟩ := by
  simp [reverseStep,visit,measuredRecover_eq,charge]

private theorem edge_count :
    (∑ u, (f.children u).length) ≤ n := by
  have h := account f (fun _ => ⟨(false,false),false,1⟩) (fun _ _ => rfl)
  have hc : ∀ v, (f.children v).toFinset.card = (f.children v).length :=
    fun v => List.toFinset_card_of_nodup (f.children_nodup v)
  simp [Delivery.cost,edgeBonus,hc] at h
  omega

private theorem charge_bound (k : ℕ) :
    ((List.finRange n).map (charge f rank v k)).sum ≤ (9+k) * n := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  have hu : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [hu]
  unfold charge
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have h := edge_count f
  have h' := Nat.mul_le_mul_left k (edge_count (queryForest f rank v))
  rw [Nat.add_mul]
  omega

theorem measured_spec :
    (measured f rank v).value = query f rank v ∧ (measured f rank v).work ≤ 85*n := by
  unfold measured
  dsimp only
  rw [sweep_spec _ _ _ (forwardStep_eq f rank v)]
  dsimp only
  rw [sweep_spec _ _ _ (reverseStep_eq f rank v _)]
  constructor
  · rfl
  · simp only [List.map_reverse,List.sum_reverse]
    have := charge_bound f rank v 3
    have := charge_bound f rank v 36
    omega

theorem allQueries_spec :
    (allQueries f rank).value = (List.finRange n).map (query f rank) ∧
      (allQueries f rank).work ≤ 85*n*n := by
  simp only [allQueries,List.map_map,Function.comp_def]
  constructor
  · exact List.map_congr_left fun u _ => (measured_spec f rank u).1
  · rw [← List.sum_toFinset _ (List.nodup_finRange _)]
    apply le_trans (Finset.sum_le_sum (fun u _ => (measured_spec f rank u).2))
    simp [Nat.mul_comm]


end P06ClauseTreeDP.Trace

open P06ClauseTreeDP.Trace

theorem solution : FixedOrderSelectorStatement := by
  intro n f rank
  refine ⟨?_, allQueries_spec f rank⟩
  intro v
  exact ⟨query_degree f rank v, fun h => query_support f rank v h, measured_spec f rank v⟩

#print axioms query_degree
#print axioms query_support
#print axioms measured_spec
#print axioms allQueries_spec
#print axioms solution
