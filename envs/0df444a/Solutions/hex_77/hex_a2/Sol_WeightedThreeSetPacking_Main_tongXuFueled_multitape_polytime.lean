-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.tongXuFueled_multitape_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:22:46.566481+00:00
-- url     : https://prove2.me/submissions/a42ab7bc-1e51-45a7-b215-c734c1bcf0ce

import Definitions.hex_a2.hex_0c.Def_WeightedThreeSetPacking_Main_AlgorithmFueled
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership

-- ===== Solutions.PT.Impl =====

/-!
# A list/rational implementation of `tongXuAlgorithmFueled`

Every object of the specification is represented by data that Complexitylib can encode:

* a set of ground elements `Finset ℕ` by a list of naturals (canonical: strictly increasing);
* a rational weight by a pair `(numerator, denominator) : ℕ × ℕ` (never reduced);
* a weighted set by `WS := List ℕ × Q`;
* a family `Finset (Finset ℕ)` together with its weight function by a list of weighted sets.

Every function below is total and makes sense on arbitrary data; it agrees with the
specification on data coming from a valid `Input`.
-/

namespace WeightedThreeSetPacking.Main.Impl

/-! ## Rationals as unreduced pairs -/

abbrev Q := ℕ × ℕ

def qzero : Q := (0, 1)
def qadd (x y : Q) : Q := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
def qmul (x y : Q) : Q := (x.1 * y.1, x.2 * y.2)
/-- Truncated difference (exact when `y ≤ x`). -/
def qsub (x y : Q) : Q := (x.1 * y.2 - y.1 * x.2, x.2 * y.2)
def qlt (x y : Q) : Bool := decide (x.1 * y.2 < y.1 * x.2)
def qeq (x y : Q) : Bool := decide (x.1 * y.2 = y.1 * x.2)
/-- The real value of a pair. -/
noncomputable def qval (x : Q) : ℝ := (x.1 : ℝ) / x.2

/-! ## Generic list tools -/

section Tools
variable {α : Type} [DecidableEq α]

/-- The first `le`-minimal element of `a :: l` (strictly smaller elements replace the current
minimum). -/
def minBy (le : α → α → Bool) (a : α) (l : List α) : α :=
  l.foldl (fun m x => if le m x then m else x) a

/-- One selection step: move the first minimal remaining element to the output. -/
def selStep (le : α → α → Bool) : List α × List α → List α × List α
  | ([], acc) => ([], acc)
  | (a :: r, acc) =>
    let m := minBy le a r
    ((a :: r).filter (fun x => !decide (x = m)), acc ++ [m])

/-- Selection sort (agrees with `List.mergeSort` on duplicate-free lists and linear orders). -/
def selSort (le : α → α → Bool) (l : List α) : List α :=
  ((selStep le)^[l.length] (l, [])).2

/-- The element of the list minimising `key`, the first one among ties. -/
def argminBy (key : α → ℕ) (l : List α) : Option α :=
  l.foldl (fun best x => match best with
    | none => some x
    | some b => if key x < key b then some x else some b) none

/-- One enumeration step: every partial choice either stops or picks one later element. -/
def subStep [Inhabited α] (st : List (List α × List α)) : List (List α × List α) :=
  st.flatMap (fun p => (p.1, []) ::
    (List.range p.2.length).map (fun i => ((p.2.drop i).headD default :: p.1, p.2.drop (i + 1))))

/-- All sublists (in reversed order) of length at most `k`, each exactly once. -/
def subsetsUpTo [Inhabited α] (k : ℕ) (l : List α) : List (List α) :=
  ((subStep (α := α))^[k] [([], l)]).map Prod.fst

/-- Duplicate removal keeping first occurrences. -/
def dedupL (l : List α) : List α := l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

end Tools

/-! ## Mathlib encodings -/

/-- One step of `Encodable.encode` on `List ℕ`, consuming the reversed list. -/
def encStep : List ℕ × ℕ → List ℕ × ℕ
  | ([], acc) => ([], acc)
  | (a :: r, acc) => (r, Nat.succ (Nat.pair a acc))

/-- `Encodable.encode l` for lists of length at most `k`. -/
def encCap (k : ℕ) (l : List ℕ) : ℕ := (encStep^[k] (l.reverse, 0)).2

/-- `Encodable.encode s.toFinset` for duplicate-free `s` with at most nine elements. -/
def encSet (s : List ℕ) : ℕ := encCap 9 (selSort (fun a b => decide (a ≤ b)) s)

/-- `Encodable.encode` of the family of the sets of `L` (distinct sets, at most `k` of them,
each duplicate-free with at most nine elements). -/
def encFam (k : ℕ) (L : List (List ℕ)) : ℕ :=
  encCap k (selSort (fun a b => decide (a ≤ b)) (L.map encSet))

/-! ## Weighted families -/

abbrev WS := List ℕ × Q

/-- The canonical (increasing) list of a duplicate-free list of naturals. -/
def canon (l : List ℕ) : List ℕ := selSort (fun a b => decide (a ≤ b)) l

def ldisj (s t : List ℕ) : Bool := s.all (fun x => !decide (x ∈ t))

/-- Total weight. -/
def hw (P : List WS) : Q := P.foldl (fun acc p => qadd acc p.2) qzero

/-- Total squared weight. -/
def hw2 (P : List WS) : Q := P.foldl (fun acc p => qadd acc (qmul p.2 p.2)) qzero

/-- Pairwise disjointness of the sets of a duplicate-free list. -/
def pdisj (X : List WS) : Bool :=
  X.all (fun a => X.all (fun b => decide (a = b) || ldisj a.1 b.1))

/-- `hyperNeighbors X P`: members of `P` in `X` or meeting a member of `X`. -/
def neighL (X P : List WS) : List WS :=
  P.filter (fun f => decide (f ∈ X) || X.any (fun h => !ldisj f.1 h.1))

/-! ## Greedy -/

/-- The greedy order: larger weight first, then smaller encoding. -/
def greedyLe (a b : WS) : Bool :=
  qlt b.2 a.2 || (qeq b.2 a.2 && decide (encSet a.1 ≤ encSet b.1))

def greedyStepL (M : List WS) (e : WS) : List WS :=
  if M.all (fun f => ldisj e.1 f.1) then e :: M else M

def hyperGreedyL (E : List WS) : List WS := (selSort greedyLe E).foldl greedyStepL []

/-! ## Square-improving local search (`squareSearch`, `hyperSearch`) -/

def improving (P X : List WS) : Bool := pdisj X && qlt (hw2 (neighL X P)) (hw2 X)

/-- One round of the local search with exchange bound `k` on family `E`. -/
def searchStep (k : ℕ) (E P : List WS) : List WS :=
  match argminBy (fun X => encFam k (X.map Prod.fst))
      ((subsetsUpTo k (E.filter fun e => !decide (e ∈ P))).filter (improving P)) with
  | none => P
  | some X => (P.filter fun f => !decide (f ∈ neighL X P)) ++ X

def searchL (k fuel : ℕ) (E P : List WS) : List WS := (searchStep k E)^[fuel] P

/-! ## Phase II: compatible repairs -/

/-- Repair candidates: independent sets of one to three non-members of `A`
with positive gain. -/
def repairCandsL (E A : List WS) : List (List WS) :=
  (subsetsUpTo 3 (E.filter fun e => !decide (e ∈ A))).filter fun X =>
    !X.isEmpty && pdisj X && qlt (hw (neighL X A)) (hw X)

/-- The union of the sets of a candidate, as an increasing list. -/
def groundUnionL (X : List WS) : List ℕ := canon (X.flatMap Prod.fst)

/-- `gain X < gain Y` for candidates against `A`. -/
def gainLt (A X Y : List WS) : Bool :=
  qlt (qadd (hw X) (hw (neighL Y A))) (qadd (hw Y) (hw (neighL X A)))

/-- The gain of a candidate (exact when positive). -/
def gainQ (A X : List WS) : Q := qsub (hw X) (hw (neighL X A))

/-- `representative`: among the candidates with union `U`, in increasing encoding order,
the first one of maximum gain. -/
def representativeL (E A : List WS) (U : List ℕ) : List WS :=
  (selSort (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst)))
      ((repairCandsL E A).filter fun X => decide (groundUnionL X = U))).foldl
    (fun best X => if gainLt A best X then X else best) []

/-- The auxiliary rank-nine family with its weights. -/
def auxL (E A : List WS) : List WS :=
  (dedupL ((repairCandsL E A).map groundUnionL)).map fun U => (U, gainQ A (representativeL E A U))

/-- `scaledBermanFueled` on a weighted family. -/
def scaledBermanL (E : List WS) : List WS :=
  if E.isEmpty then [] else
  let W := hw (hyperGreedyL E)
  let scaled : WS → ℕ := fun F => (11 * E.length * F.2.1 * W.2) / (W.1 * F.2.2)
  let surviving := (E.filter fun F => decide (0 < scaled F)).map fun F => (F.1, ((scaled F, 1) : Q))
  searchL 9 (121 * E.length ^ 3 + 1) surviving (hyperGreedyL surviving)

/-- `repairedPackingFueled` (as a list of members of `E`). -/
def repairedL (E A : List WS) : List WS :=
  let sel := (scaledBermanL (auxL E A)).map fun U => representativeL E A U.1
  (A.filter fun a => !decide (a ∈ sel.flatMap fun X => neighL X A)) ++ sel.flatMap id

/-- `twoPhaseCoreFueled fuel`. -/
def coreL (fuel : ℕ) (E : List WS) : List WS :=
  repairedL E (searchL (3 * s₀) fuel E (hyperGreedyL E))

/-! ## Algorithm 2 -/

/-- `wrapperCandidateFueled`, as a list of members of `E` (original weights). -/
def candL (E : List WS) (F : WS) : List WS :=
  let SF := E.filter fun H => ldisj H.1 F.1
  if SF.isEmpty then [F] else
  let n := E.length
  let W0 := hw (hyperGreedyL SF)
  let wbar : WS → ℕ := fun H => (2500 * n ^ 2 * H.2.1 * W0.2) / (1727 * W0.1 * H.2.2)
  let SF' := (SF.filter fun H => decide (0 < wbar H)).map fun H => (H.1, ((wbar H, 1) : Q))
  let core := (coreL (3 * n ^ 5 + 1) SF').map Prod.fst
  E.filter fun H => decide (H.1 = F.1) || decide (H.1 ∈ core)

/-- `wrapperPackingFueled`. -/
def wrapperL (E : List WS) : List WS :=
  ((selSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) E).map (candL E)).foldl
    (fun best P => if qlt (hw best) (hw P) then P else best) []

/-! ## The algorithm on records -/

/-- An input record: ground list, numerator, denominator. -/
abbrev Rec := List ℕ × ℕ × ℕ

def records (I : Input) : List Rec :=
  I.entries.map fun e => (e.ground, e.numerator, e.denominator)

def weighted (R : List Rec) : List WS := R.map fun r => (canon r.1, (r.2.1, r.2.2))

def coreImpl (R : List Rec) : List (List ℕ) :=
  let WP := (wrapperL (weighted R)).map Prod.fst
  (R.filter fun r => decide (canon r.1 ∈ WP)).map Prod.fst

/-! ## Abstraction to the specification -/

/-- The family of sets represented by a weighted list. -/
def absF (L : List WS) : Finset (Finset ℕ) := (L.map fun p => p.1.toFinset).toFinset

/-- `L` represents the family `absF L` with weight function `w`: increasing duplicate-free
lists, distinct sets, nonempty sets of at most `m` elements, positive weights with positive
denominators, agreeing with `w`. -/
structure Rep (m : ℕ) (L : List WS) (w : Finset ℕ → ℝ) : Prop where
  sorted : ∀ p ∈ L, p.1.Pairwise (· < ·)
  nodup : (L.map Prod.fst).Nodup
  ne : ∀ p ∈ L, p.1 ≠ []
  len : ∀ p ∈ L, p.1.length ≤ m
  num : ∀ p ∈ L, 0 < p.2.1
  den : ∀ p ∈ L, 0 < p.2.2
  wt : ∀ p ∈ L, w p.1.toFinset = qval p.2

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.ToolsC =====

/-! Correctness of the generic list tools (fork C1). -/

namespace WeightedThreeSetPacking.Main.Impl

open Encodable


section C1sel
variable {α : Type} [DecidableEq α]

theorem C1_minBy_spec (le : α → α → Bool) (S : List α)
    (htot : ∀ a ∈ S, ∀ b ∈ S, le a b = true ∨ le b a = true)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, le a b = true → le b c = true → le a c = true) :
    ∀ (r : List α) (a : α), a ∈ S → (∀ x ∈ r, x ∈ S) →
      minBy le a r ∈ a :: r ∧ ∀ x ∈ a :: r, le (minBy le a r) x = true := by
  intro r
  induction r with
  | nil =>
    intro a ha _
    refine ⟨by simp [minBy], ?_⟩
    intro x hx
    simp at hx; rw [hx]
    simp only [minBy, List.foldl_nil]
    rcases htot a ha a ha with h | h <;> exact h
  | cons y r ih =>
    intro a ha hr
    have hy : y ∈ S := hr y (by simp)
    have hr' : ∀ x ∈ r, x ∈ S := fun x hx => hr x (by simp [hx])
    have hmin : minBy le a (y :: r) = minBy le (if le a y then a else y) r := rfl
    set a' := if le a y then a else y with ha'
    have ha'S : a' ∈ S := by rw [ha']; split <;> assumption
    obtain ⟨h1, h2⟩ := ih a' ha'S hr'
    have hrefl : ∀ z ∈ S, le z z = true := fun z hz => by
      rcases htot z hz z hz with h | h <;> exact h
    have hlea : le a' a = true ∧ le a' y = true := by
      rw [ha']
      split
      · exact ⟨hrefl a ha, by assumption⟩
      · rename_i h
        refine ⟨?_, hrefl y hy⟩
        rcases htot a ha y hy with h' | h'
        · exact absurd h' h
        · exact h'
    have hmS : minBy le a' r ∈ S := by
      rcases List.mem_cons.1 h1 with h | h
      · rw [h]; exact ha'S
      · exact hr' _ h
    rw [hmin]
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.1 h1 with h | h
      · rw [h, ha']; split <;> simp
      · simp [h]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact htrans _ hmS _ ha'S _ ha (h2 a' (by simp)) hlea.1
      · exact htrans _ hmS _ ha'S _ hy (h2 a' (by simp)) hlea.2
      · exact h2 x (by simp [hx])

/-- Invariant of selection sort. -/
def C1_SelInv (le : α → α → Bool) (l : List α) (s : List α × List α) : Prop :=
  (s.2 ++ s.1).Perm l ∧ s.2.Pairwise (fun a b => le a b = true) ∧
    (∀ x ∈ s.2, ∀ y ∈ s.1, le x y = true) ∧ s.1.Nodup

theorem C1_selStep_inv (le : α → α → Bool) (l : List α) (hnd : l.Nodup)
    (htot : ∀ a ∈ l, ∀ b ∈ l, le a b = true ∨ le b a = true)
    (htrans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, le a b = true → le b c = true → le a c = true)
    (s : List α × List α) (hs : C1_SelInv le l s) :
    C1_SelInv le l (selStep le s) ∧ (selStep le s).1.length = s.1.length - 1 := by
  obtain ⟨r, acc⟩ := s
  obtain ⟨hp, hpw, hle, hnd'⟩ := hs
  cases r with
  | nil => exact ⟨⟨hp, hpw, hle, hnd'⟩, by simp [selStep]⟩
  | cons a r =>
    have hsub : ∀ x ∈ a :: r, x ∈ l := fun x hx => hp.subset (by simp [hx])
    obtain ⟨hm1, hm2⟩ := C1_minBy_spec le l htot htrans r a (hsub a (by simp))
      (fun x hx => hsub x (by simp [hx]))
    set m := minBy le a r
    have hstep : selStep le (a :: r, acc) =
        ((a :: r).filter (fun x => !decide (x = m)), acc ++ [m]) := rfl
    rw [hstep]
    have hfilt : (a :: r).filter (fun x => !decide (x = m)) = (a :: r).erase m := by
      rw [List.Nodup.erase_eq_filter hnd']; congr 1
    have hperm : (a :: r).Perm (m :: (a :: r).erase m) := List.perm_cons_erase hm1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [hfilt]
      refine List.Perm.trans ?_ hp
      simp only [List.append_assoc, List.singleton_append]
      exact List.Perm.append_left acc hperm.symm
    · simp only
      rw [List.pairwise_append]
      refine ⟨hpw, by simp, ?_⟩
      intro x hx y hy
      simp at hy; subst hy
      exact hle x hx m hm1
    · simp only [hfilt]
      intro x hx y hy
      rcases List.mem_append.1 hx with hx | hx
      · exact hle x hx y (List.mem_of_mem_erase hy)
      · simp at hx; subst hx; exact hm2 y (List.mem_of_mem_erase hy)
    · simp only [hfilt]; exact hnd'.erase m
    · simp only [hfilt, List.length_erase_of_mem hm1]

theorem C1_selSort_spec (le : α → α → Bool) (l : List α) (hnd : l.Nodup)
    (htot : ∀ a ∈ l, ∀ b ∈ l, le a b = true ∨ le b a = true)
    (htrans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, le a b = true → le b c = true → le a c = true) :
    (selSort le l).Perm l ∧ (selSort le l).Pairwise (fun a b => le a b = true) := by
  have key : ∀ j, C1_SelInv le l ((selStep le)^[j] (l, [])) ∧
      ((selStep le)^[j] (l, [])).1.length = l.length - j := by
    intro j
    induction j with
    | zero => exact ⟨⟨by simp, by simp, by simp, hnd⟩, by simp⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := C1_selStep_inv le l hnd htot htrans _ ih.1
      exact ⟨h1, by rw [h2, ih.2]; omega⟩
  obtain ⟨⟨hp, hpw, _, _⟩, hlen⟩ := key l.length
  simp only [Nat.sub_self, List.length_eq_zero_iff] at hlen
  unfold selSort
  rw [hlen, List.append_nil] at hp
  exact ⟨hp, hpw⟩

theorem C1_selSort_eq_mergeSort (le : α → α → Bool) (l : List α)
    (hnd : l.Nodup)
    (htot : ∀ a ∈ l, ∀ b ∈ l, le a b = true ∨ le b a = true)
    (htrans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a ∈ l, ∀ b ∈ l, le a b = true → le b a = true → a = b) :
    selSort le l = l.mergeSort le := by
  obtain ⟨hp, hpw⟩ := C1_selSort_spec le l hnd htot htrans
  -- mergeSort via the subtype of members
  let r : {x // x ∈ l} → {x // x ∈ l} → Bool := fun x y => le x.1 y.1
  have hms : (l.attach.mergeSort r).map Subtype.val = l.mergeSort le := by
    rw [List.map_mergeSort (s := le) (fun a _ b _ => rfl), List.attach_map_subtype_val]
  have hpw2 : (l.mergeSort le).Pairwise (fun a b => le a b = true) := by
    rw [← hms, List.pairwise_map]
    exact List.pairwise_mergeSort (fun a b c h1 h2 => htrans a.1 a.2 b.1 b.2 c.1 c.2 h1 h2)
      (fun a b => by rcases htot a.1 a.2 b.1 b.2 with h | h <;> simp [h]) _
  refine List.Perm.eq_of_pairwise (le := fun a b => le a b = true) ?_ hpw hpw2
    (hp.trans (List.mergeSort_perm l le).symm)
  intro a b ha hb h1 h2
  exact hanti a (hp.subset ha) b ((List.mergeSort_perm l le).subset hb) h1 h2

end C1sel


section C1sub
variable {α : Type} [Inhabited α]

theorem C1_subStep_append (A B : List (List α × List α)) :
    subStep (A ++ B) = subStep A ++ subStep B := by
  simp [subStep, List.flatMap_append]

theorem C1_iter_append (j : ℕ) (A B : List (List α × List α)) :
    subStep^[j] (A ++ B) = subStep^[j] A ++ subStep^[j] B := by
  induction j generalizing A B with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, C1_subStep_append, ih]

theorem C1_iter_nil_rest (j : ℕ) (c : List α) :
    subStep^[j] [(c, ([] : List α))] = [(c, [])] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have : subStep [(c, ([] : List α))] = [(c, [])] := by simp [subStep]
    rw [this, ih]

theorem C1_subStep_cons (c : List α) (x : α) (r : List α) :
    subStep [(c, x :: r)] = (c, []) :: (x :: c, r) :: (subStep [(c, r)]).tail := by
  simp only [subStep, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
    List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
  simp

theorem C1_iter_empty (j : ℕ) : subStep^[j] ([] : List (List α × List α)) = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; simp [subStep, ih]

/-- The chosen lists after `j` steps from `(c, r)`. -/
def C1_E (j : ℕ) (c r : List α) : List (List α) := (subStep^[j] [(c, r)]).map Prod.fst

theorem C1_E_zero (c r : List α) : C1_E 0 c r = [c] := rfl

theorem C1_E_nil (j : ℕ) (c : List α) : C1_E j c [] = [c] := by
  simp [C1_E, C1_iter_nil_rest]

theorem C1_E_succ_cons (j : ℕ) (c : List α) (x : α) (r : List α) :
    C1_E (j + 1) c (x :: r) = c :: (C1_E j (x :: c) r ++ (C1_E (j + 1) c r).tail) := by
  have h1 : subStep^[j + 1] [(c, x :: r)] =
      (c, []) :: (subStep^[j] [(x :: c, r)] ++ (subStep^[j + 1] [(c, r)]).tail) := by
    rw [Function.iterate_succ_apply, C1_subStep_cons]
    rw [show ((c, ([] : List α)) :: (x :: c, r) :: (subStep [(c, r)]).tail) =
      [(c, [])] ++ ([(x :: c, r)] ++ (subStep [(c, r)]).tail) by simp]
    rw [C1_iter_append, C1_iter_append, C1_iter_nil_rest, Function.iterate_succ_apply]
    -- tail of iterate
    have : subStep^[j] (subStep [(c, r)]) =
        (c, []) :: subStep^[j] (subStep [(c, r)]).tail := by
      cases r with
      | nil =>
        have : subStep [(c, ([] : List α))] = [(c, [])] := by simp [subStep]
        rw [this, C1_iter_nil_rest]; simp [C1_iter_empty]
      | cons y r =>
        rw [C1_subStep_cons, List.tail_cons,
          show ((c, ([] : List α)) :: (y :: c, r) :: (subStep [(c, r)]).tail) =
            [(c, [])] ++ ((y :: c, r) :: (subStep [(c, r)]).tail) by simp,
          C1_iter_append, C1_iter_nil_rest]
        simp
    rw [this]; simp
  simp only [C1_E, h1, List.map_cons, List.map_append, List.map_tail]

theorem C1_E_succ_head (j : ℕ) (c r : List α) : ∃ T, C1_E (j + 1) c r = c :: T := by
  cases r with
  | nil => exact ⟨[], C1_E_nil _ _⟩
  | cons x r => exact ⟨_, C1_E_succ_cons j c x r⟩

theorem C1_mem_E (j : ℕ) : ∀ (c r : List α) (X : List α),
    X ∈ C1_E j c r ↔ ∃ Y : List α, Y.Sublist r ∧ Y.length ≤ j ∧ X = Y.reverse ++ c := by
  induction j with
  | zero =>
    intro c r X
    simp only [C1_E_zero, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro h; exact ⟨[], by simp, rfl, by simp [h]⟩
    · rintro ⟨Y, _, rfl, rfl⟩; simp
  | succ j ih =>
    intro c r
    induction r generalizing c with
    | nil =>
      intro X
      simp only [C1_E_nil, List.mem_singleton, List.sublist_nil]
      constructor
      · intro h; exact ⟨[], rfl, by simp, by simp [h]⟩
      · rintro ⟨Y, rfl, _, rfl⟩; simp
    | cons x r ihr =>
      intro X
      have hmem : X ∈ C1_E (j + 1) c (x :: r) ↔ X ∈ C1_E j (x :: c) r ∨ X ∈ C1_E (j + 1) c r := by
        rw [C1_E_succ_cons]
        obtain ⟨T, hT⟩ := C1_E_succ_head j c r
        rw [hT]; simp only [List.tail_cons, List.mem_cons, List.mem_append]
        tauto
      rw [hmem, ih, ihr]
      constructor
      · rintro (⟨Y, hY, hl, rfl⟩ | ⟨Y, hY, hl, rfl⟩)
        · exact ⟨x :: Y, hY.cons_cons x, by simp; omega, by simp⟩
        · exact ⟨Y, hY.cons x, hl, rfl⟩
      · rintro ⟨Y, hY, hl, rfl⟩
        rcases List.sublist_cons_iff.1 hY with hY | ⟨Y', rfl, hY'⟩
        · exact Or.inr ⟨Y, hY, hl, rfl⟩
        · exact Or.inl ⟨Y', hY', by simp at hl; omega, by simp⟩

theorem C1_nodup_E (j : ℕ) : ∀ (c r : List α), r.Nodup → (C1_E j c r).Nodup := by
  induction j with
  | zero => intro c r _; simp [C1_E_zero]
  | succ j ih =>
    intro c r
    induction r generalizing c with
    | nil => intro _; simp [C1_E_nil]
    | cons x r ihr =>
      intro hnd
      have hx : x ∉ r := (List.nodup_cons.1 hnd).1
      have hr : r.Nodup := (List.nodup_cons.1 hnd).2
      rw [C1_E_succ_cons]
      obtain ⟨T, hT⟩ := C1_E_succ_head j c r
      have hTn : (c :: T).Nodup := hT ▸ ihr c hr
      rw [hT, List.tail_cons, List.nodup_cons, List.nodup_append]
      refine ⟨?_, ⟨ih _ _ hr, (List.nodup_cons.1 hTn).2, ?_⟩⟩
      · rw [List.mem_append, not_or]
        refine ⟨?_, (List.nodup_cons.1 hTn).1⟩
        intro h
        obtain ⟨Y, _, _, hY⟩ := (C1_mem_E j _ _ _).1 h
        have := congrArg List.length hY
        simp at this; omega
      · intro a ha b hb hab
        subst hab
        obtain ⟨Y, hY, _, rfl⟩ := (C1_mem_E j _ _ _).1 ha
        have hb' : Y.reverse ++ x :: c ∈ C1_E (j + 1) c r := by rw [hT]; exact List.mem_cons_of_mem _ hb
        obtain ⟨Y', hY', _, he⟩ := (C1_mem_E (j + 1) _ _ _).1 hb'
        have : Y.reverse ++ [x] = Y'.reverse := by
          have := he
          rw [show Y.reverse ++ x :: c = (Y.reverse ++ [x]) ++ c by simp] at this
          exact List.append_cancel_right this
        have hxY : x ∈ Y' := by
          rw [← List.mem_reverse, ← this]; simp
        exact hx (hY'.subset hxY)

theorem C1_mem_subsetsUpTo [DecidableEq α] {k : ℕ} {l : List α} (_hl : l.Nodup) {X : List α} :
    X ∈ subsetsUpTo k l ↔ X.reverse.Sublist l ∧ X.length ≤ k := by
  have : subsetsUpTo k l = C1_E k [] l := rfl
  rw [this, C1_mem_E]
  constructor
  · rintro ⟨Y, hY, hl, rfl⟩; simp [hY, hl]
  · rintro ⟨h1, h2⟩; exact ⟨X.reverse, h1, by simpa using h2, by simp⟩

theorem C1_nodup_subsetsUpTo [DecidableEq α] {k : ℕ} {l : List α} (hl : l.Nodup) : (subsetsUpTo k l).Nodup :=
  C1_nodup_E k [] l hl

end C1sub

section C1dedup
variable {α : Type} [DecidableEq α]

theorem C1_dedup_foldl (l : List α) : ∀ acc : List α,
    (∀ a, a ∈ l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc ↔ a ∈ acc ∨ a ∈ l) ∧
    (acc.Nodup → (l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).Nodup) := by
  induction l with
  | nil => intro acc; simp
  | cons y l ih =>
    intro acc
    simp only [List.foldl_cons]
    split
    · rename_i h
      refine ⟨fun a => ?_, (ih acc).2⟩
      rw [(ih acc).1]; simp only [List.mem_cons]
      constructor
      · rintro (h' | h') <;> simp [h']
      · rintro (h' | h' | h')
        · simp [h']
        · subst h'; simp [h]
        · simp [h']
    · rename_i h
      refine ⟨fun a => ?_, fun hn => (ih _).2 (List.nodup_append.2 ⟨hn, by simp, by simp; intro a ha he; subst he; exact h ha⟩)⟩
      rw [(ih _).1]; simp only [List.mem_append, List.mem_cons]
      tauto

theorem C1_mem_dedupL {l : List α} {a : α} : a ∈ dedupL l ↔ a ∈ l := by
  unfold dedupL; rw [(C1_dedup_foldl l []).1]; simp

theorem C1_nodup_dedupL (l : List α) : (dedupL l).Nodup := (C1_dedup_foldl l []).2 List.nodup_nil

end C1dedup



theorem C1_encode_finset {β : Type} [Encodable β] (s : Finset β) :
    encode s = encode s.val := rfl

theorem C1_encode_multiset {β : Type} [Encodable β] (m : Multiset β) :
    ∃ L : List β, (L : Multiset β) = m ∧ L.Pairwise (fun a b => encode a ≤ encode b) ∧
      encode m = encode L := by
  have : IsTrans β (fun a b => encode a ≤ encode b) := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  have : Std.Antisymm (fun a b : β => encode a ≤ encode b) :=
    ⟨fun a b h1 h2 => encode_injective (le_antisymm h1 h2)⟩
  have : Std.Total (fun a b : β => encode a ≤ encode b) := ⟨fun a b => le_total _ _⟩
  refine ⟨_, ?_, ?_, rfl⟩
  · apply Option.some.inj
    conv_rhs => rw [← encodek m]
    show _ = (fun x : List β => (x : Multiset β)) <$> (decode (α := List β) (encode (α := List β) _))
    rw [encodek]; rfl
  · exact Multiset.pairwise_sort _ _

theorem C1_encode_list_map {β : Type} [Encodable β] (L : List β) :
    encode L = encode (L.map encode) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show Nat.succ (Nat.pair (encode a) (encode L)) = Nat.succ (Nat.pair (encode (encode a)) (encode (L.map encode)))
    rw [ih]; rfl


/-! ## Main statements -/

theorem C1_encStep_fix (j : ℕ) (acc : ℕ) : encStep^[j] ([], acc) = ([], acc) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih

theorem C1_encStep_iter (r : List ℕ) : ∀ (b : List ℕ) (j : ℕ),
    encStep^[r.length + j] (r, encode b) = ([], encode (r.reverse ++ b)) := by
  induction r with
  | nil => intro b j; simp [C1_encStep_fix]
  | cons x r ih =>
    intro b j
    rw [show (x :: r).length + j = (r.length + j) + 1 by simp; omega,
      Function.iterate_succ_apply]
    have : encStep (x :: r, encode b) = (r, encode (x :: b)) := rfl
    rw [this, ih]; simp

theorem C1_encCap_eq {k : ℕ} {l : List ℕ} (hl : l.length ≤ k) :
    encCap k l = Encodable.encode l := by
  unfold encCap
  obtain ⟨j, rfl⟩ : ∃ j, k = l.reverse.length + j := ⟨k - l.length, by simp; omega⟩
  have := C1_encStep_iter l.reverse [] j
  rw [show (0 : ℕ) = encode ([] : List ℕ) from rfl, this]; simp

theorem C1_selSort_nat (l : List ℕ) (hnd : l.Nodup) :
    (selSort (fun a b => decide (a ≤ b)) l).Perm l ∧
      (selSort (fun a b => decide (a ≤ b)) l).Pairwise (fun a b => a ≤ b) := by
  obtain ⟨h1, h2⟩ := C1_selSort_spec (fun a b => decide (a ≤ b)) l hnd
    (fun a _ b _ => by rcases le_total a b with h | h <;> simp [h])
    (fun a _ b _ c _ h1 h2 => by simp at h1 h2 ⊢; omega)
  exact ⟨h1, by simpa using h2⟩

theorem C1_encSet_eq {s : List ℕ} (hs : s.Nodup) (hlen : s.length ≤ 9) :
    encSet s = Encodable.encode s.toFinset := by
  obtain ⟨hp, hpw⟩ := C1_selSort_nat s hs
  unfold encSet
  rw [C1_encCap_eq (by rw [hp.length_eq]; exact hlen), C1_encode_finset]
  obtain ⟨L, hL, hLpw, hLe⟩ := C1_encode_multiset s.toFinset.val
  rw [hLe]
  congr 1
  have hLp : L.Perm s := by
    rw [List.toFinset_val, List.dedup_eq_self.2 hs] at hL
    exact Multiset.coe_eq_coe.1 hL
  refine List.Perm.eq_of_pairwise (le := fun a b => a ≤ b) ?_ hpw ?_ (hp.trans hLp.symm)
  · intro a b _ _ h1 h2; exact le_antisymm h1 h2
  · simpa using hLpw

theorem C1_encFam_eq {k : ℕ} {L : List (List ℕ)} (hnd : (L.map List.toFinset).Nodup)
    (hs : ∀ s ∈ L, s.Nodup ∧ s.length ≤ 9) (hk : L.length ≤ k) :
    encFam k L = Encodable.encode (L.map List.toFinset).toFinset := by
  set M := L.map List.toFinset with hM
  have hmap : L.map encSet = M.map encode := by
    rw [hM, List.map_map]; apply List.map_congr_left
    intro s hs'; exact C1_encSet_eq (hs s hs').1 (hs s hs').2
  have hnd2 : (M.map encode).Nodup := hnd.map encode_injective
  obtain ⟨hp, hpw⟩ := C1_selSort_nat (L.map encSet) (hmap ▸ hnd2)
  unfold encFam
  rw [C1_encCap_eq (by rw [hp.length_eq]; simpa using hk), C1_encode_finset]
  obtain ⟨LF, hLF, hLFpw, hLFe⟩ := C1_encode_multiset M.toFinset.val
  rw [hLFe, C1_encode_list_map LF]
  congr 1
  have hLFp : LF.Perm M := by
    rw [List.toFinset_val, List.dedup_eq_self.2 hnd] at hLF
    exact Multiset.coe_eq_coe.1 hLF
  refine List.Perm.eq_of_pairwise (le := fun a b => a ≤ b) ?_ hpw ?_
    (hp.trans (hmap ▸ (hLFp.map encode).symm))
  · intro a b _ _ h1 h2; exact le_antisymm h1 h2
  · rw [List.pairwise_map]; exact hLFpw

theorem C1_canon_spec {l : List ℕ} (hl : l.Nodup) :
    (canon l).Pairwise (· < ·) ∧ (canon l).toFinset = l.toFinset ∧
      (canon l).length = l.length := by
  obtain ⟨hp, hpw⟩ := C1_selSort_nat l hl
  have hnd' : (canon l).Nodup := hp.nodup_iff.2 hl
  refine ⟨?_, ?_, hp.length_eq⟩
  · exact (hpw.and hnd').imp fun h => lt_of_le_of_ne h.1 h.2
  · ext x; simp only [List.mem_toFinset]; exact hp.mem_iff

theorem C1_argmin_foldl {α : Type} (key : α → ℕ) (l : List α) : ∀ (o : Option α),
    (l.foldl (fun best x => match best with
      | none => some x
      | some b => if key x < key b then some x else some b) o = none → o = none ∧ l = []) ∧
    ∀ a, l.foldl (fun best x => match best with
      | none => some x
      | some b => if key x < key b then some x else some b) o = some a →
      (a ∈ l ∨ o = some a) ∧ (∀ b ∈ l, key a ≤ key b) ∧ (∀ b, o = some b → key a ≤ key b) := by
  induction l with
  | nil =>
    intro o
    refine ⟨fun h => ⟨h, rfl⟩, ?_⟩
    intro a h
    simp only [List.foldl_nil] at h
    exact ⟨Or.inr h, by simp, fun b hb => by rw [h] at hb; cases hb; exact le_rfl⟩
  | cons x l ih =>
    intro o
    simp only [List.foldl_cons]
    set o' : Option α := (match o with
      | none => some x
      | some b => if key x < key b then some x else some b) with ho'
    have hsome : o' ≠ none := by rw [ho']; cases o <;> simp; split <;> simp
    refine ⟨fun h => absurd (ih o').1 (fun h' => hsome (h' h).1), ?_⟩
    intro a h
    obtain ⟨h1, h2, h3⟩ := (ih o').2 a h
    cases o with
    | none =>
      have hx : o' = some x := rfl
      have hax := h3 x hx
      refine ⟨?_, ?_, by simp⟩
      · rcases h1 with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · rw [hx] at h1; cases h1; exact Or.inl (by simp)
      · intro b hb; rcases List.mem_cons.1 hb with rfl | hb
        · exact hax
        · exact h2 b hb
    | some c =>
      by_cases hxc : key x < key c
      · have hx : o' = some x := by rw [ho']; simp [hxc]
        have hax := h3 x hx
        refine ⟨?_, ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · rw [hx] at h1; cases h1; exact Or.inl (by simp)
        · intro b hb; rcases List.mem_cons.1 hb with rfl | hb
          · exact hax
          · exact h2 b hb
        · intro b hb; cases hb; omega
      · have hx : o' = some c := by rw [ho']; simp [hxc]
        have hac := h3 c hx
        refine ⟨?_, ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · rw [hx] at h1; exact Or.inr h1
        · intro b hb; rcases List.mem_cons.1 hb with rfl | hb
          · omega
          · exact h2 b hb
        · intro b hb; cases hb; exact hac

theorem C1_argminBy_filter_eq_find? {α : Type} (key : α → ℕ) (l : List α)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) (p : α → Bool) :
    argminBy key (l.filter p) =
      (l.mergeSort (fun a b => decide (key a ≤ key b))).find? p := by
  set S := l.mergeSort (fun a b => decide (key a ≤ key b))
  have hSp : S.Perm l := List.mergeSort_perm l _
  have hSpw : S.Pairwise (fun a b => decide (key a ≤ key b) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by rcases le_total (key a) (key b) with h | h <;> simp [h]) l
  have hspec := C1_argmin_foldl key (l.filter p) none
  cases hf : S.find? p with
  | none =>
    have hall : ∀ x ∈ l, ¬ p x = true := by
      intro x hx; exact List.find?_eq_none.1 hf x (hSp.mem_iff.2 hx)
    have : l.filter p = [] := List.filter_eq_nil_iff.2 hall
    rw [this]; rfl
  | some b =>
    obtain ⟨hpb, as, bs, hS, has⟩ := List.find?_eq_some_iff_append.1 hf
    have hbl : b ∈ l := hSp.mem_iff.1 (by rw [hS]; simp)
    have hbF : b ∈ l.filter p := List.mem_filter.2 ⟨hbl, hpb⟩
    cases ha : argminBy key (l.filter p) with
    | none =>
      have := (hspec.1 ha).2
      rw [this] at hbF; simp at hbF
    | some a =>
      obtain ⟨h1, h2, _⟩ := hspec.2 a ha
      have haF : a ∈ l.filter p := by simpa using h1
      have hal : a ∈ l := (List.mem_filter.1 haF).1
      have hpa : p a = true := (List.mem_filter.1 haF).2
      have hab : key a ≤ key b := h2 b hbF
      have hba : key b ≤ key a := by
        have haS : a ∈ as ++ b :: bs := by rw [← hS]; exact hSp.mem_iff.2 hal
        rcases List.mem_append.1 haS with h | h
        · have := has a h; simp [hpa] at this
        · rcases List.mem_cons.1 h with h | h
          · rw [h]
          · rw [hS, List.pairwise_append] at hSpw
            have := (List.pairwise_cons.1 hSpw.2.1).1 a h
            simpa using this
      rw [hinj a hal b hbl (le_antisymm hab hba)]

/-! ## Main statements -/

theorem selSort_eq_mergeSort {α : Type} [DecidableEq α] (le : α → α → Bool) (l : List α)
    (hnd : l.Nodup)
    (htot : ∀ a ∈ l, ∀ b ∈ l, le a b = true ∨ le b a = true)
    (htrans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a ∈ l, ∀ b ∈ l, le a b = true → le b a = true → a = b) :
    selSort le l = l.mergeSort le :=
  C1_selSort_eq_mergeSort le l hnd htot htrans hanti

theorem mem_subsetsUpTo {α : Type} [DecidableEq α] [Inhabited α] {k : ℕ} {l : List α}
    (hl : l.Nodup) {X : List α} :
    X ∈ subsetsUpTo k l ↔ X.reverse.Sublist l ∧ X.length ≤ k :=
  C1_mem_subsetsUpTo hl

theorem nodup_subsetsUpTo {α : Type} [DecidableEq α] [Inhabited α] {k : ℕ} {l : List α}
    (hl : l.Nodup) : (subsetsUpTo k l).Nodup :=
  C1_nodup_subsetsUpTo hl

theorem encCap_eq {k : ℕ} {l : List ℕ} (hl : l.length ≤ k) : encCap k l = Encodable.encode l :=
  C1_encCap_eq hl

theorem encSet_eq {s : List ℕ} (hs : s.Nodup) (hlen : s.length ≤ 9) :
    encSet s = Encodable.encode s.toFinset :=
  C1_encSet_eq hs hlen

theorem encFam_eq {k : ℕ} {L : List (List ℕ)} (hnd : (L.map List.toFinset).Nodup)
    (hs : ∀ s ∈ L, s.Nodup ∧ s.length ≤ 9) (hk : L.length ≤ k) :
    encFam k L = Encodable.encode (L.map List.toFinset).toFinset :=
  C1_encFam_eq hnd hs hk

theorem mem_dedupL {α : Type} [DecidableEq α] {l : List α} {a : α} : a ∈ dedupL l ↔ a ∈ l :=
  C1_mem_dedupL

theorem nodup_dedupL {α : Type} [DecidableEq α] (l : List α) : (dedupL l).Nodup :=
  C1_nodup_dedupL l

/-- `canon` of a duplicate-free list is its increasing arrangement. -/
theorem canon_spec {l : List ℕ} (hl : l.Nodup) :
    (canon l).Pairwise (· < ·) ∧ (canon l).toFinset = l.toFinset ∧ (canon l).length = l.length :=
  C1_canon_spec hl

/-- The first element of minimal key: `argminBy` on a list whose keys are distinct is the
`find?` of the key-sorted list. -/
theorem argminBy_filter_eq_find? {α : Type} [DecidableEq α] (key : α → ℕ) (l : List α)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) (p : α → Bool) :
    argminBy key (l.filter p) =
      (l.mergeSort (fun a b => decide (key a ≤ key b))).find? p :=
  C1_argminBy_filter_eq_find? key l hinj p

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.PhaseI =====

/-! Correctness of the greedy initialisation and of the bounded local searches (fork C2). -/

namespace WeightedThreeSetPacking.Main.Impl

namespace C2



/-! ### Rational pairs -/

theorem qval_qadd {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) :
    qval (qadd x y) = qval x + qval y := by
  unfold qval qadd
  have hx' : (x.2 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp

theorem qval_qmul (x y : Q) : qval (qmul x y) = qval x * qval y := by
  unfold qval qmul
  push_cast
  rw [div_mul_div_comm]

theorem qlt_iff {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) : qlt x y = true ↔ qval x < qval y := by
  unfold qlt qval
  rw [decide_eq_true_iff, div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast Iff.rfl

theorem qeq_iff {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) : qeq x y = true ↔ qval x = qval y := by
  unfold qeq qval
  rw [decide_eq_true_iff, div_eq_div_iff (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')]
  exact_mod_cast Iff.rfl

theorem hw2_fold (X : List WS) (hX : ∀ p ∈ X, 0 < p.2.2) (acc : Q) (hacc : 0 < acc.2) :
    0 < (X.foldl (fun acc p => qadd acc (qmul p.2 p.2)) acc).2 ∧
      qval (X.foldl (fun acc p => qadd acc (qmul p.2 p.2)) acc) =
        qval acc + (X.map fun p => qval p.2 ^ 2).sum := by
  induction X generalizing acc with
  | nil => simp [hacc]
  | cons p X ih =>
    have hp : 0 < p.2.2 := hX p (by simp)
    have hm : 0 < (qmul p.2 p.2).2 := by simp [qmul]; positivity
    have ha : 0 < (qadd acc (qmul p.2 p.2)).2 := Nat.mul_pos hacc hm
    obtain ⟨h1, h2⟩ := ih (fun q hq => hX q (by simp [hq])) _ ha
    refine ⟨by simpa using h1, ?_⟩
    simp only [List.foldl_cons, h2, qval_qadd hacc hm, qval_qmul, List.map_cons, List.sum_cons]
    ring

theorem hw2_spec (X : List WS) (hX : ∀ p ∈ X, 0 < p.2.2) :
    0 < (hw2 X).2 ∧ qval (hw2 X) = (X.map fun p => qval p.2 ^ 2).sum := by
  have := hw2_fold X hX qzero (by simp [qzero])
  simpa [hw2, qval, qzero] using this

/-! ### Sets -/

theorem ldisj_iff (s t : List ℕ) : ldisj s t = true ↔ Disjoint s.toFinset t.toFinset := by
  simp [ldisj, List.all_eq_true, Finset.disjoint_left]

/-! ### Representations -/

theorem rep_inj {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) :
    ∀ p ∈ L, ∀ q ∈ L, p.1.toFinset = q.1.toFinset → p = q := by
  intro p hp q hq hpq
  have h1 : p.1 = q.1 := by
    have np := (h.sorted p hp).nodup
    have nq := (h.sorted q hq).nodup
    exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl a))
      (h.sorted p hp) (h.sorted q hq) (List.perm_of_nodup_nodup_toFinset_eq np nq hpq)
  exact List.inj_on_of_nodup_map h.nodup hp hq h1

theorem rep_nodupL {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) : L.Nodup :=
  List.Nodup.of_map _ h.nodup

theorem mem_absF {X : List WS} {F : Finset ℕ} : F ∈ absF X ↔ ∃ p ∈ X, p.1.toFinset = F := by
  simp [absF]

theorem absF_nil : absF [] = ∅ := by simp [absF]

theorem absF_cons (p : WS) (X : List WS) : absF (p :: X) = insert p.1.toFinset (absF X) := by
  simp [absF]

theorem absF_append (X Y : List WS) : absF (X ++ Y) = absF X ∪ absF Y := by
  simp [absF, List.toFinset_append]

theorem mem_absF_iff {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hX : X ⊆ L)
    {p : WS} (hp : p ∈ L) : p.1.toFinset ∈ absF X ↔ p ∈ X := by
  rw [mem_absF]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rwa [rep_inj h q (hX hq) p hp hqp] at hq
  · intro hpX; exact ⟨p, hpX, rfl⟩

theorem nodup_map_toFinset {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (hX : X ⊆ L) (hXn : X.Nodup) : (X.map fun p => p.1.toFinset).Nodup :=
  List.Nodup.map_on (fun a ha b hb hab => rep_inj h a (hX ha) b (hX hb) hab) hXn

theorem card_absF {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (hX : X ⊆ L) (hXn : X.Nodup) : (absF X).card = X.length := by
  rw [absF, List.toFinset_card_of_nodup (nodup_map_toFinset h hX hXn), List.length_map]

theorem sum_absF {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (hX : X ⊆ L) (hXn : X.Nodup) (g : Finset ℕ → ℝ) :
    ∑ F ∈ absF X, g F = (X.map fun p => g p.1.toFinset).sum := by
  rw [absF, List.sum_toFinset _ (nodup_map_toFinset h hX hXn), List.map_map]
  rfl

theorem hyperWeight_sq_absF {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (hX : X ⊆ L) (hXn : X.Nodup) :
    hyperWeight (fun F => w F ^ 2) (absF X) = qval (hw2 X) := by
  rw [(hw2_spec X (fun p hp => h.den p (hX hp))).2]
  unfold hyperWeight HyperMatchDelay.Batching.weight
  rw [sum_absF h hX hXn]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [h.wt p (hX hp)]

theorem mem_absF_filter {X : List WS} (q : WS → Bool) (Q' : Finset ℕ → Prop)
    (hq : ∀ p ∈ X, q p = true ↔ Q' p.1.toFinset) (F : Finset ℕ) :
    F ∈ absF (X.filter q) ↔ F ∈ absF X ∧ Q' F := by
  simp only [mem_absF, List.mem_filter]
  constructor
  · rintro ⟨p, ⟨hpX, hqp⟩, rfl⟩
    exact ⟨⟨p, hpX, rfl⟩, (hq p hpX).1 hqp⟩
  · rintro ⟨⟨p, hpX, rfl⟩, hQ⟩
    exact ⟨p, ⟨hpX, (hq p hpX).2 hQ⟩, rfl⟩

theorem greedy_sort {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hm : m ≤ 9)
    (cmp : Finset ℕ → Finset ℕ → Bool)
    (hcmp : ∀ F H, cmp F H = true ↔
      (w H < w F ∨ (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H))) :
    selSort greedyLe L = L.mergeSort greedyLe ∧
      (selSort greedyLe L).map (fun p => p.1.toFinset) = (absF L).toList.mergeSort cmp := by
  have hgl : ∀ a ∈ L, ∀ b ∈ L, greedyLe a b = cmp a.1.toFinset b.1.toFinset := by
    intro a ha b hb
    rw [Bool.eq_iff_iff, hcmp]
    have ea := encSet_eq (h.sorted a ha).nodup ((h.len a ha).trans hm)
    have eb := encSet_eq (h.sorted b hb).nodup ((h.len b hb).trans hm)
    simp only [greedyLe, Bool.or_eq_true, Bool.and_eq_true, qlt_iff (h.den b hb) (h.den a ha),
      qeq_iff (h.den b hb) (h.den a ha), decide_eq_true_iff, ea, eb, h.wt a ha, h.wt b hb]
  have tot : ∀ F H, (cmp F H || cmp H F) = true := by
    intro F H
    rw [Bool.or_eq_true, hcmp, hcmp]
    rcases lt_trichotomy (w H) (w F) with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total (Encodable.encode F) (Encodable.encode H) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)
  have trans : ∀ F G H, cmp F G = true → cmp G H = true → cmp F H = true := by
    intro F G H h1 h2
    rw [hcmp] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩
  have anti : ∀ F H, cmp F H = true → cmp H F = true → F = H := by
    intro F H h1 h2
    rw [hcmp] at h1 h2
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (h2 ▸ lt_irrefl _)
    · exact absurd h2 (h1 ▸ lt_irrefl _)
    · exact Encodable.encode_injective (le_antisymm h1' h2')
  have hL := rep_nodupL h
  have hsel : selSort greedyLe L = L.mergeSort greedyLe := selSort_eq_mergeSort greedyLe L hL
    (fun a ha b hb => by rw [hgl a ha b hb, hgl b hb a ha, ← Bool.or_eq_true]; exact tot _ _)
    (fun a ha b hb c hc h1 h2 => by
      rw [hgl a ha b hb] at h1; rw [hgl b hb c hc] at h2; rw [hgl a ha c hc]; exact trans _ _ _ h1 h2)
    (fun a ha b hb h1 h2 => by
      rw [hgl a ha b hb] at h1; rw [hgl b hb a ha] at h2
      exact rep_inj h a ha b hb (anti _ _ h1 h2))
  refine ⟨hsel, ?_⟩
  rw [hsel, List.map_mergeSort hgl]
  apply List.Perm.eq_of_pairwise (fun a b _ _ => anti a b)
    (List.pairwise_mergeSort trans tot _) (List.pairwise_mergeSort trans tot _)
  refine (List.mergeSort_perm _ _).trans ((List.mergeSort_perm _ _).trans ?_).symm
  exact List.toFinset_toList (nodup_map_toFinset h (fun _ hx => hx) hL)

theorem greedy_fold {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (ls : List WS) (hls : ∀ p ∈ ls, p ∈ L) (M : List WS) (hM : M ⊆ L) (hMn : M.Nodup) :
    ls.foldl greedyStepL M ⊆ L ∧ (ls.foldl greedyStepL M).Nodup ∧
      absF (ls.foldl greedyStepL M) =
        (ls.map fun p => p.1.toFinset).foldl HyperMatchDelay.Batching.greedyStep (absF M) := by
  induction ls generalizing M with
  | nil => exact ⟨hM, hMn, rfl⟩
  | cons e ls ih =>
    have he : e ∈ L := hls e (by simp)
    have hall : (M.all fun f => ldisj e.1 f.1) = true ↔
        ∀ F ∈ absF M, Disjoint e.1.toFinset F := by
      simp only [List.all_eq_true, ldisj_iff, mem_absF]
      constructor
      · rintro hh F ⟨q, hq, rfl⟩; exact hh q hq
      · intro hh q hq; exact hh _ ⟨q, hq, rfl⟩
    simp only [List.foldl_cons, List.map_cons]
    have key : greedyStepL M e ⊆ L ∧ (greedyStepL M e).Nodup ∧
        absF (greedyStepL M e) = HyperMatchDelay.Batching.greedyStep (absF M) e.1.toFinset := by
      unfold greedyStepL HyperMatchDelay.Batching.greedyStep
      by_cases hd : (M.all fun f => ldisj e.1 f.1) = true
      · rw [if_pos hd, if_pos (hall.1 hd), absF_cons]
        refine ⟨List.cons_subset.2 ⟨he, hM⟩, List.nodup_cons.2 ⟨?_, hMn⟩, rfl⟩
        intro heM
        have := (hall.1 hd) _ (mem_absF.2 ⟨e, heM, rfl⟩)
        rw [disjoint_self, Finset.bot_eq_empty, List.toFinset_eq_empty_iff] at this
        exact h.ne e he this
      · rw [if_neg hd, if_neg (fun hh => hd (hall.2 hh))]
        exact ⟨hM, hMn, rfl⟩
    obtain ⟨k1, k2, k3⟩ := key
    rw [← k3]
    exact ih (fun p hp => hls p (by simp [hp])) _ k1 k2

/-! ### `argminBy` -/

theorem argmin_fold {α : Type} (key : α → ℕ) (st : Option α → α → Option α)
    (hst1 : ∀ x, st none x = some x)
    (hst2 : ∀ b x, st (some b) x = if key x < key b then some x else some b) :
    ∀ (l : List α) (b : Option α),
    (l.foldl st b = none ↔ b = none ∧ l = []) ∧
    ∀ x, l.foldl st b = some x →
      ((x ∈ l ∨ b = some x) ∧ (∀ y ∈ l, key x ≤ key y) ∧ ∀ b0, b = some b0 → key x ≤ key b0)
  | [], b => by
    refine ⟨by simp, fun x hx => ?_⟩
    change b = some x at hx
    subst hx
    exact ⟨Or.inr rfl, by simp, fun b0 hb0 => by cases hb0; exact le_rfl⟩
  | a :: l, b => by
    obtain ⟨ih1, ih2⟩ := argmin_fold key st hst1 hst2 l (st b a)
    simp only [List.foldl_cons]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [ih1]; constructor
      · rintro ⟨h1, -⟩; cases b with
        | none => rw [hst1] at h1; simp at h1
        | some c => rw [hst2] at h1; split at h1 <;> simp at h1
      · rintro ⟨-, h⟩; simp at h
    · obtain ⟨m1, m2, m3⟩ := ih2 x hx
      cases b with
      | none =>
        rw [hst1] at m1 m3
        refine ⟨?_, ?_, fun b0 hb0 => by simp at hb0⟩
        · rcases m1 with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · cases h; exact Or.inl List.mem_cons_self
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact m3 _ rfl
          · exact m2 y hy
      | some c =>
        rw [hst2] at m1 m3
        by_cases hac : key a < key c
        · simp only [hac, if_true] at m1 m3
          have hxa := m3 a rfl
          refine ⟨?_, ?_, fun b0 hb0 => ?_⟩
          · rcases m1 with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · cases h; exact Or.inl List.mem_cons_self
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hxa
            · exact m2 y hy
          · cases hb0; omega
        · simp only [hac, if_false] at m1 m3
          have hxc := m3 c rfl
          refine ⟨?_, ?_, fun b0 hb0 => ?_⟩
          · rcases m1 with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr h
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · omega
            · exact m2 y hy
          · cases hb0; exact hxc

theorem argminBy_none {α : Type} (key : α → ℕ) (l : List α) : argminBy key l = none ↔ l = [] := by
  unfold argminBy
  rw [(argmin_fold key _ (fun _ => rfl) (fun _ _ => rfl) l none).1]
  simp

theorem argminBy_some {α : Type} (key : α → ℕ) (l : List α) (x : α) (hx : argminBy key l = some x) :
    x ∈ l ∧ ∀ y ∈ l, key x ≤ key y := by
  unfold argminBy at hx
  obtain ⟨m1, m2, -⟩ := (argmin_fold key _ (fun _ => rfl) (fun _ _ => rfl) l none).2 x hx
  exact ⟨m1.resolve_right (by simp), m2⟩

/-! ### Search -/

theorem neigh_absF {m : ℕ} {L X P : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hX : X ⊆ L)
    (hP : P ⊆ L) : absF (neighL X P) = hyperNeighbors (absF X) (absF P) := by
  ext F
  unfold neighL hyperNeighbors
  rw [Finset.mem_filter]
  refine mem_absF_filter _ (fun F => F ∈ absF X ∨ ∃ H ∈ absF X, ¬ Disjoint F H) ?_ F
  intro p hp
  rw [Bool.or_eq_true, decide_eq_true_iff, mem_absF_iff h hX (hP hp), List.any_eq_true]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨q, hq, hq'⟩
    refine ⟨_, mem_absF.2 ⟨q, hq, rfl⟩, ?_⟩
    rw [← ldisj_iff]; simpa using hq'
  · rintro ⟨H, hH, hd⟩
    obtain ⟨q, hq, rfl⟩ := mem_absF.1 hH
    refine ⟨q, hq, ?_⟩
    rw [← ldisj_iff] at hd; simpa using hd

theorem pdisj_iff {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hX : X ⊆ L) :
    pdisj X = true ↔ (↑(absF X) : Set (Finset ℕ)).PairwiseDisjoint id := by
  unfold pdisj
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_iff, ldisj_iff]
  constructor
  · intro hh F hF G hG hFG
    obtain ⟨a, ha, rfl⟩ := mem_absF.1 hF
    obtain ⟨b, hb, rfl⟩ := mem_absF.1 hG
    rcases hh a ha b hb with e | e
    · exact absurd (by rw [e]) hFG
    · exact e
  · intro hh a ha b hb
    by_cases e : a = b
    · exact Or.inl e
    · refine Or.inr (hh (mem_absF.2 ⟨a, ha, rfl⟩) (mem_absF.2 ⟨b, hb, rfl⟩) ?_)
      intro e'; exact e (rep_inj h a (hX ha) b (hX hb) e')

/-- The candidate list of one search round. -/
def candA (k : ℕ) (L P : List WS) : List (List WS) :=
  (subsetsUpTo k (L.filter fun e => !decide (e ∈ P))).filter (improving P)

def keyA (k : ℕ) (X : List WS) : ℕ := encFam k (X.map Prod.fst)

theorem searchStep_eq (k : ℕ) (L P : List WS) :
    searchStep k L P = match argminBy (keyA k) (candA k L P) with
      | none => P
      | some X => (P.filter fun f => !decide (f ∈ neighL X P)) ++ X := rfl

theorem candA_basic {m k : ℕ} {L P : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) :
    ∀ X ∈ candA k L P, X ⊆ L ∧ X.Nodup ∧ (∀ x ∈ X, x ∉ P) ∧ X.length ≤ k := by
  intro X hX
  have hLf : (L.filter fun e => !decide (e ∈ P)).Nodup := (rep_nodupL h).filter _
  unfold candA at hX
  rw [List.mem_filter, mem_subsetsUpTo hLf] at hX
  obtain ⟨⟨hs, hk⟩, -⟩ := hX
  have hsub : ∀ x ∈ X, x ∈ L ∧ x ∉ P := by
    intro x hx
    have := hs.subset (List.mem_reverse.2 hx)
    simpa using this
  refine ⟨fun x hx => (hsub x hx).1, ?_, fun x hx => (hsub x hx).2, hk⟩
  have := hs.nodup hLf
  simpa using this

theorem find_corr {m k : ℕ} {L P : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hm : m ≤ 9)
    (hP : P ⊆ L) (hPn : P.Nodup) (pred : Finset (Finset ℕ) → Bool)
    (hpred : ∀ X, pred X = true ↔ (X.card ≤ k ∧ HyperMatchDelay.Batching.IsMatching (absF L) X ∧
      hyperWeight (fun F => w F ^ 2) (hyperNeighbors X (absF P)) <
        hyperWeight (fun F => w F ^ 2) X)) :
    ((absF L \ absF P).powerset.toList.mergeSort
        (fun X Y => decide (Encodable.encode X ≤ Encodable.encode Y))).find? pred =
      (argminBy (keyA k) (candA k L P)).map absF := by
  have hL := rep_nodupL h
  set Lf := L.filter fun e => !decide (e ∈ P) with hLfdef
  have hLf : Lf.Nodup := hL.filter _
  have memLf : ∀ x, x ∈ Lf ↔ x ∈ L ∧ x ∉ P := by intro x; simp [Lf]
  -- predicate on lists
  have predX : ∀ X : List WS, X ⊆ L → X.Nodup →
      (pred (absF X) = true ↔ X.length ≤ k ∧ improving P X = true) := by
    intro X hX hXn
    have hN : neighL X P ⊆ L := fun x hx => hP (List.mem_of_mem_filter hx)
    have hNn : (neighL X P).Nodup := hPn.filter _
    rw [hpred, card_absF h hX hXn, ← neigh_absF h hX hP, hyperWeight_sq_absF h hN hNn,
      hyperWeight_sq_absF h hX hXn]
    unfold improving HyperMatchDelay.Batching.IsMatching
    rw [Bool.and_eq_true, pdisj_iff h hX,
      qlt_iff (hw2_spec _ (fun p hp => h.den p (hN hp))).1 (hw2_spec _ (fun p hp => h.den p (hX hp))).1]
    have hsub : absF X ⊆ absF L := by
      intro F hF; obtain ⟨p, hp, rfl⟩ := mem_absF.1 hF; exact mem_absF.2 ⟨p, hX hp, rfl⟩
    simp only [hsub, true_and]
  have keyX : ∀ X ∈ candA k L P, keyA k X = Encodable.encode (absF X) := by
    intro X hX
    obtain ⟨hXL, hXn, -, hk⟩ := candA_basic h X hX
    unfold keyA absF
    rw [encFam_eq, List.map_map]
    · rfl
    · rw [List.map_map]; exact nodup_map_toFinset h hXL hXn
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      exact ⟨(h.sorted p (hXL hp)).nodup, (h.len p (hXL hp)).trans hm⟩
    · simpa using hk
  have toB : ∀ X ∈ candA k L P,
      absF X ∈ (absF L \ absF P).powerset.toList.filter pred := by
    intro X hX
    obtain ⟨hXL, hXn, hXP, hk⟩ := candA_basic h X hX
    have himp : improving P X = true := (List.mem_filter.1 hX).2
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powerset]
    refine ⟨?_, (predX X hXL hXn).2 ⟨hk, himp⟩⟩
    intro F hF
    obtain ⟨p, hp, rfl⟩ := mem_absF.1 hF
    rw [Finset.mem_sdiff, mem_absF_iff h hP (hXL hp)]
    exact ⟨mem_absF.2 ⟨p, hXL hp, rfl⟩, hXP p hp⟩
  have fromB : ∀ Y ∈ (absF L \ absF P).powerset.toList.filter pred,
      ∃ X ∈ candA k L P, absF X = Y := by
    intro Y hY
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powerset] at hY
    obtain ⟨hYs, hYp⟩ := hY
    let X := (Lf.filter fun q => decide (q.1.toFinset ∈ Y)).reverse
    have hXL : X ⊆ L := fun x hx => by
      have := List.mem_of_mem_filter (List.mem_reverse.1 hx); exact ((memLf x).1 this).1
    have hXn : X.Nodup := List.nodup_reverse.2 (hLf.filter _)
    have habs : absF X = Y := by
      ext F
      rw [mem_absF]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have := List.mem_filter.1 (List.mem_reverse.1 hp)
        simpa using this.2
      · intro hF
        have hF' := hYs hF
        rw [Finset.mem_sdiff, mem_absF] at hF'
        obtain ⟨⟨p, hp, rfl⟩, hnP⟩ := hF'
        refine ⟨p, ?_, rfl⟩
        rw [List.mem_reverse, List.mem_filter, memLf]
        refine ⟨⟨hp, fun hpP => hnP (mem_absF.2 ⟨p, hpP, rfl⟩)⟩, by simpa using hF⟩
    refine ⟨X, ?_, habs⟩
    have hpr := (predX X hXL hXn).1 (habs ▸ hYp)
    unfold candA
    rw [List.mem_filter, mem_subsetsUpTo hLf]
    refine ⟨⟨?_, hpr.1⟩, hpr.2⟩
    simp only [X, List.reverse_reverse]
    exact List.filter_sublist
  rw [← argminBy_filter_eq_find? Encodable.encode _
    (fun a _ b _ hab => Encodable.encode_injective hab) pred]
  cases hA : argminBy (keyA k) (candA k L P) with
  | none =>
    rw [argminBy_none] at hA
    rw [Option.map_none, argminBy_none, List.eq_nil_iff_forall_not_mem]
    intro Y hY
    obtain ⟨X, hX, -⟩ := fromB Y hY
    rw [hA] at hX; simp at hX
  | some X =>
    obtain ⟨hXA, hXmin⟩ := argminBy_some _ _ X hA
    rw [Option.map_some]
    cases hB : argminBy Encodable.encode
        ((absF L \ absF P).powerset.toList.filter pred) with
    | none =>
      rw [argminBy_none] at hB
      have := toB X hXA; rw [hB] at this; simp at this
    | some Y =>
      obtain ⟨hYB, hYmin⟩ := argminBy_some _ _ Y hB
      obtain ⟨X', hX'A, rfl⟩ := fromB Y hYB
      have e1 := hYmin _ (toB X hXA)
      have e2 := hXmin X' hX'A
      rw [keyX X hXA, keyX X' hX'A] at e2
      rw [Encodable.encode_injective (le_antisymm e1 e2)]

theorem update_spec {m : ℕ} {L P X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (hP : P ⊆ L) (hPn : P.Nodup) (hX : X ⊆ L) (hXn : X.Nodup) (hXP : ∀ x ∈ X, x ∉ P) :
    let P' := (P.filter fun f => !decide (f ∈ neighL X P)) ++ X
    P' ⊆ L ∧ P'.Nodup ∧ absF P' = (absF P \ hyperNeighbors (absF X) (absF P)) ∪ absF X := by
  intro P'
  have hN : neighL X P ⊆ L := fun x hx => hP (List.mem_of_mem_filter hx)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hP (List.mem_of_mem_filter hx)
    · exact hX hx
  · refine List.Nodup.append (hPn.filter _) hXn ?_
    intro a ha hb
    exact hXP a hb (List.mem_of_mem_filter ha)
  · rw [absF_append, ← neigh_absF h hX hP]
    congr 1
    ext F
    rw [Finset.mem_sdiff]
    refine mem_absF_filter _ (fun F => F ∉ absF (neighL X P)) ?_ F
    intro p hp
    rw [mem_absF_iff h hN (hP hp)]
    simp

end C2



theorem hyperGreedyL_spec {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hm : m ≤ 9) :
    hyperGreedyL L ⊆ L ∧ (hyperGreedyL L).Nodup ∧
      absF (hyperGreedyL L) = hyperGreedy (absF L) w := by
  obtain ⟨hsel, hmap⟩ := C2.greedy_sort h hm
    (fun F H => decide (w H < w F ∨ (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H)))
    (fun F H => decide_eq_true_iff)
  have hmem : ∀ p ∈ selSort greedyLe L, p ∈ L := fun p hp => by
    rw [hsel, List.mem_mergeSort] at hp; exact hp
  obtain ⟨h1, h2, h3⟩ := C2.greedy_fold h _ hmem [] (List.nil_subset _) List.nodup_nil
  refine ⟨h1, h2, ?_⟩
  unfold hyperGreedyL hyperGreedy
  rw [h3, hmap, C2.absF_nil]

theorem hyperSearch_eq_squareSearch (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (fuel : ℕ)
    (P : Finset (Finset ℕ)) : hyperSearch E w fuel P = squareSearch 9 E w fuel P := by
  induction fuel generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [hyperSearch, squareSearch]
    simp only [ih]
    congr

theorem searchL_spec {m k fuel : ℕ} {L P : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w)
    (hm : m ≤ 9) (hP : P ⊆ L) (hPn : P.Nodup) :
    searchL k fuel L P ⊆ L ∧ (searchL k fuel L P).Nodup ∧
      absF (searchL k fuel L P) = squareSearch k (absF L) w fuel (absF P) := by
  induction fuel generalizing P with
  | zero => exact ⟨hP, hPn, rfl⟩
  | succ n ih =>
    have e1 : searchL k (n + 1) L P = searchL k n L (searchStep k L P) :=
      Function.iterate_succ_apply _ _ _
    rw [e1, squareSearch]
    split
    · rename_i heq
      rw [C2.find_corr (k := k) h hm hP hPn _ (fun X => by simp only [decide_eq_true_iff])] at heq
      have hA : argminBy (C2.keyA k) (C2.candA k L P) = none := Option.map_eq_none_iff.1 heq
      have hstep : searchStep k L P = P := by rw [C2.searchStep_eq, hA]
      have hfix : searchL k n L P = P := Function.iterate_fixed hstep n
      rw [hstep, hfix]
      exact ⟨hP, hPn, rfl⟩
    · rename_i Y heq
      rw [C2.find_corr (k := k) h hm hP hPn _ (fun X => by simp only [decide_eq_true_iff])] at heq
      obtain ⟨X, hA, rfl⟩ := Option.map_eq_some_iff.1 heq
      obtain ⟨hXL, hXn, hXP, -⟩ := C2.candA_basic h X (C2.argminBy_some _ _ X hA).1
      have hstep : searchStep k L P = (P.filter fun f => !decide (f ∈ neighL X P)) ++ X := by
        rw [C2.searchStep_eq, hA]
      obtain ⟨u1, u2, u3⟩ := C2.update_spec h hP hPn hXL hXn hXP
      rw [hstep, ← u3]
      exact ih u1 u2

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.PhaseII =====

/-! Correctness of the Phase II compatible repairs (fork C3). -/

namespace WeightedThreeSetPacking.Main.Impl
namespace C3

/-! ### Rationals -/

lemma qval_qadd {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) :
    qval (qadd x y) = qval x + qval y := by
  unfold qval qadd
  have : (0:ℝ) < x.2 := by exact_mod_cast hx
  have : (0:ℝ) < y.2 := by exact_mod_cast hy
  push_cast
  field_simp

lemma qadd_den {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qadd x y).2 :=
  Nat.mul_pos hx hy

lemma qval_qmul {x y : Q} : qval (qmul x y) = qval x * qval y := by
  unfold qval qmul; push_cast; rw [mul_div_mul_comm]

lemma qlt_iff {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) : qlt x y = true ↔ qval x < qval y := by
  unfold qlt qval
  have hx' : (0:ℝ) < x.2 := by exact_mod_cast hx
  have hy' : (0:ℝ) < y.2 := by exact_mod_cast hy
  rw [decide_eq_true_iff, div_lt_div_iff₀ hx' hy']
  exact_mod_cast Iff.rfl

lemma qval_qsub {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) (hle : qval y ≤ qval x) :
    qval (qsub x y) = qval x - qval y := by
  unfold qval qsub at *
  have hx' : (0:ℝ) < x.2 := by exact_mod_cast hx
  have hy' : (0:ℝ) < y.2 := by exact_mod_cast hy
  have h1 : y.1 * x.2 ≤ x.1 * y.2 := by
    rw [div_le_div_iff₀ hy' hx'] at hle; exact_mod_cast hle
  simp only
  rw [Nat.cast_sub h1]
  push_cast
  field_simp

lemma qval_nonneg (x : Q) : 0 ≤ qval x := by
  unfold qval; positivity

lemma hw_aux (X : List WS) (hX : ∀ p ∈ X, 0 < p.2.2) (acc : Q) (hacc : 0 < acc.2) :
    0 < (X.foldl (fun acc p => qadd acc p.2) acc).2 ∧
      qval (X.foldl (fun acc p => qadd acc p.2) acc) = qval acc + (X.map fun p => qval p.2).sum := by
  induction X generalizing acc with
  | nil => simpa using hacc
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ha := hX a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun p hp => hX p (by simp [hp])) (qadd acc a.2) (qadd_den hacc ha)
    refine ⟨h1, ?_⟩
    rw [h2, qval_qadd hacc ha]; ring

lemma hw_spec (X : List WS) (hX : ∀ p ∈ X, 0 < p.2.2) :
    0 < (hw X).2 ∧ qval (hw X) = (X.map fun p => qval p.2).sum := by
  have := hw_aux X hX qzero (by simp [qzero])
  simpa [hw, qzero, qval] using this

/-! ### Sets -/

lemma ldisj_iff (s t : List ℕ) : ldisj s t = true ↔ Disjoint s.toFinset t.toFinset := by
  unfold ldisj
  simp [List.all_eq_true, Finset.disjoint_left]

lemma sorted_eq {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (h : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  have n₁ : l₁.Nodup := h₁.imp ne_of_lt
  have n₂ : l₂.Nodup := h₂.imp ne_of_lt
  have hp : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup n₁ n₂).2 fun a => by
    rw [← List.mem_toFinset, h, List.mem_toFinset]
  exact hp.eq_of_pairwise (fun a b _ _ hab hba => absurd hba (lt_asymm hab)) h₁ h₂

lemma sublist_ext {α : Type} {l l₁ l₂ : List α} (hl : l.Nodup) (h₁ : l₁.Sublist l)
    (h₂ : l₂.Sublist l) (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction l generalizing l₁ l₂ with
  | nil => simp at h₁ h₂; simp [h₁, h₂]
  | cons a t ih =>
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ht := (List.nodup_cons.1 hl).2
    cases h₁ with
    | cons _ s₁ =>
      cases h₂ with
      | cons _ s₂ => exact ih ht s₁ s₂ h
      | cons_cons _ s₂ => exact absurd (s₁.subset ((h a).2 (by simp))) ha
    | cons_cons _ s₁ =>
      cases h₂ with
      | cons _ s₂ => exact absurd (s₂.subset ((h a).1 (by simp))) ha
      | cons_cons _ s₂ =>
        congr 1
        refine ih ht s₁ s₂ fun b => ?_
        have hb := h b
        constructor
        · intro hb1
          have hne : b ≠ a := fun e => ha (e ▸ s₁.subset hb1)
          simpa [hne] using hb.1 (by simp [hb1])
        · intro hb2
          have hne : b ≠ a := fun e => ha (e ▸ s₂.subset hb2)
          simpa [hne] using hb.2 (by simp [hb2])

/-! ### Local versions of small tool facts -/

lemma canon_spec' {l : List ℕ} (hl : l.Nodup) :
    (canon l).Pairwise (· < ·) ∧ (canon l).toFinset = l.toFinset ∧ (canon l).length = l.length := by
  have he : canon l = l.mergeSort (fun a b => decide (a ≤ b)) := by
    unfold canon
    apply selSort_eq_mergeSort _ _ hl
    · intro a _ b _; simp only [decide_eq_true_eq]; omega
    · intro a _ b _ c _ hab hbc; simp only [decide_eq_true_eq] at *; omega
    · intro a _ b _ hab hba; simp only [decide_eq_true_eq] at *; omega
  have hp := List.mergeSort_perm l (fun a b => decide (a ≤ b))
  rw [← he] at hp
  have hnd : (canon l).Nodup := hp.nodup_iff.2 hl
  have hs : (canon l).Pairwise (fun a b => decide (a ≤ b) = true) := by
    rw [he]
    exact List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  refine ⟨?_, ?_, hp.length_eq⟩
  · have := hs.and hnd
    exact this.imp fun ⟨h1, h2⟩ => by simp only [decide_eq_true_eq] at h1; omega
  · ext a; simp [hp.mem_iff]

lemma dedup_aux {α : Type} [DecidableEq α] (l : List α) : ∀ acc : List α, acc.Nodup →
    (l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).Nodup ∧
    ∀ a, a ∈ l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc ↔ a ∈ acc ∨ a ∈ l := by
  induction l with
  | nil => intro acc h; simp [h]
  | cons x t ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    split_ifs with hx
    · obtain ⟨h1, h2⟩ := ih acc hacc
      refine ⟨h1, fun a => ?_⟩
      rw [h2]; simp only [List.mem_cons]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hx
        · exact Or.inr h
    · have hn : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]; simp [hacc]; intro a ha e; exact hx (e ▸ ha)
      obtain ⟨h1, h2⟩ := ih _ hn
      refine ⟨h1, fun a => ?_⟩
      rw [h2]; simp only [List.mem_append, List.mem_cons, List.mem_singleton]
      tauto

lemma mem_dedupL' {α : Type} [DecidableEq α] {l : List α} {a : α} : a ∈ dedupL l ↔ a ∈ l := by
  unfold dedupL; rw [(dedup_aux l [] List.nodup_nil).2]; simp

lemma nodup_dedupL' {α : Type} [DecidableEq α] (l : List α) : (dedupL l).Nodup :=
  (dedup_aux l [] List.nodup_nil).1


/-! ### Representations and vertex sets -/

section Vert
variable {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ}

lemma rnodup (h : Rep m L w) : L.Nodup := List.Nodup.of_map _ h.nodup

lemma rinj (h : Rep m L w) {p q : WS} (hp : p ∈ L) (hq : q ∈ L)
    (e : p.1.toFinset = q.1.toFinset) : p = q :=
  List.inj_on_of_nodup_map h.nodup hp hq (sorted_eq (h.sorted p hp) (h.sorted q hq) e)

lemma mem_absF {X : List WS} {F : Finset ℕ} : F ∈ absF X ↔ ∃ p ∈ X, p.1.toFinset = F := by
  simp [absF]

lemma absF_subset {X Y : List WS} (hX : X ⊆ Y) : absF X ⊆ absF Y := by
  intro F hF; rw [mem_absF] at hF ⊢; obtain ⟨p, hp, e⟩ := hF; exact ⟨p, hX hp, e⟩

lemma map_phi_nodup (h : Rep m L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup) :
    (X.map fun p => p.1.toFinset).Nodup :=
  hXn.map_on fun p hp q hq e => rinj h (hX hp) (hX hq) e

lemma absF_card (h : Rep m L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup) :
    (absF X).card = X.length := by
  unfold absF; rw [List.toFinset_card_of_nodup (map_phi_nodup h hX hXn), List.length_map]

open Classical in
/-- The vertex set (in `{F // F ∈ absF L}`) of a list of members of `L`. -/
noncomputable def vset (L X : List WS) : Finset {F // F ∈ absF L} :=
  Finset.univ.filter fun u => ∃ p ∈ X, p.1.toFinset = u.1

lemma mem_vset {X : List WS} {u : {F // F ∈ absF L}} :
    u ∈ vset L X ↔ ∃ p ∈ X, p.1.toFinset = u.1 := by
  unfold vset; simp

lemma vset_nil : vset L [] = ∅ := by ext u; simp [mem_vset]

lemma exists_rep (u : {F // F ∈ absF L}) : ∃ p ∈ L, p.1.toFinset = u.1 := mem_absF.1 u.2

lemma mem_vset_iff (h : Rep m L w) {X : List WS} (hX : X ⊆ L) {p : WS} (hp : p ∈ L)
    {u : {F // F ∈ absF L}} (hu : p.1.toFinset = u.1) : u ∈ vset L X ↔ p ∈ X := by
  rw [mem_vset]
  constructor
  · rintro ⟨q, hq, e⟩
    rw [rinj h hp (hX hq) (hu.trans e.symm)]; exact hq
  · intro hpX; exact ⟨p, hpX, hu⟩

lemma vset_img {X : List WS} (hX : X ⊆ L) : (vset L X).image Subtype.val = absF X := by
  ext F
  simp only [Finset.mem_image, mem_vset, mem_absF]
  constructor
  · rintro ⟨u, ⟨p, hp, e⟩, rfl⟩; exact ⟨p, hp, e⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨_, mem_absF.2 ⟨p, hX hp, rfl⟩⟩, ⟨p, hp, rfl⟩, rfl⟩

lemma vset_inj (h : Rep m L w) {X Y : List WS} (hX : X ⊆ L) (hY : Y ⊆ L)
    (e : vset L X = vset L Y) : ∀ p, p ∈ X ↔ p ∈ Y := by
  intro p
  constructor
  · intro hp
    have := (mem_vset_iff h hX (hX hp) (u := ⟨_, mem_absF.2 ⟨p, hX hp, rfl⟩⟩) rfl).2 hp
    rw [e] at this; exact (mem_vset_iff h hY (hX hp) rfl).1 this
  · intro hp
    have := (mem_vset_iff h hY (hY hp) (u := ⟨_, mem_absF.2 ⟨p, hY hp, rfl⟩⟩) rfl).2 hp
    rw [← e] at this; exact (mem_vset_iff h hX (hY hp) rfl).1 this

lemma sum_vset (h : Rep m L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup)
    (f : Finset ℕ → ℝ) :
    ∑ u ∈ vset L X, f u.1 = (X.map fun p => f p.1.toFinset).sum := by
  rw [← Finset.sum_image (f := f) (g := Subtype.val) (fun a _ b _ e => Subtype.ext e),
    vset_img hX]
  unfold absF
  rw [List.sum_toFinset _ (map_phi_nodup h hX hXn), List.map_map]
  rfl

lemma card_vset (h : Rep m L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup) :
    (vset L X).card = X.length := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, vset_img hX, absF_card h hX hXn]

/-- The spec analysis. -/
noncomputable abbrev DD (L : List WS) (w : Finset ℕ → ℝ) (A : List WS) :=
  familyAnalysis (absF L) w (absF A)

lemma DD_A (A : List WS) : (DD L w A).A = vset L A := by
  ext u; simp [DD, familyAnalysis, mem_vset, mem_absF]

lemma mass_vset (h : Rep m L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup) (A : List WS) :
    mass (DD L w A) (vset L X) = qval (hw X) := by
  unfold mass
  rw [(hw_spec X fun p hp => h.den p (hX hp)).2]
  have := sum_vset h hX hXn w
  simp only [DD, familyAnalysis] at this ⊢
  rw [this]
  congr 1
  exact List.map_congr_left fun p hp => h.wt p (hX hp)

lemma neighL_sub (X A : List WS) : neighL X A ⊆ A := fun _ hp => (List.mem_filter.1 hp).1

lemma neighL_nodup {X A : List WS} (hA : A.Nodup) : (neighL X A).Nodup := hA.filter _

lemma neighbors_vset (h : Rep m L w) {X A : List WS} (hX : X ⊆ L) (hA : A ⊆ L) :
    neighbors (DD L w A) (vset L X) (DD L w A).A = vset L (neighL X A) := by
  ext u
  obtain ⟨p, hp, hu⟩ := exists_rep u
  rw [mem_vset_iff h (fun _ hq => hA (neighL_sub X A hq)) hp hu]
  classical
  simp only [neighbors, Finset.mem_filter]
  rw [DD_A, mem_vset_iff h hA hp hu, mem_vset_iff h hX hp hu]
  simp only [neighL, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, ldisj_iff]
  constructor
  · rintro ⟨hpA, hpX | ⟨x, hx, hne, hd⟩⟩
    · exact ⟨hpA, Or.inl hpX⟩
    · obtain ⟨q, hq, hqx⟩ := mem_vset.1 hx
      refine ⟨hpA, Or.inr ⟨q, hq, ?_⟩⟩
      rw [hu, hqx]; exact fun hd' => hd (hd'.symm)
  · rintro ⟨hpA, hpX | ⟨q, hq, hd⟩⟩
    · exact ⟨hpA, Or.inl hpX⟩
    · by_cases hqp : q = p
      · subst hqp; exact ⟨hpA, Or.inl hq⟩
      · refine ⟨hpA, Or.inr ⟨⟨_, mem_absF.2 ⟨q, hX hq, rfl⟩⟩, mem_vset.2 ⟨q, hq, rfl⟩, ?_, ?_⟩⟩
        · intro e
          apply hqp
          exact rinj h (hX hq) hp ((congrArg Subtype.val e).trans hu.symm)
        · rw [← hu]; exact fun hd' => hd hd'.symm

lemma gain_vset (h : Rep m L w) {X A : List WS} (hX : X ⊆ L) (hXn : X.Nodup) (hA : A ⊆ L)
    (hAn : A.Nodup) :
    gain (DD L w A) (vset L X) = qval (hw X) - qval (hw (neighL X A)) := by
  unfold gain
  rw [neighbors_vset h hX hA, mass_vset h hX hXn, mass_vset h (fun _ hq => hA (neighL_sub X A hq))
    (neighL_nodup hAn)]

end Vert

/-! ### Repair candidates -/

section Cands
variable {L A : List WS} {w : Finset ℕ → ℝ}

lemma pdisj_iff (X : List WS) :
    pdisj X = true ↔ ∀ a ∈ X, ∀ b ∈ X, a = b ∨ ldisj a.1 b.1 = true := by
  simp [pdisj, List.all_eq_true]

lemma vtx_mem {p : WS} (hp : p ∈ L) : p.1.toFinset ∈ absF L := mem_absF.2 ⟨p, hp, rfl⟩

lemma hw_den {X : List WS} (h : Rep 3 L w) (hX : X ⊆ L) : 0 < (hw X).2 :=
  (hw_spec X fun p hp => h.den p (hX hp)).1

lemma cand_props (h : Rep 3 L w) (hA : A ⊆ L) {X : List WS} (hXc : X ∈ repairCandsL L A) :
    X ⊆ L ∧ X.Nodup ∧ (∀ p ∈ X, p ∉ A) ∧ X ≠ [] ∧ X.length ≤ 3 ∧ pdisj X = true ∧
      qlt (hw (neighL X A)) (hw X) = true := by
  unfold repairCandsL at hXc
  rw [List.mem_filter] at hXc
  obtain ⟨hs, hpred⟩ := hXc
  have hl : (L.filter fun e => !decide (e ∈ A)).Nodup := (rnodup h).filter _
  rw [mem_subsetsUpTo hl] at hs
  obtain ⟨hsub, hlen⟩ := hs
  have hmem : ∀ p ∈ X, p ∈ L ∧ p ∉ A := by
    intro p hp
    have := hsub.subset (List.mem_reverse.2 hp)
    simpa using this
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hpred
  obtain ⟨⟨hne, hpd⟩, hq⟩ := hpred
  refine ⟨fun p hp => (hmem p hp).1, ?_, fun p hp => (hmem p hp).2, hne, hlen, hpd, hq⟩
  have := (hsub.nodup hl)
  simpa using this

lemma cand_inj (h : Rep 3 L w) (hA : A ⊆ L) {X Y : List WS} (hX : X ∈ repairCandsL L A)
    (hY : Y ∈ repairCandsL L A) (e : vset L X = vset L Y) : X = Y := by
  have hl : (L.filter fun e => !decide (e ∈ A)).Nodup := (rnodup h).filter _
  have hX' := (mem_subsetsUpTo hl).1 (List.mem_filter.1 hX).1
  have hY' := (mem_subsetsUpTo hl).1 (List.mem_filter.1 hY).1
  have hm := vset_inj h (cand_props h hA hX).1 (cand_props h hA hY).1 e
  have := sublist_ext hl hX'.1 hY'.1 (fun a => by simpa using hm a)
  simpa using this

lemma gain_pos_iff (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {X : List WS} (hX : X ⊆ L)
    (hXn : X.Nodup) :
    qlt (hw (neighL X A)) (hw X) = true ↔ 0 < gain (DD L w A) (vset L X) := by
  rw [gain_vset h hX hXn hA hAn, qlt_iff (hw_den h fun _ hq => hA (neighL_sub X A hq))
    (hw_den h hX), sub_pos]

lemma cand_spec (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {X : List WS}
    (hXc : X ∈ repairCandsL L A) : vset L X ∈ repairCandidates (DD L w A) := by
  obtain ⟨hX, hXn, hXA, hne, hlen, hpd, hq⟩ := cand_props h hA hXc
  simp only [repairCandidates, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_, ?_, (gain_pos_iff h hA hAn hX hXn).1 hq⟩
  · intro u hu
    obtain ⟨p, hp, hpu⟩ := mem_vset.1 hu
    rw [Finset.mem_sdiff, DD_A, mem_vset_iff h hA (hX hp) hpu]
    exact ⟨Finset.mem_univ _, hXA p hp⟩
  · intro u hu v hv huv hadj
    obtain ⟨p, hp, hpu⟩ := mem_vset.1 hu
    obtain ⟨q, hq', hqv⟩ := mem_vset.1 hv
    have hpq : p ≠ q := by
      rintro rfl; exact huv (Subtype.ext (hpu.symm.trans hqv))
    rcases (pdisj_iff X).1 hpd p hp q hq' with e | hd
    · exact hpq e
    · rw [ldisj_iff, hpu, hqv] at hd
      exact hadj.2 hd
  · rw [card_vset h hX hXn]; exact List.length_pos_iff.2 hne
  · rw [card_vset h hX hXn]; exact hlen

lemma cand_exists (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {S : Finset {F // F ∈ absF L}}
    (hS : S ∈ repairCandidates (DD L w A)) : ∃ X ∈ repairCandsL L A, vset L X = S := by
  classical
  simp only [repairCandidates, Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSsub, hind, hc1, hc3, hgain⟩ := hS
  set l := L.filter fun e => !decide (e ∈ A) with hl_def
  have hl : l.Nodup := (rnodup h).filter _
  set X := (l.filter fun p => decide (p.1.toFinset ∈ S.image Subtype.val)).reverse with hX_def
  have hXl : X ⊆ L := by
    intro p hp
    rw [hX_def, List.mem_reverse, List.mem_filter, hl_def, List.mem_filter] at hp
    exact hp.1.1
  have hXn : X.Nodup := by
    rw [hX_def, List.nodup_reverse]; exact hl.filter _
  have hvs : vset L X = S := by
    ext u
    obtain ⟨p, hp, hpu⟩ := exists_rep u
    rw [mem_vset_iff h hXl hp hpu, hX_def, List.mem_reverse, List.mem_filter, hl_def,
      List.mem_filter]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, _⟩, v, hv, hvp⟩
      have : v = u := Subtype.ext (hvp.trans hpu)
      exact this ▸ hv
    · intro hu
      refine ⟨⟨hp, ?_⟩, u, hu, hpu.symm⟩
      intro hpA
      have := hSsub hu
      rw [Finset.mem_sdiff, DD_A, mem_vset_iff h hA hp hpu] at this
      exact this.2 hpA
  refine ⟨X, ?_, hvs⟩
  have hlenX : X.length = S.card := by rw [← card_vset h hXl hXn, hvs]
  unfold repairCandsL
  rw [List.mem_filter, mem_subsetsUpTo hl]
  refine ⟨⟨by rw [hX_def, List.reverse_reverse]; exact List.filter_sublist, by omega⟩, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e; rw [e] at hlenX; simp at hlenX; omega
  · rw [pdisj_iff]
    intro a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      rw [ldisj_iff]
      have hua : (⟨_, vtx_mem (hXl ha)⟩ : {F // F ∈ absF L}) ∈ S := by
        rw [← hvs]; exact mem_vset.2 ⟨a, ha, rfl⟩
      have hub : (⟨_, vtx_mem (hXl hb)⟩ : {F // F ∈ absF L}) ∈ S := by
        rw [← hvs]; exact mem_vset.2 ⟨b, hb, rfl⟩
      have hne : (⟨_, vtx_mem (hXl ha)⟩ : {F // F ∈ absF L}) ≠ ⟨_, vtx_mem (hXl hb)⟩ := by
        intro e; exact hab (rinj h (hXl ha) (hXl hb) (congrArg Subtype.val e))
      have := hind _ hua _ hub hne
      by_contra hd
      exact this ⟨hne, hd⟩
  · rw [gain_pos_iff h hA hAn hXl hXn, hvs]; exact hgain

end Cands

/-! ### Ground unions and representatives -/

section Reps
variable {L A : List WS} {w : Finset ℕ → ℝ}

lemma flat_nodup (h : Rep 3 L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup)
    (hpd : pdisj X = true) : (X.flatMap Prod.fst).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun p hp => (h.sorted p (hX hp)).imp ne_of_lt, hXn.pairwise_of_forall_ne ?_⟩
  intro a ha b hb hab
  rcases (pdisj_iff X).1 hpd a ha b hb with e | hd
  · exact absurd e hab
  · rw [ldisj_iff, List.disjoint_toFinset_iff_disjoint] at hd; exact hd

lemma mem_flat_toFinset {X : List WS} {a : ℕ} :
    a ∈ (X.flatMap Prod.fst).toFinset ↔ ∃ p ∈ X, a ∈ p.1 := by
  simp

lemma gu_props (h : Rep 3 L w) (hA : A ⊆ L) {X : List WS} (hXc : X ∈ repairCandsL L A) :
    (groundUnionL X).Pairwise (· < ·) ∧
      (groundUnionL X).toFinset = (X.flatMap Prod.fst).toFinset ∧
      groundUnionL X ≠ [] ∧ (groundUnionL X).length ≤ 9 := by
  obtain ⟨hX, hXn, -, hne, hlen, hpd, -⟩ := cand_props h hA hXc
  obtain ⟨h1, h2, h3⟩ := canon_spec' (flat_nodup h hX hXn hpd)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro e
    have h0 : (groundUnionL X).length = 0 := by rw [e]; rfl
    have h0' : (X.flatMap Prod.fst).length = 0 := by rw [← h3]; exact h0
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil X hne
    have hpos : 0 < p.1.length := List.length_pos_iff.2 (h.ne p (hX hp))
    have h5 : p.1.length ≤ (X.map fun a => a.1.length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    have h6 : (X.flatMap Prod.fst).length = (X.map fun a => a.1.length).sum := by
      simp [List.length_flatMap]
    omega
  · unfold groundUnionL
    rw [h3, List.length_flatMap]
    have := List.sum_le_card_nsmul (X.map fun a => a.1.length) 3
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact h.len p (hX hp))
    simp at this
    nlinarith

lemma gu_vset (h : Rep 3 L w) (hA : A ⊆ L) {X : List WS} (hXc : X ∈ repairCandsL L A) :
    groundUnion Subtype.val (vset L X) = (groundUnionL X).toFinset := by
  rw [(gu_props h hA hXc).2.1]
  ext a
  rw [mem_flat_toFinset]
  unfold groundUnion
  simp only [Finset.mem_biUnion, mem_vset]
  constructor
  · rintro ⟨u, ⟨p, hp, e⟩, ha⟩; exact ⟨p, hp, by rw [← List.mem_toFinset, e]; exact ha⟩
  · rintro ⟨p, hp, ha⟩
    exact ⟨⟨_, vtx_mem ((cand_props h hA hXc).1 hp)⟩, ⟨p, hp, rfl⟩, List.mem_toFinset.2 ha⟩

lemma gainLt_iff (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {X Y : List WS} (hX : X ⊆ L)
    (hXn : X.Nodup) (hY : Y ⊆ L) (hYn : Y.Nodup) :
    gainLt A X Y = true ↔ gain (DD L w A) (vset L X) < gain (DD L w A) (vset L Y) := by
  have hNX : neighL X A ⊆ L := fun _ hq => hA (neighL_sub X A hq)
  have hNY : neighL Y A ⊆ L := fun _ hq => hA (neighL_sub Y A hq)
  unfold gainLt
  rw [gain_vset h hX hXn hA hAn, gain_vset h hY hYn hA hAn,
    qlt_iff (qadd_den (hw_den h hX) (hw_den h hNY)) (qadd_den (hw_den h hY) (hw_den h hNX)),
    qval_qadd (hw_den h hX) (hw_den h hNY), qval_qadd (hw_den h hY) (hw_den h hNX)]
  constructor <;> intro hh <;> linarith

lemma key_eq (h : Rep 3 L w) {X : List WS} (hX : X ⊆ L) (hXn : X.Nodup) (hlen : X.length ≤ 3) :
    encFam 3 (X.map Prod.fst) = Encodable.encode ((vset L X).image Subtype.val) := by
  rw [vset_img hX, encFam_eq]
  · unfold absF; rw [List.map_map]; rfl
  · rw [List.map_map]; exact map_phi_nodup h hX hXn
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    exact ⟨(h.sorted p (hX hp)).imp ne_of_lt, (h.len p (hX hp)).trans (by norm_num)⟩
  · simpa using hlen

lemma cands_nodup (h : Rep 3 L w) : (repairCandsL L A).Nodup := by
  unfold repairCandsL
  exact (nodup_subsetsUpTo ((rnodup h).filter _)).filter _

/-- The sorted candidate list of a union, transported to vertex sets. -/
lemma sort_corr (h : Rep 3 L w) (hA : A ⊆ L) (cl : List (List WS))
    (hcl : ∀ X ∈ cl, X ∈ repairCandsL L A) (hcln : cl.Nodup)
    (spl : List (Finset {F // F ∈ absF L})) (hspl : spl.Nodup)
    (hmem : ∀ S, S ∈ spl ↔ ∃ X ∈ cl, vset L X = S) :
    (selSort (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst))) cl).map
        (vset L) =
      spl.mergeSort (fun X Y => decide (Encodable.encode (X.image Subtype.val) ≤
        Encodable.encode (Y.image Subtype.val))) := by
  have hc := fun X (hX : X ∈ cl) => cand_props h hA (hcl X hX)
  have hkey : ∀ X ∈ cl, encFam 3 (X.map Prod.fst) =
      Encodable.encode ((vset L X).image Subtype.val) :=
    fun X hX => key_eq h (hc X hX).1 (hc X hX).2.1 (hc X hX).2.2.2.2.1
  have hinj : ∀ S T : Finset {F // F ∈ absF L},
      Encodable.encode (S.image Subtype.val) = Encodable.encode (T.image Subtype.val) → S = T :=
    fun S T e => Finset.image_injective Subtype.val_injective (Encodable.encode_injective e)
  rw [selSort_eq_mergeSort]
  · apply List.Perm.eq_of_pairwise (le := fun S T => decide (Encodable.encode
      (S.image Subtype.val) ≤ Encodable.encode (T.image Subtype.val)) = true)
    · intro a b _ _ hab hba
      simp only [decide_eq_true_eq] at hab hba
      exact hinj a b (le_antisymm hab hba)
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_mergeSort ?_ ?_ cl)
      · intro a b ha hb hab
        rw [(List.mergeSort_perm _ _).mem_iff] at ha hb
        simp only [decide_eq_true_eq] at hab ⊢
        rw [← hkey a ha, ← hkey b hb]; exact hab
      · intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega
      · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    · exact List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) spl
    · refine ((List.mergeSort_perm _ _).map _).trans ?_
      refine List.Perm.trans ?_ (List.mergeSort_perm _ _).symm
      refine (List.perm_ext_iff_of_nodup ?_ hspl).2 ?_
      · exact hcln.map_on fun X hX Y hY e =>
          cand_inj h hA (hcl X hX) (hcl Y hY) e
      · intro S; rw [hmem S, List.mem_map]
  · exact hcln
  · intro a _ b _; simp only [decide_eq_true_eq]; omega
  · intro a _ b _ c _ hab hbc; simp only [decide_eq_true_eq] at *; omega
  · intro a ha b hb hab hba
    simp only [decide_eq_true_eq] at hab hba
    have e := le_antisymm hab hba
    rw [hkey a ha, hkey b hb] at e
    exact cand_inj h hA (hcl a ha) (hcl b hb) (hinj _ _ e)

lemma foldl_corr (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) (sl : List (List WS))
    (hsl : ∀ X ∈ sl, X ∈ repairCandsL L A) (b : List WS) (hb : b ⊆ L) (hbn : b.Nodup)
    (f : Finset {F // F ∈ absF L} → Finset {F // F ∈ absF L} → Finset {F // F ∈ absF L})
    (hf : ∀ S T, (gain (DD L w A) S < gain (DD L w A) T → f S T = T) ∧
      (¬ gain (DD L w A) S < gain (DD L w A) T → f S T = S)) :
    (sl.map (vset L)).foldl f (vset L b) =
      vset L (sl.foldl (fun best X => if gainLt A best X then X else best) b) := by
  induction sl generalizing b with
  | nil => rfl
  | cons x t ih =>
    have hx := cand_props h hA (hsl x (by simp))
    simp only [List.map_cons, List.foldl_cons]
    by_cases hg : gainLt A b x = true
    · rw [(hf _ _).1 ((gainLt_iff h hA hAn hb hbn hx.1 hx.2.1).1 hg), if_pos hg]
      exact ih (fun X hX => hsl X (by simp [hX])) x hx.1 hx.2.1
    · rw [(hf _ _).2 (fun hh => hg ((gainLt_iff h hA hAn hb hbn hx.1 hx.2.1).2 hh)), if_neg hg]
      exact ih (fun X hX => hsl X (by simp [hX])) b hb hbn

lemma foldl_mem (sl : List (List WS)) (S : List (List WS)) (hsl : ∀ X ∈ sl, X ∈ S) (b : List WS)
    (hb : b ∈ S) : sl.foldl (fun best X => if gainLt A best X then X else best) b ∈ S := by
  induction sl generalizing b with
  | nil => exact hb
  | cons x t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih (fun X hX => hsl X (by simp [hX])) x (hsl x (by simp))
    · exact ih (fun X hX => hsl X (by simp [hX])) b hb

end Reps

section Reps2
variable {L A : List WS} {w : Finset ℕ → ℝ}

lemma sel_eq (h : Rep 3 L w) (hA : A ⊆ L) (cl : List (List WS))
    (hcl : ∀ X ∈ cl, X ∈ repairCandsL L A) (hcln : cl.Nodup) :
    selSort (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst))) cl =
      cl.mergeSort (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst))) := by
  have hc := fun X (hX : X ∈ cl) => cand_props h hA (hcl X hX)
  have hkey : ∀ X ∈ cl, encFam 3 (X.map Prod.fst) =
      Encodable.encode ((vset L X).image Subtype.val) :=
    fun X hX => key_eq h (hc X hX).1 (hc X hX).2.1 (hc X hX).2.2.2.2.1
  apply selSort_eq_mergeSort _ _ hcln
  · intro a _ b _; simp only [decide_eq_true_eq]; omega
  · intro a _ b _ c _ hab hbc; simp only [decide_eq_true_eq] at *; omega
  · intro a ha b hb hab hba
    simp only [decide_eq_true_eq] at hab hba
    have e := le_antisymm hab hba
    rw [hkey a ha, hkey b hb] at e
    exact cand_inj h hA (hcl a ha) (hcl b hb)
      (Finset.image_injective Subtype.val_injective (Encodable.encode_injective e))

lemma neighL_nil (A : List WS) : neighL [] A = [] := by
  unfold neighL; simp

lemma gain_nil (A : List WS) : gain (DD L w A) (vset L []) = 0 := by
  rw [vset_nil]; unfold gain mass neighbors; simp

lemma rep_corr (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {Y : List WS}
    (hY : Y ∈ repairCandsL L A) :
    representative (DD L w A) Subtype.val (groundUnionL Y).toFinset =
        vset L (representativeL L A (groundUnionL Y)) ∧
      representativeL L A (groundUnionL Y) ∈ repairCandsL L A ∧
      groundUnionL (representativeL L A (groundUnionL Y)) = groundUnionL Y := by
  classical
  set U := groundUnionL Y with hU
  set cl := (repairCandsL L A).filter fun X => decide (groundUnionL X = U) with hcl_def
  have hcl : ∀ X ∈ cl, X ∈ repairCandsL L A := fun X hX => (List.mem_filter.1 hX).1
  have hcln : cl.Nodup := (cands_nodup h).filter _
  have hYcl : Y ∈ cl := List.mem_filter.2 ⟨hY, by simp [hU]⟩
  have hUs := (gu_props h hA hY).1
  constructor
  · unfold representative representativeL
    rw [← hcl_def, ← sort_corr h hA cl hcl hcln _ ?_ ?_]
    · rw [show (∅ : Finset {F // F ∈ absF L}) = vset L [] from vset_nil.symm]
      refine foldl_corr h hA hAn _ ?_ [] (by simp) List.nodup_nil _ ?_
      · intro X hX
        rw [sel_eq h hA cl hcl hcln, (List.mergeSort_perm _ _).mem_iff] at hX
        exact hcl X hX
      · intro S T
        exact ⟨fun hh => if_pos hh, fun hh => if_neg hh⟩
    · exact (Finset.nodup_toList _).filter _
    · intro S
      simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
      constructor
      · rintro ⟨hS, hgu⟩
        obtain ⟨X, hX, rfl⟩ := cand_exists h hA hAn hS
        refine ⟨X, List.mem_filter.2 ⟨hX, ?_⟩, rfl⟩
        rw [gu_vset h hA hX] at hgu
        simp only [decide_eq_true_eq]
        exact sorted_eq (gu_props h hA hX).1 hUs hgu
      · rintro ⟨X, hX, rfl⟩
        have hX' := List.mem_filter.1 hX
        simp only [decide_eq_true_eq] at hX'
        refine ⟨cand_spec h hA hAn hX'.1, ?_⟩
        rw [gu_vset h hA hX'.1, hX'.2]
  · have hmem : representativeL L A U ∈ cl := by
      unfold representativeL
      rw [← hcl_def, sel_eq h hA cl hcl hcln]
      have hperm := List.mergeSort_perm cl
        (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst)))
      obtain ⟨x, t, hxt⟩ : ∃ x t, cl.mergeSort
          (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst))) = x :: t := by
        cases hm : cl.mergeSort
          (fun X Y => decide (encFam 3 (X.map Prod.fst) ≤ encFam 3 (Y.map Prod.fst))) with
        | nil => rw [hm] at hperm; exact absurd (hperm.mem_iff.2 hYcl) (by simp)
        | cons x t => exact ⟨x, t, rfl⟩
      rw [hxt] at hperm ⊢
      have hxc : x ∈ cl := hperm.mem_iff.1 (by simp)
      have hx := cand_props h hA (hcl x hxc)
      have hg : gainLt A [] x = true := by
        rw [gainLt_iff h hA hAn (by simp) List.nodup_nil hx.1 hx.2.1, gain_nil]
        exact (gain_pos_iff h hA hAn hx.1 hx.2.1).1 hx.2.2.2.2.2.2
      simp only [List.foldl_cons, if_pos hg]
      exact foldl_mem t cl (fun X hX => hperm.mem_iff.1 (by simp [hX])) x hxc
    have := List.mem_filter.1 hmem
    simp only [decide_eq_true_eq] at this
    exact this

end Reps2

/-! ### The auxiliary family -/

section Aux
variable {L A : List WS} {w : Finset ℕ → ℝ}

lemma aux_mem {q : WS} (hq : q ∈ auxL L A) :
    ∃ Y ∈ repairCandsL L A, q = (groundUnionL Y, gainQ A (representativeL L A (groundUnionL Y))) := by
  unfold auxL at hq
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hq
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 (mem_dedupL'.1 hU)
  exact ⟨Y, hY, rfl⟩

lemma aux_fst (L A : List WS) :
    (auxL L A).map Prod.fst = dedupL ((repairCandsL L A).map groundUnionL) := by
  unfold auxL; rw [List.map_map]; exact List.map_id' _

lemma rep_gain (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {Y : List WS}
    (hY : Y ∈ repairCandsL L A) :
    0 < (gainQ A (representativeL L A (groundUnionL Y))).1 ∧
    0 < (gainQ A (representativeL L A (groundUnionL Y))).2 ∧
    auxiliaryWeight (DD L w A) Subtype.val (groundUnionL Y).toFinset =
      qval (gainQ A (representativeL L A (groundUnionL Y))) := by
  obtain ⟨hr1, hr2, -⟩ := rep_corr h hA hAn hY
  set R := representativeL L A (groundUnionL Y)
  obtain ⟨hR, hRn, -, -, -, -, hq⟩ := cand_props h hA hr2
  have hN : neighL R A ⊆ L := fun _ hq => hA (neighL_sub R A hq)
  have hq' := hq
  unfold qlt at hq'
  simp only [decide_eq_true_eq] at hq'
  refine ⟨Nat.sub_pos_of_lt hq', Nat.mul_pos (hw_den h hR) (hw_den h hN), ?_⟩
  unfold auxiliaryWeight
  rw [hr1, gain_vset h hR hRn hA hAn]
  unfold gainQ
  rw [qval_qsub (hw_den h hR) (hw_den h hN)
    ((qlt_iff (hw_den h hN) (hw_den h hR)).1 hq).le]

lemma aux_rep (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) :
    Rep 9 (auxL L A) (auxiliaryWeight (DD L w A) Subtype.val) where
  sorted p hp := by
    obtain ⟨Y, hY, rfl⟩ := aux_mem hp; exact (gu_props h hA hY).1
  nodup := by rw [aux_fst]; exact nodup_dedupL' _
  ne p hp := by
    obtain ⟨Y, hY, rfl⟩ := aux_mem hp; exact (gu_props h hA hY).2.2.1
  len p hp := by
    obtain ⟨Y, hY, rfl⟩ := aux_mem hp; exact (gu_props h hA hY).2.2.2
  num p hp := by
    obtain ⟨Y, hY, rfl⟩ := aux_mem hp; exact (rep_gain h hA hAn hY).1
  den p hp := by
    obtain ⟨Y, hY, rfl⟩ := aux_mem hp; exact (rep_gain h hA hAn hY).2.1
  wt p hp := by
    obtain ⟨Y, hY, rfl⟩ := aux_mem hp; exact (rep_gain h hA hAn hY).2.2

lemma aux_absF (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) :
    absF (auxL L A) = auxiliaryFamily (DD L w A) Subtype.val := by
  ext F
  rw [mem_absF]
  unfold auxiliaryFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨Y, hY, rfl⟩ := aux_mem hq
    exact ⟨_, cand_spec h hA hAn hY, gu_vset h hA hY⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨Y, hY, rfl⟩ := cand_exists h hA hAn hS
    refine ⟨(groundUnionL Y, gainQ A (representativeL L A (groundUnionL Y))), ?_,
      (gu_vset h hA hY).symm⟩
    unfold auxL
    exact List.mem_map.2 ⟨_, mem_dedupL'.2 (List.mem_map.2 ⟨Y, hY, rfl⟩), rfl⟩

end Aux

/-! ### Scaled Berman -/

section SB
variable {m : ℕ} {M : List WS} {w : Finset ℕ → ℝ}

lemma floor_natdiv (a k : ℕ) : ⌊((a:ℝ) / (k:ℝ))⌋ = ((a / k : ℕ) : ℤ) := by
  rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]

lemma sum_absF (h : Rep m M w) {X : List WS} (hX : X ⊆ M) (hXn : X.Nodup) :
    ∑ F ∈ absF X, w F = qval (hw X) := by
  unfold absF
  rw [List.sum_toFinset _ (map_phi_nodup h hX hXn), List.map_map,
    (hw_spec X fun p hp => h.den p (hX hp)).2]
  congr 1
  exact List.map_congr_left fun p hp => h.wt p (hX hp)

lemma scaled_eq (n a b W1 W2 : ℕ) (hb : 0 < b) (hW2 : 0 < W2) :
    ((⌊(11 * (n:ℝ)) / ((W1:ℝ) / W2) * ((a:ℝ) / b)⌋ : ℤ) : ℝ) =
      (((11 * n * a * W2) / (W1 * b) : ℕ) : ℝ) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hW2' : (0:ℝ) < W2 := by exact_mod_cast hW2
  have : (11 * (n:ℝ)) / ((W1:ℝ) / W2) * ((a:ℝ) / b) =
      ((11 * n * a * W2 : ℕ) : ℝ) / ((W1 * b : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos W1 with h0 | h0
    · subst h0; simp
    · have : (0:ℝ) < W1 := by exact_mod_cast h0
      push_cast
      field_simp
  rw [this, floor_natdiv]
  push_cast; rfl

end SB

section SB2
variable {M : List WS} {w : Finset ℕ → ℝ}

lemma sb_spec (hM : Rep 9 M w) :
    absF (scaledBermanL M) = scaledBermanFueled (absF M) w ∧
      (∀ p ∈ scaledBermanL M, ∃ q ∈ M, q.1 = p.1) ∧ ((scaledBermanL M).map Prod.fst).Nodup := by
  by_cases hM0 : M = []
  · subst hM0
    simp [scaledBermanL, scaledBermanFueled, absF]
  have hE : absF M ≠ ∅ := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil M hM0
    exact Finset.ne_empty_of_mem (mem_absF.2 ⟨p, hp, rfl⟩)
  obtain ⟨hG, hGn, hGa⟩ := hyperGreedyL_spec hM le_rfl
  have hcard : (absF M).card = M.length := absF_card hM (fun _ h => h) (rnodup hM)
  have hW : hyperWeight w (hyperGreedy (absF M) w) = qval (hw (hyperGreedyL M)) := by
    rw [← hGa]; exact sum_absF hM hG hGn
  have hWd : 0 < (hw (hyperGreedyL M)).2 := (hw_spec _ fun p hp => hM.den p (hG hp)).1
  set W := hw (hyperGreedyL M) with hWdef
  set sc : WS → ℕ := fun F => (11 * M.length * F.2.1 * W.2) / (W.1 * F.2.2) with hsc
  set scF : Finset ℕ → ℝ := fun F =>
    (⌊(11 * (absF M).card : ℝ) / hyperWeight w (hyperGreedy (absF M) w) * w F⌋ : ℝ) with hscF
  have hscp : ∀ p ∈ M, scF p.1.toFinset = sc p := by
    intro p hp
    simp only [hscF, hsc]
    rw [hW, hM.wt p hp, hcard]
    unfold qval
    exact scaled_eq _ _ _ _ _ (hM.den p hp) hWd
  set S := (M.filter fun F => decide (0 < sc F)).map fun F => (F.1, ((sc F, 1) : Q)) with hS
  have hSmem : ∀ p ∈ S, ∃ F ∈ M, 0 < sc F ∧ p = (F.1, ((sc F, 1) : Q)) := by
    intro p hp
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_filter, decide_eq_true_eq] at hF
    exact ⟨F, hF.1, hF.2, rfl⟩
  have hSfst : S.map Prod.fst = (M.filter fun F => decide (0 < sc F)).map Prod.fst := by
    rw [hS, List.map_map]; rfl
  have hSrep : Rep 9 S scF := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨F, hF, -, rfl⟩ := hSmem p hp; exact hM.sorted F hF
    · rw [hSfst]; exact hM.nodup.sublist (List.filter_sublist.map _)
    · intro p hp; obtain ⟨F, hF, -, rfl⟩ := hSmem p hp; exact hM.ne F hF
    · intro p hp; obtain ⟨F, hF, -, rfl⟩ := hSmem p hp; exact hM.len F hF
    · intro p hp; obtain ⟨F, hF, h0, rfl⟩ := hSmem p hp; exact h0
    · intro p hp; obtain ⟨F, hF, -, rfl⟩ := hSmem p hp; exact Nat.one_pos
    · intro p hp; obtain ⟨F, hF, -, rfl⟩ := hSmem p hp
      rw [hscp F hF]; unfold qval; simp
  have hSabs : absF S = (absF M).filter fun F => 0 < scF F := by
    ext G
    rw [Finset.mem_filter, mem_absF, mem_absF]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨F, hF, h0, rfl⟩ := hSmem p hp
      refine ⟨⟨F, hF, rfl⟩, ?_⟩
      rw [hscp F hF]; exact_mod_cast h0
    · rintro ⟨⟨F, hF, rfl⟩, h0⟩
      rw [hscp F hF] at h0
      refine ⟨(F.1, ((sc F, 1) : Q)), List.mem_map.2 ⟨F, ?_, rfl⟩, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hF, by exact_mod_cast h0⟩
  have hL : scaledBermanL M = searchL 9 (121 * M.length ^ 3 + 1) S (hyperGreedyL S) := by
    rw [scaledBermanL, if_neg (by simpa using hM0)]
  have hR : scaledBermanFueled (absF M) w =
      hyperSearch ((absF M).filter fun F => 0 < scF F) scF (121 * (absF M).card ^ 3 + 1)
        (hyperGreedy ((absF M).filter fun F => 0 < scF F) scF) := by
    rw [scaledBermanFueled, if_neg hE]
  obtain ⟨hG', hG'n, hG'a⟩ := hyperGreedyL_spec hSrep le_rfl
  obtain ⟨hR1, hR2, hR3⟩ := searchL_spec (k := 9) (fuel := 121 * M.length ^ 3 + 1) hSrep le_rfl
    hG' hG'n
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, hR, hR3, hG'a, hSabs, hyperSearch_eq_squareSearch, hcard]
  · intro p hp
    rw [hL] at hp
    obtain ⟨F, hF, -, rfl⟩ := hSmem p (hR1 hp)
    exact ⟨F, hF, rfl⟩
  · rw [hL]
    refine hR2.map_on fun x hx y hy e => ?_
    have hSn : (S.map Prod.fst).Nodup := hSrep.nodup
    exact List.inj_on_of_nodup_map hSn (hR1 hx) (hR1 hy) e

end SB2

/-! ### Matchings are preserved -/

abbrev PD (P : Finset (Finset ℕ)) : Prop := (P : Set (Finset ℕ)).PairwiseDisjoint id

lemma greedy_pd (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : PD (hyperGreedy E w) := by
  unfold hyperGreedy
  suffices H : ∀ (l : List (Finset ℕ)) (M : Finset (Finset ℕ)), PD M →
      PD (l.foldl HyperMatchDelay.Batching.greedyStep M) from H _ _ (by simp [PD])
  intro l
  induction l with
  | nil => intro M hM; exact hM
  | cons e t ih =>
    intro M hM
    simp only [List.foldl_cons]
    apply ih
    unfold HyperMatchDelay.Batching.greedyStep
    split_ifs with he
    · unfold PD; rw [Finset.coe_insert]
      exact hM.insert fun j hj _ => he j hj
    · exact hM

lemma search_pd (k : ℕ) (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (fuel : ℕ) :
    ∀ P, PD P → PD (squareSearch k E w fuel P) := by
  induction fuel with
  | zero => intro P hP; exact hP
  | succ n ih =>
    intro P hP
    rw [squareSearch]
    split
    · exact hP
    · rename_i X hX
      apply ih
      have hpred := List.find?_some hX
      simp only [decide_eq_true_eq] at hpred
      have hXm : PD X := hpred.2.1.2
      intro a ha b hb hab
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff] at ha hb
      have key : ∀ a, a ∈ P ∧ a ∉ hyperNeighbors X P → ∀ b ∈ X, Disjoint a b := by
        intro a ⟨haP, haN⟩ b hbX
        by_contra hd
        exact haN (Finset.mem_filter.2 ⟨haP, Or.inr ⟨b, hbX, hd⟩⟩)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hP ha.1 hb.1 hab
      · exact key a ha b hb
      · exact (key b hb a ha).symm
      · exact hXm ha hb hab

lemma sbF_pd (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : PD (scaledBermanFueled E w) := by
  rw [scaledBermanFueled]
  split_ifs
  · simp [PD]
  · dsimp only
    rw [hyperSearch_eq_squareSearch]
    exact search_pd _ _ _ _ _ (greedy_pd _ _)

/-! ### Assembly of `repairedL` -/

section Final
variable {L A : List WS} {w : Finset ℕ → ℝ}

/-- The selected repairs (as in `repairedL`). -/
def selL (L A : List WS) : List (List WS) :=
  (scaledBermanL (auxL L A)).map fun U => representativeL L A U.1

lemma repairedL_eq (L A : List WS) : repairedL L A =
    (A.filter fun a => !decide (a ∈ (selL L A).flatMap fun X => neighL X A)) ++
      (selL L A).flatMap id := rfl

lemma sbR_fst (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {p : WS}
    (hp : p ∈ scaledBermanL (auxL L A)) : ∃ Y ∈ repairCandsL L A, p.1 = groundUnionL Y := by
  obtain ⟨q, hq, e⟩ := (sb_spec (aux_rep h hA hAn)).2.1 p hp
  obtain ⟨Y, hY, rfl⟩ := aux_mem hq
  exact ⟨Y, hY, e.symm⟩

lemma selL_cand (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) {X : List WS} (hX : X ∈ selL L A) :
    X ∈ repairCandsL L A := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hX
  obtain ⟨Y, hY, e⟩ := sbR_fst h hA hAn hp
  rw [e]; exact (rep_corr h hA hAn hY).2.1

lemma selF_mem (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) (S : Finset {F // F ∈ absF L}) :
    S ∈ selectedRepairsFueled (DD L w A) Subtype.val ↔ ∃ X ∈ selL L A, vset L X = S := by
  unfold selectedRepairsFueled
  rw [← aux_absF h hA hAn, ← (sb_spec (aux_rep h hA hAn)).1, Finset.mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_absF.1 hF
    obtain ⟨Y, hY, e⟩ := sbR_fst h hA hAn hp
    refine ⟨representativeL L A p.1, List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩
    rw [e]; exact (rep_corr h hA hAn hY).1.symm
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hX
    obtain ⟨Y, hY, e⟩ := sbR_fst h hA hAn hp
    refine ⟨p.1.toFinset, mem_absF.2 ⟨p, hp, rfl⟩, ?_⟩
    rw [e]; exact (rep_corr h hA hAn hY).1

lemma repairedL_sub (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) : repairedL L A ⊆ L := by
  intro p hp
  rw [repairedL_eq, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hA (List.mem_filter.1 hp).1
  · obtain ⟨X, hX, hpX⟩ := List.mem_flatMap.1 hp
    exact (cand_props h hA (selL_cand h hA hAn hX)).1 hpX

lemma repairedPacking_eq (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) :
    repairedPackingFueled (DD L w A) Subtype.val = vset L (repairedL L A) := by
  ext u
  obtain ⟨p, hp, hpu⟩ := exists_rep u
  rw [mem_vset_iff h (repairedL_sub h hA hAn) hp hpu, repairedL_eq]
  simp only [repairedPackingFueled, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    id, List.mem_append, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
    decide_eq_false_iff_not, not_exists, not_and]
  rw [DD_A, mem_vset_iff h hA hp hpu]
  have hnb : ∀ S ∈ selectedRepairsFueled (DD L w A) Subtype.val,
      (u ∈ neighbors (DD L w A) S (vset L A) ↔
        ∃ X ∈ selL L A, vset L X = S ∧ p ∈ neighL X A) := by
    intro S hS
    obtain ⟨X, hX, rfl⟩ := (selF_mem h hA hAn S).1 hS
    have hXc := cand_props h hA (selL_cand h hA hAn hX)
    rw [← DD_A (L := L) (w := w) A, neighbors_vset h hXc.1 hA,
      mem_vset_iff h (fun _ hq => hA (neighL_sub X A hq)) hp hpu]
    constructor
    · intro hh; exact ⟨X, hX, rfl, hh⟩
    · rintro ⟨Y, hY, e, hh⟩
      have hYc := cand_props h hA (selL_cand h hA hAn hY)
      rw [cand_inj h hA (selL_cand h hA hAn hX) (selL_cand h hA hAn hY) e.symm]; exact hh
  constructor
  · rintro (⟨hpA, hno⟩ | ⟨S, hS, huS⟩)
    · left
      refine ⟨hpA, fun X hX hpX => hno (vset L X) ((selF_mem h hA hAn _).2 ⟨X, hX, rfl⟩) ?_⟩
      exact (hnb _ ((selF_mem h hA hAn _).2 ⟨X, hX, rfl⟩)).2 ⟨X, hX, rfl, hpX⟩
    · right
      obtain ⟨X, hX, rfl⟩ := (selF_mem h hA hAn S).1 hS
      have hXc := cand_props h hA (selL_cand h hA hAn hX)
      exact ⟨X, hX, (mem_vset_iff h hXc.1 hp hpu).1 huS⟩
  · rintro (⟨hpA, hno⟩ | ⟨X, hX, hpX⟩)
    · left
      refine ⟨hpA, fun S hS hu => ?_⟩
      obtain ⟨X, hX, -, hh⟩ := (hnb S hS).1 hu
      exact hno X hX hh
    · right
      have hXc := cand_props h hA (selL_cand h hA hAn hX)
      exact ⟨vset L X, (selF_mem h hA hAn _).2 ⟨X, hX, rfl⟩, (mem_vset_iff h hXc.1 hp hpu).2 hpX⟩

lemma repairedL_nodup (h : Rep 3 L w) (hA : A ⊆ L) (hAn : A.Nodup) : (repairedL L A).Nodup := by
  rw [repairedL_eq, List.nodup_append]
  refine ⟨hAn.filter _, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun X hX => (cand_props h hA (selL_cand h hA hAn hX)).2.1, ?_⟩
    unfold selL
    rw [List.pairwise_map]
    have hRn := (sb_spec (aux_rep h hA hAn)).2.2
    have hpw : (scaledBermanL (auxL L A)).Pairwise (fun p q => p.1 ≠ q.1) := by
      have := List.nodup_iff_pairwise_ne.1 hRn  -- placeholder name
      exact List.pairwise_map.1 this
    refine hpw.imp_of_mem fun {p q} hp hq hne => ?_
    obtain ⟨Y1, hY1, e1⟩ := sbR_fst h hA hAn hp
    obtain ⟨Y2, hY2, e2⟩ := sbR_fst h hA hAn hq
    have hpd := sbF_pd (auxiliaryFamily (DD L w A) Subtype.val) (auxiliaryWeight (DD L w A) Subtype.val)
    rw [← aux_absF h hA hAn, ← (sb_spec (aux_rep h hA hAn)).1] at hpd
    have hdisj : Disjoint p.1.toFinset q.1.toFinset := by
      refine hpd (Finset.mem_coe.2 (mem_absF.2 ⟨p, hp, rfl⟩))
        (Finset.mem_coe.2 (mem_absF.2 ⟨q, hq, rfl⟩)) ?_
      intro e
      apply hne
      rw [e1, e2] at e ⊢
      exact sorted_eq (gu_props h hA hY1).1 (gu_props h hA hY2).1 e
    intro x hx1 hx2
    obtain ⟨-, hr1, hg1⟩ := rep_corr h hA hAn hY1
    obtain ⟨-, hr2, hg2⟩ := rep_corr h hA hAn hY2
    rw [e1] at hx1 hdisj; rw [e2] at hx2 hdisj
    have hxL := (cand_props h hA hr1).1 hx1
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h.ne x hxL)
    have ha1 : a ∈ (groundUnionL Y1).toFinset := by
      rw [← hg1, (gu_props h hA hr1).2.1, mem_flat_toFinset]; exact ⟨x, hx1, ha⟩
    have ha2 : a ∈ (groundUnionL Y2).toFinset := by
      rw [← hg2, (gu_props h hA hr2).2.1, mem_flat_toFinset]; exact ⟨x, hx2, ha⟩
    exact Finset.disjoint_left.1 hdisj ha1 ha2
  · intro a ha b hb e
    subst e
    obtain ⟨X, hX, haX⟩ := List.mem_flatMap.1 hb
    exact (cand_props h hA (selL_cand h hA hAn hX)).2.2.1 a haX (List.mem_filter.1 ha).1

end Final

end C3

theorem repairedL_spec {L A : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) (hA : A ⊆ L)
    (hAn : A.Nodup) :
    repairedL L A ⊆ L ∧ (repairedL L A).Nodup ∧
      absF (repairedL L A) =
        (repairedPackingFueled (familyAnalysis (absF L) w (absF A)) Subtype.val).image
          Subtype.val := by
  refine ⟨C3.repairedL_sub h hA hAn, C3.repairedL_nodup h hA hAn, ?_⟩
  have := C3.repairedPacking_eq h hA hAn
  simp only [C3.DD] at this
  rw [this, C3.vset_img (C3.repairedL_sub h hA hAn)]

theorem coreL_spec {L : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) (fuel : ℕ) :
    coreL fuel L ⊆ L ∧ (coreL fuel L).Nodup ∧
      absF (coreL fuel L) = twoPhaseCoreFueled fuel (absF L) w := by
  obtain ⟨hG, hGn, hGa⟩ := hyperGreedyL_spec h (by norm_num)
  obtain ⟨hS, hSn, hSa⟩ := searchL_spec (k := 3 * s₀) (fuel := fuel) h (by norm_num) hG hGn
  obtain ⟨h1, h2, h3⟩ := repairedL_spec h hS hSn
  refine ⟨h1, h2, ?_⟩
  unfold coreL twoPhaseCoreFueled phaseOneFueled
  rw [h3, hSa, hGa]

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.Wrapper =====

/-! Correctness of Algorithm 2 and of the whole implementation (fork C4). -/

namespace WeightedThreeSetPacking.Main.Impl

namespace C4

theorem nodup_of_lt {s : List ℕ} (hs : s.Pairwise (· < ·)) : s.Nodup :=
  hs.imp (fun h => ne_of_lt h)

theorem eq_of_toFinset {s t : List ℕ} (hs : s.Pairwise (· < ·)) (ht : t.Pairwise (· < ·))
    (h : s.toFinset = t.toFinset) : s = t :=
  List.Perm.eq_of_pairwise (fun a _ _ _ hab hba => absurd (lt_trans hab hba) (lt_irrefl a)) hs ht
    (List.perm_of_nodup_nodup_toFinset_eq (nodup_of_lt hs) (nodup_of_lt ht) h)

theorem mem_absF {L : List WS} {s : Finset ℕ} : s ∈ absF L ↔ ∃ p ∈ L, p.1.toFinset = s := by
  simp [absF]

theorem rep_inj {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) {p q : WS}
    (hp : p ∈ L) (hq : q ∈ L) (e : p.1.toFinset = q.1.toFinset) : p = q :=
  List.inj_on_of_nodup_map h.nodup hp hq (eq_of_toFinset (h.sorted p hp) (h.sorted q hq) e)

theorem rep_nodup {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) : L.Nodup :=
  List.Nodup.of_map _ h.nodup

theorem rep_map_nodup {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) :
    (L.map fun p => p.1.toFinset).Nodup :=
  List.Nodup.map_on (fun _ hx _ hy e => rep_inj h hx hy e) (rep_nodup h)

theorem rep_sub {m : ℕ} {L X : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) (hX : X ⊆ L)
    (hXn : X.Nodup) : Rep m X w where
  sorted p hp := h.sorted p (hX hp)
  nodup := List.Nodup.map_on (fun _ hx _ hy e => List.inj_on_of_nodup_map h.nodup (hX hx) (hX hy) e) hXn
  ne p hp := h.ne p (hX hp)
  len p hp := h.len p (hX hp)
  num p hp := h.num p (hX hp)
  den p hp := h.den p (hX hp)
  wt p hp := h.wt p (hX hp)

theorem card_absF {m : ℕ} {L : List WS} {w : Finset ℕ → ℝ} (h : Rep m L w) :
    (absF L).card = L.length := by
  rw [absF, List.toFinset_card_of_nodup (rep_map_nodup h), List.length_map]

theorem qval_qadd {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) :
    qval (qadd x y) = qval x + qval y := by
  simp only [qval, qadd]
  have hx' : (x.2 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp

theorem hw_fold (X : List WS) (hX : ∀ p ∈ X, 0 < p.2.2) (acc : Q) (hacc : 0 < acc.2) :
    0 < (X.foldl (fun acc p => qadd acc p.2) acc).2 ∧
      qval (X.foldl (fun acc p => qadd acc p.2) acc) = qval acc + (X.map fun p => qval p.2).sum := by
  induction X generalizing acc with
  | nil => simp [hacc]
  | cons a t ih =>
    have ha := hX a (by simp)
    have h2 : 0 < (qadd acc a.2).2 := by simp only [qadd]; positivity
    obtain ⟨h1, h3⟩ := ih (fun p hp => hX p (by simp [hp])) _ h2
    refine ⟨by simpa using h1, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [h3, qval_qadd hacc ha]; ring

theorem hw_spec {m : ℕ} {X : List WS} {w : Finset ℕ → ℝ} (h : Rep m X w) :
    0 < (hw X).2 ∧ qval (hw X) = hyperWeight w (absF X) := by
  obtain ⟨h1, h2⟩ := hw_fold X h.den qzero (by simp [qzero])
  refine ⟨h1, ?_⟩
  rw [hw, h2, hyperWeight, HyperMatchDelay.Batching.weight, absF,
    List.sum_toFinset _ (rep_map_nodup h)]
  simp only [qval, qzero, Nat.cast_zero, zero_div, zero_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [h.wt p hp, qval]

theorem hw_pos {m : ℕ} {X : List WS} {w : Finset ℕ → ℝ} (h : Rep m X w) (hne : X ≠ []) :
    0 < qval (hw X) := by
  obtain ⟨_, h2⟩ := hw_fold X h.den qzero (by simp [qzero])
  rw [hw, h2]
  simp only [qval, qzero, Nat.cast_zero, zero_div, zero_add]
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.map_cons, List.sum_cons]
  have ha : 0 < (a.2.1 : ℝ) / a.2.2 := by
    have := h.num a (by simp); have := h.den a (by simp); positivity
  have ht : 0 ≤ (t.map fun p => (p.2.1 : ℝ) / p.2.2).sum :=
    List.sum_nonneg (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx; positivity)
  linarith

theorem qlt_iff {x y : Q} (hx : 0 < x.2) (hy : 0 < y.2) : qlt x y = true ↔ qval x < qval y := by
  simp only [qlt, decide_eq_true_eq, qval]
  rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast Iff.rfl

theorem ldisj_iff (s t : List ℕ) : ldisj s t = true ↔ Disjoint s.toFinset t.toFinset := by
  simp [ldisj, Finset.disjoint_left]

theorem greedyStep_sub (M : Finset (Finset ℕ)) (e : Finset ℕ) :
    M ⊆ HyperMatchDelay.Batching.greedyStep M e := by
  unfold HyperMatchDelay.Batching.greedyStep; split
  · exact Finset.subset_insert _ _
  · exact le_rfl

theorem foldl_greedy_sub (l : List (Finset ℕ)) (M : Finset (Finset ℕ)) :
    M ⊆ l.foldl HyperMatchDelay.Batching.greedyStep M := by
  induction l generalizing M with
  | nil => exact le_rfl
  | cons a t ih => exact (greedyStep_sub M a).trans (ih _)

theorem greedy_nonempty {E : Finset (Finset ℕ)} (w : Finset ℕ → ℝ) (hE : E.Nonempty) :
    (hyperGreedy E w).Nonempty := by
  unfold hyperGreedy
  obtain ⟨a, ha⟩ := hE
  have hmem : a ∈ E.toList.mergeSort (fun F H => decide (w H < w F ∨
      (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H))) :=
    (List.mergeSort_perm _ _).symm.subset (Finset.mem_toList.2 ha)
  generalize E.toList.mergeSort _ = l at hmem
  cases l with
  | nil => simp at hmem
  | cons b t =>
    refine ⟨b, foldl_greedy_sub t _ ?_⟩
    simp [HyperMatchDelay.Batching.greedyStep]

end C4


theorem C4.absF_filter_insert {L : List WS} {F : WS}
    (hF : F ∈ L) (C : List WS) (hC : ∀ c ∈ C, ∃ H ∈ L, H.1 = c.1) :
    absF (L.filter (fun H => decide (H.1 = F.1) || decide (H.1 ∈ C.map Prod.fst))) =
      insert F.1.toFinset (absF C) := by
  ext s
  simp only [mem_absF, Finset.mem_insert, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_map]
  constructor
  · rintro ⟨H, ⟨hH, (e | ⟨c, hc, e⟩)⟩, rfl⟩
    · exact Or.inl (by rw [e])
    · exact Or.inr ⟨c, hc, by rw [e]⟩
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨F, ⟨hF, Or.inl rfl⟩, rfl⟩
    · obtain ⟨H, hH, e⟩ := hC c hc
      exact ⟨H, ⟨hH, Or.inr ⟨c, hc, e.symm⟩⟩, by rw [e]⟩

theorem C4.candL_spec {L : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) {F : WS} (hF : F ∈ L) :
    candL L F ⊆ L ∧ (candL L F).Nodup ∧
      absF (candL L F) = wrapperCandidateFueled (absF L) w F.1.toFinset := by
  have hSFabs : absF (L.filter fun H => ldisj H.1 F.1) = residualFamily (absF L) F.1.toFinset := by
    ext s; simp only [mem_absF, residualFamily, Finset.mem_filter, List.mem_filter, ldisj_iff]
    constructor
    · rintro ⟨p, ⟨hp, hd⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hd⟩
    · rintro ⟨⟨p, hp, rfl⟩, hd⟩; exact ⟨p, ⟨hp, hd⟩, rfl⟩
  simp only [candL, wrapperCandidateFueled]
  rw [← hSFabs]
  have hSFsub : (L.filter fun H => ldisj H.1 F.1) ⊆ L := fun x hx => (List.mem_filter.1 hx).1
  have hSFn : (L.filter fun H => ldisj H.1 F.1).Nodup := (rep_nodup h).filter _
  generalize hSF : L.filter (fun H => ldisj H.1 F.1) = SF at hSFsub hSFn
  have hSFr : Rep 3 SF w := rep_sub h hSFsub hSFn
  by_cases hE : SF.isEmpty = true
  · have h0 : SF = [] := List.isEmpty_iff.mp hE
    have habs : absF SF = ∅ := by simp [h0, absF]
    rw [if_pos hE, if_pos habs]
    exact ⟨by simpa using hF, List.nodup_singleton _, by simp [absF]⟩
  have hne : SF ≠ [] := fun h0 => hE (by simp [h0])
  have habs : absF SF ≠ ∅ := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil SF hne
    exact Finset.nonempty_iff_ne_empty.1 ⟨_, mem_absF.2 ⟨a, ha, rfl⟩⟩
  rw [if_neg hE, if_neg habs]
  obtain ⟨hGs, hGn, hGa⟩ := hyperGreedyL_spec hSFr (by norm_num)
  have hGr : Rep 3 (hyperGreedyL SF) w := rep_sub hSFr hGs hGn
  obtain ⟨hW2, hWv⟩ := hw_spec hGr
  have hGne : hyperGreedyL SF ≠ [] := by
    intro h0
    have := greedy_nonempty w (Finset.nonempty_iff_ne_empty.2 habs)
    rw [← hGa, h0] at this; simp [absF] at this
  have hWpos := hw_pos hGr hGne
  rw [card_absF h, ← hGa, ← hWv]
  generalize hW0 : hw (hyperGreedyL SF) = W0 at hW2 hWpos
  have hW1 : 0 < W0.1 := by
    rcases Nat.eq_zero_or_pos W0.1 with hc | hc
    · simp [qval, hc] at hWpos
    · exact hc
  have hn : 0 < L.length := List.length_pos_of_mem hF
  generalize hnn : L.length = n at hn
  have hwb : ∀ H ∈ L, (⌊(n:ℝ) / ((targetRatio - 1) / n * qval W0) * w H.1.toFinset⌋ : ℝ) =
      ((2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2) : ℕ) : ℝ) := by
    intro H hH
    have hd := h.den H hH
    rw [h.wt H hH]
    have e : (n:ℝ) / ((targetRatio - 1) / n * qval W0) * qval H.2 =
        ((2500 * n ^ 2 * H.2.1 * W0.2 : ℕ) : ℝ) / ((1727 * W0.1 * H.2.2 : ℕ) : ℝ) := by
      simp only [qval, targetRatio]
      have : (0:ℝ) < n := by exact_mod_cast hn
      have : (0:ℝ) < W0.1 := by exact_mod_cast hW1
      have : (0:ℝ) < W0.2 := by exact_mod_cast hW2
      have : (0:ℝ) < H.2.2 := by exact_mod_cast hd
      push_cast
      field_simp
      ring
    rw [e, ← natCast_floor_eq_intCast_floor (by positivity), Nat.floor_div_eq_div]
  generalize hSF' : List.map (fun H : WS => (H.1, (2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2), 1)))
      (List.filter (fun H : WS => decide (0 < 2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2))) SF) = SF'
  have hmem' : ∀ p ∈ SF', ∃ H ∈ SF, 0 < 2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2) ∧
      p = (H.1, (2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2), 1)) := by
    intro p hp
    rw [← hSF'] at hp
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨H, ⟨hH, hpos⟩, rfl⟩ := hp
    exact ⟨H, hH, hpos, rfl⟩
  have hSF'r : Rep 3 SF' (fun H => (⌊(n:ℝ) / ((targetRatio - 1) / n * qval W0) * w H⌋ : ℝ)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨H, hH, _, rfl⟩ := hmem' p hp; exact hSFr.sorted H hH
    · rw [← hSF', List.map_map]
      have : List.map (Prod.fst ∘ fun H : WS => (H.1, (2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2), 1)))
          (List.filter (fun H : WS => decide (0 < 2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2))) SF) =
          List.map Prod.fst (List.filter (fun H : WS => decide (0 < 2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2))) SF) := rfl
      rw [this]
      exact (hSFr.nodup.sublist ((List.filter_sublist).map _))
    · intro p hp; obtain ⟨H, hH, _, rfl⟩ := hmem' p hp; exact hSFr.ne H hH
    · intro p hp; obtain ⟨H, hH, _, rfl⟩ := hmem' p hp; exact hSFr.len H hH
    · intro p hp; obtain ⟨H, hH, hpos, rfl⟩ := hmem' p hp; exact hpos
    · intro p hp; obtain ⟨H, hH, _, rfl⟩ := hmem' p hp; exact Nat.one_pos
    · intro p hp; obtain ⟨H, hH, _, rfl⟩ := hmem' p hp
      simp only [qval, Nat.cast_one, div_one]
      exact hwb H (hSFsub hH)
  have habs' : absF SF' = (absF SF).filter
      (fun x => 0 < (⌊(n:ℝ) / ((targetRatio - 1) / n * qval W0) * w x⌋ : ℝ)) := by
    ext s
    simp only [Finset.mem_filter, mem_absF]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨H, hH, hpos, rfl⟩ := hmem' p hp
      refine ⟨⟨H, hH, rfl⟩, ?_⟩
      rw [hwb H (hSFsub hH)]; exact_mod_cast hpos
    · rintro ⟨⟨H, hH, rfl⟩, hpos⟩
      rw [hwb H (hSFsub hH)] at hpos
      refine ⟨(H.1, (2500 * n ^ 2 * H.2.1 * W0.2 / (1727 * W0.1 * H.2.2), 1)), ?_, rfl⟩
      rw [← hSF']
      exact List.mem_map.2 ⟨H, List.mem_filter.2 ⟨hH, by simpa using hpos⟩, rfl⟩
  obtain ⟨hCs, hCn, hCa⟩ := coreL_spec hSF'r (3 * n ^ 5 + 1)
  rw [← habs', ← hCa]
  generalize coreL (3 * n ^ 5 + 1) SF' = C at hCs hCn
  refine ⟨fun x hx => (List.mem_filter.1 hx).1, (rep_nodup h).filter _, ?_⟩
  apply absF_filter_insert hF
  intro c hc
  obtain ⟨H, hH, _, rfl⟩ := hmem' c (hCs hc)
  exact ⟨H, hSFsub hH, rfl⟩

open C4 in
theorem C4.sort_eq {L : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) :
    selSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) L =
      L.mergeSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) := by
  have henc : ∀ p ∈ L, encSet p.1 = Encodable.encode p.1.toFinset := fun p hp =>
    encSet_eq (nodup_of_lt (h.sorted p hp)) (le_trans (h.len p hp) (by norm_num))
  apply selSort_eq_mergeSort _ _ (rep_nodup h)
  · intro a _ b _; simp only [decide_eq_true_eq]; exact le_total _ _
  · intro a _ b _ c _; simp only [decide_eq_true_eq]; exact le_trans
  · intro a ha b hb hab hba
    simp only [decide_eq_true_eq] at hab hba
    have e := le_antisymm hab hba
    rw [henc a ha, henc b hb] at e
    exact rep_inj h ha hb (Encodable.encode_injective e)

open C4 in
theorem C4.sort_map {L : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) :
    (selSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) L).map (fun p => p.1.toFinset) =
      (absF L).toList.mergeSort (fun F H => decide (Encodable.encode F ≤ Encodable.encode H)) := by
  have henc : ∀ p ∈ L, encSet p.1 = Encodable.encode p.1.toFinset := fun p hp =>
    encSet_eq (nodup_of_lt (h.sorted p hp)) (le_trans (h.len p hp) (by norm_num))
  rw [sort_eq h]
  apply List.Perm.eq_of_pairwise
    (le := fun X Y : Finset ℕ => decide (Encodable.encode X ≤ Encodable.encode Y) = true)
  · intro a b _ _ hab hba
    simp only [decide_eq_true_eq] at hab hba
    exact Encodable.encode_injective (le_antisymm hab hba)
  · rw [List.pairwise_map]
    refine (List.pairwise_mergeSort (le := fun F H : WS => decide (encSet F.1 ≤ encSet H.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa using le_total _ _) L).imp_of_mem ?_
    intro a b ha hb hab
    have ha' := (List.mergeSort_perm _ _).subset ha
    have hb' := (List.mergeSort_perm _ _).subset hb
    simp only [decide_eq_true_eq] at hab ⊢
    rwa [henc a ha', henc b hb'] at hab
  · exact List.pairwise_mergeSort
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa using le_total _ _) _
  · exact ((List.mergeSort_perm _ _).map _).trans
      ((List.toFinset_toList (rep_map_nodup h)).symm.trans (List.mergeSort_perm _ _).symm)

open C4 in
theorem C4.fold_spec {L : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) (l : List WS)
    (hl : ∀ a ∈ l, a ∈ L) (bl : List WS) (bf : Finset (Finset ℕ)) (hbs : bl ⊆ L)
    (hbn : bl.Nodup) (hba : absF bl = bf) :
    l.foldl (fun best a => if qlt (hw best) (hw (candL L a)) then candL L a else best) bl ⊆ L ∧
    (l.foldl (fun best a => if qlt (hw best) (hw (candL L a)) then candL L a else best) bl).Nodup ∧
    absF (l.foldl (fun best a => if qlt (hw best) (hw (candL L a)) then candL L a else best) bl) =
      l.foldl (fun best a => if hyperWeight w best <
        hyperWeight w (wrapperCandidateFueled (absF L) w a.1.toFinset)
        then wrapperCandidateFueled (absF L) w a.1.toFinset else best) bf := by
  induction l generalizing bl bf with
  | nil => exact ⟨hbs, hbn, hba⟩
  | cons a t ih =>
    have haL := hl a (by simp)
    have htL : ∀ b ∈ t, b ∈ L := fun b hb => hl b (by simp [hb])
    obtain ⟨hcs, hcn, hca⟩ := candL_spec h haL
    obtain ⟨hb2, hbv⟩ := hw_spec (rep_sub h hbs hbn)
    obtain ⟨hc2, hcv⟩ := hw_spec (rep_sub h hcs hcn)
    have key : qlt (hw bl) (hw (candL L a)) = true ↔ hyperWeight w bf <
        hyperWeight w (wrapperCandidateFueled (absF L) w a.1.toFinset) := by
      rw [qlt_iff hb2 hc2, hbv, hcv, hba, hca]
    simp only [List.foldl_cons]
    by_cases hq : qlt (hw bl) (hw (candL L a)) = true
    · rw [if_pos hq, if_pos (key.1 hq)]; exact ih htL _ _ hcs hcn hca
    · rw [if_neg hq, if_neg (mt key.2 hq)]; exact ih htL _ _ hbs hbn hba

open C4 in
theorem wrapperL_spec {L : List WS} {w : Finset ℕ → ℝ} (h : Rep 3 L w) :
    wrapperL L ⊆ L ∧ absF (wrapperL L) = wrapperPackingFueled (absF L) w := by
  have hmem : ∀ a ∈ selSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) L, a ∈ L := by
    intro a ha; rw [sort_eq h] at ha; exact (List.mergeSort_perm _ _).subset ha
  have := fold_spec h _ hmem [] ∅ (List.nil_subset _) List.nodup_nil (by simp [absF])
  unfold wrapperL wrapperPackingFueled
  rw [← sort_map h, List.map_map, List.foldl_map, List.foldl_map]
  exact ⟨this.1, this.2.2⟩

theorem C4.foldl_nomatch (t : List InputEdge) (k : Finset ℕ)
    (ht : ∀ y ∈ t, y.ground.toFinset ≠ k) (v : ℚ) :
    t.foldl (fun w e' => if e'.ground.toFinset = k then
      (e'.numerator : ℚ) / e'.denominator else w) v = v := by
  induction t generalizing v with
  | nil => rfl
  | cons y u ih =>
    simp only [List.foldl_cons]
    rw [if_neg (ht y (by simp))]
    exact ih (fun z hz => ht z (by simp [hz])) v

open C4 in
theorem C4.rw_fold {l : List InputEdge} {e : InputEdge} (he : e ∈ l)
    (hnd : (l.map fun e => e.ground.toFinset).Nodup) (init : ℚ) :
    l.foldl (fun w e' => if e'.ground.toFinset = e.ground.toFinset then
      (e'.numerator : ℚ) / e'.denominator else w) init = (e.numerator : ℚ) / e.denominator := by
  induction l generalizing init with
  | nil => simp at he
  | cons x t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.foldl_cons]
    by_cases hx : x.ground.toFinset = e.ground.toFinset
    · have hxe : x = e := by
        rcases List.mem_cons.1 he with h1 | h1
        · exact h1.symm
        · exact absurd ⟨e, h1, hx.symm⟩ hnd.1
      subst hxe
      rw [if_pos rfl]
      exact foldl_nomatch t _ (fun y hy hyk => hnd.1 ⟨y, hy, hyk⟩) _
    · rw [if_neg hx]
      have he' : e ∈ t := by
        rcases List.mem_cons.1 he with h1 | h1
        · exact absurd (by rw [h1]) hx
        · exact h1
      exact ih he' hnd.2 _

open C4 in
theorem C4.rep_weighted (I : Input) :
    Rep 3 (weighted (records I)) I.weight ∧ absF (weighted (records I)) = I.family := by
  have hw : weighted (records I) =
      I.entries.map fun e => (canon e.ground, (e.numerator, e.denominator)) := by
    simp [weighted, records, List.map_map, Function.comp_def]
  have hv := I.valid
  have hc : ∀ e ∈ I.entries, (canon e.ground).Pairwise (· < ·) ∧
      (canon e.ground).toFinset = e.ground.toFinset ∧ (canon e.ground).length = e.ground.length :=
    fun e he => canon_spec (hv e he).1
  have hmap : (I.entries.map fun e => (canon e.ground).toFinset) =
      I.entries.map fun e => e.ground.toFinset :=
    List.map_congr_left (fun e he => (hc e he).2.1)
  rw [hw]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; exact (hc e he).1
  · rw [List.map_map]
    apply List.Nodup.of_map List.toFinset
    rw [List.map_map]
    have : (List.toFinset ∘ Prod.fst ∘ fun e : InputEdge => (canon e.ground, (e.numerator, e.denominator))) =
        fun e => (canon e.ground).toFinset := rfl
    rw [this, hmap]; exact I.distinct
  · intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    intro h0
    have h0' : canon e.ground = [] := h0
    have := (hc e he).2.2; rw [h0', List.length_nil] at this
    have := (hv e he).2.1; omega
  · intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    rw [(hc e he).2.2]; exact (hv e he).2.2.1
  · intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; exact (hv e he).2.2.2.1
  · intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; exact (hv e he).2.2.2.2
  · intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    show I.weight (canon e.ground).toFinset = qval (e.numerator, e.denominator)
    rw [(hc e he).2.1, Input.weight, Input.rationalWeight, rw_fold he I.distinct, qval]
    push_cast; rfl
  · simp only [absF, Input.family, List.map_map]
    exact congrArg List.toFinset hmap

open C4 in
theorem coreImpl_correct (I : Input) : coreImpl (records I) = tongXuAlgorithmFueled I := by
  obtain ⟨h, habs⟩ := rep_weighted I
  obtain ⟨hsub, hspec⟩ := wrapperL_spec h
  rw [habs] at hspec
  unfold coreImpl tongXuAlgorithmFueled
  simp only [records, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro e he
  simp only [Function.comp]
  apply decide_eq_decide.2
  show canon e.ground ∈ List.map Prod.fst (wrapperL (weighted (records I))) ↔
    e.ground.toFinset ∈ wrapperPackingFueled I.family I.weight
  have hc := canon_spec (I.valid e he).1
  rw [← hspec, mem_absF, List.mem_map]
  constructor
  · rintro ⟨p, hp, hpe⟩; exact ⟨p, hp, by rw [hpe, hc.2.1]⟩
  · rintro ⟨p, hp, hpe⟩
    exact ⟨p, hp, eq_of_toFinset (h.sorted p (hsub hp)) hc.1 (by rw [hpe, hc.2.1])⟩

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.PolyTools =====

/-! Polynomial time of the generic tools (fork P1). -/

namespace WeightedThreeSetPacking.Main.Impl

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

abbrev encQ : Q ↪ List Bool := encPair encNat encNat
abbrev encWS : WS ↪ List Bool := encPair (encList encNat) encQ
abbrev encRec : Rec ↪ List Bool := encPair (encList encNat) (encPair encNat encNat)



theorem P1_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem P1_size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  omega

theorem P1_encList_length_sum {α : Type} (encA : α ↪ List Bool) (l : List α) :
    (l.map fun a => (encA a).length).sum ≤ (encList encA l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [encList_cons, length_frame]; omega

theorem P1_encList_prefix_le {α : Type} (encA : α ↪ List Bool) {c l : List α} (h : c <+: l) :
    (encList encA c).length ≤ (encList encA l).length := by
  obtain ⟨d, rfl⟩ := h
  induction c with
  | nil => simp
  | cons a c ih => simp only [List.cons_append, encList_cons, List.length_append]; omega

theorem P1_ldisj : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => ldisj p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold ldisj; fun_prop

@[fun_prop] theorem P1_ldisj' {γ : Type} {encIn : γ ↪ List Bool} {s t : γ → List ℕ}
    (hs : ComputableTidilyInPolyTime s encIn (encList encNat))
    (ht : ComputableTidilyInPolyTime t encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => ldisj (s x) (t x)) encIn encBool :=
  P1_ldisj.comp (hs.prod ht)

theorem P1_qadd : ComputableTidilyInPolyTime (fun p : Q × Q => qadd p.1 p.2) (encPair encQ encQ) encQ := by
  unfold qadd; fun_prop

theorem P1_qaddc {γ : Type} {encIn : γ ↪ List Bool} {s t : γ → Q}
    (hs : ComputableTidilyInPolyTime s encIn encQ) (ht : ComputableTidilyInPolyTime t encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qadd (s x) (t x)) encIn encQ :=
  by unfold qadd; fun_prop

set_option maxHeartbeats 1000000 in
theorem P1_qfold {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {g : α → Q}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hg : ComputableTidilyInPolyTime g encA encQ)
    (hsz : ∀ a, (g a).1.size + (g a).2.size ≤ 2 * (encA a).length) :
    ComputableTidilyInPolyTime (fun x => (list x).foldl (fun acc p => qadd acc (g p)) qzero)
      encIn encQ := by
  have hstep : ComputableTidilyInPolyTime (fun p : Q × α => qadd p.1 (g p.2))
      (encPair encQ encA) encQ := P1_qaddc (fst _ _) (hg.comp (snd _ _))
  refine (foldl_spec (encL := encList encA) (list := list) (init := fun _ => qzero)
    (step := fun acc p => qadd acc (g p)) hlist (const qzero) hstep
    (fun _ c s => s.2.size ≤ 1 + (c.map fun p => (g p).1.size + (g p).2.size).sum ∧
      s.1.size ≤ 1 + (c.map fun p => (g p).1.size + (g p).2.size).sum + c.length)
    (fun x => by simp [qzero]) ?_
    (size := fun x => 3 * (1 + 3 * (encList encA (list x)).length) + 1)
    ?_ ?_).1
  · intro x c s v _ ⟨h1, h2⟩
    simp only [qadd, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil]
    constructor
    · have := P1_size_mul_le s.2 (g v).2; omega
    · have h3 := P1_size_add_le (s.1 * (g v).2) ((g v).1 * s.2)
      have h4 := P1_size_mul_le s.1 (g v).2
      have h5 := P1_size_mul_le (g v).1 s.2
      omega
  · exact (((PolyBounded.const 3).mul ((PolyBounded.const 1).add
      ((PolyBounded.const 3).mul hlist.polyBounded_length))).add (PolyBounded.const 1))
  · intro x c s hc ⟨h1, h2⟩
    have hT : (c.map fun p => (g p).1.size + (g p).2.size).sum ≤ 2 * (encList encA c).length := by
      have := P1_encList_length_sum encA c
      have : (c.map fun p => (g p).1.size + (g p).2.size).sum ≤
          (c.map fun p => 2 * (encA p).length).sum := List.sum_le_sum (fun p _ => hsz p)
      rw [List.sum_map_mul_left] at this; omega
    have hc1 := P1_encList_prefix_le encA hc
    have hc2 := SizedListEncoding.length_le (encA := encA) (encL := encList encA) c
    simp only [encQ, encPair_apply, List.length_append, length_frame, encNat_apply,
      Nat.size_eq_bits_len]
    omega


theorem P1_iterate_const {α : Type} {enc : α ↪ List Bool} {f : α → α}
    (hf : ComputableTidilyInPolyTime f enc enc) (k : ℕ) :
    ComputableTidilyInPolyTime (f^[k]) enc enc := by
  induction k with
  | zero => exact id'
  | succ k ih => rw [Function.iterate_succ']; exact hf.comp ih

theorem P1_subStep {α : Type} {encA : α ↪ List Bool} [Inhabited α] :
    ComputableTidilyInPolyTime (subStep (α := α))
      (encList (encPair (encList encA) (encList encA)))
      (encList (encPair (encList encA) (encList encA))) := by
  unfold subStep
  fun_prop


theorem P1_subsetsUpTo {α : Type} {encA : α ↪ List Bool} [Inhabited α] (k : ℕ) :
    ComputableTidilyInPolyTime (subsetsUpTo (α := α) k) (encList encA) (encList (encList encA)) := by
  have h := P1_iterate_const (P1_subStep (encA := encA)) k
  unfold subsetsUpTo
  have h2 : ComputableTidilyInPolyTime (fun l : List α => [(([] : List α), l)]) (encList encA)
      (encList (encPair (encList encA) (encList encA))) := by fun_prop
  have h3 := h.comp' h2
  fun_prop

theorem P1_pairNat : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
    (encPair encNat encNat) encNat := by
  have : (fun p : ℕ × ℕ => Nat.pair p.1 p.2) = fun p =>
      if decide (p.1 < p.2) then p.2 * p.2 + p.1 else p.1 * p.1 + p.1 + p.2 := by
    funext p; simp [Nat.pair]
  rw [this]
  exact ite' (binary_lt' (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem P1_encStep : ComputableTidilyInPolyTime encStep (encPair (encList encNat) encNat)
    (encPair (encList encNat) encNat) := by
  have : encStep = fun p => if p.1.isEmpty then p else
      (p.1.tail, Nat.pair (p.1.headD 0) p.2 + 1) := by
    funext p; rcases p with ⟨_ | ⟨a, r⟩, acc⟩ <;> rfl
  rw [this]
  have hp := P1_pairNat
  refine ite' (by fun_prop) id' ?_
  have : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => Nat.pair (p.1.headD 0) p.2)
      (encPair (encList encNat) encNat) encNat :=
    hp.comp' (g := fun p : List ℕ × ℕ => (p.1.headD 0, p.2)) (by fun_prop)
  fun_prop

theorem P1_encCap (k : ℕ) : ComputableTidilyInPolyTime (encCap k) (encList encNat) encNat := by
  have h := P1_iterate_const P1_encStep k
  unfold encCap
  have h2 := h.comp' (f := encStep^[k]) (g := fun l : List ℕ => (l.reverse, 0)) (by fun_prop)
  fun_prop



/-- Option-valued first minimum. -/
def P1_minOpt {α : Type} (le : α → α → Bool) (l : List α) : Option α :=
  l.foldl (fun b x => some (if le (b.getD x) x then b.getD x else x)) none

theorem P1_minOpt_mem {α : Type} (le : α → α → Bool) (l : List α) :
    ∀ y, P1_minOpt le l = some y → y ∈ l := by
  suffices h : ∀ (c : List α) (b : Option α), (∀ y, b = some y → y ∈ l) → (∀ x ∈ c, x ∈ l) →
      ∀ y, c.foldl (fun b x => some (if le (b.getD x) x then b.getD x else x)) b = some y →
        y ∈ l by
    intro y hy; exact h l none (by simp) (fun _ h => h) y hy
  intro c
  induction c with
  | nil => intro b hb _ y hy; exact hb y hy
  | cons a c ih =>
    intro b hb hc y hy
    refine ih _ ?_ (fun x hx => hc x (List.mem_cons_of_mem _ hx)) y hy
    intro z hz
    simp only [Option.some.injEq] at hz
    subst hz
    split
    · rcases b with _ | b
      · exact hc a (by simp)
      · exact hb b rfl
    · exact hc a (by simp)

theorem P1_minOpt_polytime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {le : γ → α → α → Bool} {list : γ → List α}
    (hle : ComputableTidilyInPolyTime (fun p : (γ × α) × α => le p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => P1_minOpt (le x) (list x)) encIn (encOption encA) := by
  have hstep : ComputableTidilyInPolyTime
      (fun p : (γ × Option α) × α =>
        some (if le p.1.1 (p.1.2.getD p.2) p.2 then p.1.2.getD p.2 else p.2))
      (encPair (encPair encIn (encOption encA)) encA) (encOption encA) := by
    have hg : ComputableTidilyInPolyTime (fun p : (γ × Option α) × α => p.1.2.getD p.2)
        (encPair (encPair encIn (encOption encA)) encA) encA := by fun_prop
    have hc : ComputableTidilyInPolyTime (fun p : (γ × Option α) × α =>
        le p.1.1 (p.1.2.getD p.2) p.2)
        (encPair (encPair encIn (encOption encA)) encA) encBool :=
      hle.comp' (g := fun p : (γ × Option α) × α => ((p.1.1, p.1.2.getD p.2), p.2))
        (by fun_prop)
    exact (optionSome encA).comp' (ite' hc hg (snd _ _))
  refine (foldlWith_spec (encL := encList encA) (par := fun x => x) (list := list)
    (init := fun _ => none)
    (step := fun par b x => some (if le par (b.getD x) x then b.getD x else x))
    id' hlist (const none) hstep
    (fun _ c b => ∀ y, b = some y → y ∈ c) (fun x => by simp) ?_
    (size := fun x => 1 + (encList encA (list x)).length)
    ((PolyBounded.const 1).add hlist.polyBounded_length) ?_).1
  · intro x c b v _ hb y hy
    simp only [Option.some.injEq] at hy
    subst hy
    split
    · rcases b with _ | b
      · simp
      · simp only [Option.getD_some]; exact List.mem_append_left _ (hb b rfl)
    · simp
  · intro x c b hc hb
    rcases b with _ | b
    · simp
    · have h1 := hb b rfl
      have h2 := SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _ b
        (hc.subset h1)
      simp only [encOption_some]
      simp only [List.length_cons]; omega

theorem P1_argminBy_eq {α : Type} (key : α → ℕ) (l : List α) :
    argminBy key l = P1_minOpt (fun m x => !decide (key x < key m)) l := by
  unfold argminBy P1_minOpt
  congr 1
  funext b x
  rcases b with _ | b <;> simp
  split <;> simp_all

theorem P1_argminBy_polytime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {key : γ → α → ℕ} {list : γ → List α}
    (hkey : ComputableTidilyInPolyTime (fun p : γ × α => key p.1 p.2) (encPair encIn encA) encNat)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => argminBy (key x) (list x)) encIn (encOption encA) := by
  simp only [P1_argminBy_eq]
  refine P1_minOpt_polytime (le := fun x m y => !decide (key x y < key x m)) ?_ hlist
  have h1 : ComputableTidilyInPolyTime (fun p : (γ × α) × α => key p.1.1 p.2)
      (encPair (encPair encIn encA) encA) encNat :=
    hkey.comp' (g := fun p : (γ × α) × α => (p.1.1, p.2)) (by fun_prop)
  have h2 : ComputableTidilyInPolyTime (fun p : (γ × α) × α => key p.1.1 p.1.2)
      (encPair (encPair encIn encA) encA) encNat :=
    hkey.comp' (g := fun p : (γ × α) × α => (p.1.1, p.1.2)) (by fun_prop)
  have h3 := binary_lt' h1 h2
  fun_prop

theorem P1_selStep_eq {α : Type} [DecidableEq α] (le : α → α → Bool) (p : List α × List α) :
    selStep le p = (P1_minOpt le p.1).elim p
      (fun m => (p.1.filter (fun y => !decide (y = m)), p.2 ++ [m])) := by
  rcases p with ⟨_ | ⟨a, r⟩, acc⟩
  · rfl
  · have : P1_minOpt le (a :: r) = some (minBy le a r) := by
      unfold P1_minOpt minBy
      simp only [List.foldl_cons, Option.getD_none]
      have hle : (if le a a = true then a else a) = a := by split <;> rfl
      rw [hle]
      generalize a = m
      induction r generalizing m with
      | nil => rfl
      | cons x r ih => simp only [List.foldl_cons, Option.getD_some]; exact ih _
    simp [selStep, this]

theorem P1_selStep_polytime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    [DecidableEq α] {le : γ → α → α → Bool}
    (hle : ComputableTidilyInPolyTime (fun p : (γ × α) × α => le p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool) :
    ComputableTidilyInPolyTime (fun p : γ × (List α × List α) => selStep (le p.1) p.2)
      (encPair encIn (encPair (encList encA) (encList encA)))
      (encPair (encList encA) (encList encA)) := by
  simp only [P1_selStep_eq]
  have hv : ComputableTidilyInPolyTime
      (fun p : γ × (List α × List α) => P1_minOpt (le p.1) p.2.1)
      (encPair encIn (encPair (encList encA) (encList encA))) (encOption encA) := by
    refine P1_minOpt_polytime (le := fun p : γ × (List α × List α) => le p.1) ?_ (by fun_prop)
    exact hle.comp' (g := fun r : ((γ × (List α × List α)) × α) × α => ((r.1.1.1, r.1.2), r.2))
      (by fun_prop)
  refine optionElimWithInput hv (by fun_prop) ?_
  fun_prop

theorem P1_selSort_polytime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    [DecidableEq α] {le : γ → α → α → Bool} {list : γ → List α}
    (hle : ComputableTidilyInPolyTime (fun p : (γ × α) × α => le p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => selSort (le x) (list x)) encIn (encList encA) := by
  unfold selSort
  have hit := (iterateWith_spec (encState := encPair (encList encA) (encList encA))
    (par := fun x => x) (count := fun x => (list x).length) (init := fun x => (list x, []))
    (step := fun par st => selStep (le par) st) id' (by fun_prop) (by fun_prop)
    (P1_selStep_polytime hle)
    (fun x _ st => (∀ y ∈ st.1, y ∈ list x) ∧ (∀ y ∈ st.2, y ∈ list x) ∧
      st.1.length + st.2.length ≤ (list x).length)
    (fun x => by simp) ?_
    (size := fun x => 3 * ((list x).length * (2 * (encList encA (list x)).length + 1)) + 1)
    ?_ ?_).1
  · exact (snd _ _).comp' hit
  · intro x i st _ ⟨h1, h2, h3⟩
    rw [P1_selStep_eq]
    rcases hm : P1_minOpt (le x) st.1 with _ | m
    · exact ⟨h1, h2, h3⟩
    · have hmem := P1_minOpt_mem _ _ m hm
      refine ⟨fun y hy => h1 y (List.mem_of_mem_filter hy), ?_, ?_⟩
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact h2 y hy
        · simp at hy; subst hy; exact h1 _ hmem
      · have : (st.1.filter (fun y => !decide (y = m))).length < st.1.length :=
          List.length_filter_lt_length_iff_exists.2 ⟨m, hmem, by simp⟩
        simp only [Option.elim, List.length_append, List.length_singleton]
        omega
  · have hL := hlist.polyBounded_length
    have hn : PolyBounded (fun x => (encIn x).length) (fun x => (list x).length) :=
      hL.mono (fun x => SizedListEncoding.length_le (encA := encA) (encL := encList encA) _)
    exact ((PolyBounded.const 3).mul (hn.mul (((PolyBounded.const 2).mul hL).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1)
  · intro x i st _ ⟨h1, h2, h3⟩
    have hb : ∀ y, y ∈ list x → (encA y).length ≤ (encList encA (list x)).length :=
      SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _
    have e1 := length_encList_le encA st.1 (fun y hy => hb y (h1 y hy))
    have e2 := length_encList_le encA st.2 (fun y hy => hb y (h2 y hy))
    have e3 : st.1.length * (2 * (encList encA (list x)).length + 1) ≤
        (list x).length * (2 * (encList encA (list x)).length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : st.2.length * (2 * (encList encA (list x)).length + 1) ≤
        (list x).length * (2 * (encList encA (list x)).length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [encPair_apply, List.length_append, length_frame]
    omega



theorem P1_dedupL_polytime {α : Type} [DecidableEq α] {encA : α ↪ List Bool} :
    ComputableTidilyInPolyTime (dedupL (α := α)) (encList encA) (encList encA) := by
  unfold dedupL
  have hstep : ComputableTidilyInPolyTime
      (fun p : List α × α => if p.2 ∈ p.1 then p.1 else p.1 ++ [p.2])
      (encPair (encList encA) encA) (encList encA) := by fun_prop
  refine (foldl_spec (encL := encList encA) (list := fun l => l) (init := fun _ => [])
    (step := fun acc x => if x ∈ acc then acc else acc ++ [x]) id' (const []) hstep
    (fun _ c acc => (∀ y ∈ acc, y ∈ c) ∧ acc.length ≤ c.length) (fun x => by simp) ?_
    (size := fun l => l.length * (2 * (encList encA l).length + 1)) ?_ ?_).1
  · intro x c acc v _ ⟨h1, h2⟩
    split
    · exact ⟨fun y hy => List.mem_append_left _ (h1 y hy), by simp; omega⟩
    · refine ⟨fun y hy => ?_, by simp; omega⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ (h1 y hy)
      · simp at hy; simp [hy]
  · have hn : PolyBounded (fun l : List α => (encList encA l).length) (fun l => l.length) :=
      PolyBounded.self.mono (fun l => SizedListEncoding.length_le (encA := encA) (encL := encList encA) _)
    exact hn.mul (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1))
  · intro l c acc hc ⟨h1, h2⟩
    have hb : ∀ y, y ∈ l → (encA y).length ≤ (encList encA l).length :=
      SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _
    have e1 := length_encList_le encA acc (fun y hy => hb y (hc.subset (h1 y hy)))
    have : acc.length ≤ l.length := h2.trans hc.length_le
    exact e1.trans (Nat.mul_le_mul_right _ this)

theorem P1_canon_polytime : ComputableTidilyInPolyTime canon (encList encNat) (encList encNat) := by
  unfold canon
  have := P1_selSort_polytime (encIn := encList encNat) (encA := encNat)
    (le := fun _ a b => decide (a ≤ b)) (list := fun l => l)
    (binary_le' (by fun_prop) (by fun_prop)) id'
  exact this


/-! ## The contracted statements -/

/-- A polynomial-time map iterated a constant number of times. -/
theorem iterate_const_polytime {α : Type} {enc : α ↪ List Bool} {f : α → α}
    (hf : ComputableTidilyInPolyTime f enc enc) (k : ℕ) :
    ComputableTidilyInPolyTime (f^[k]) enc enc :=
  P1_iterate_const hf k

theorem selSort_polytime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    [DecidableEq α] {le : γ → α → α → Bool} {list : γ → List α}
    (hle : ComputableTidilyInPolyTime (fun p : (γ × α) × α => le p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => selSort (le x) (list x)) encIn (encList encA) :=
  P1_selSort_polytime hle hlist

theorem argminBy_polytime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {key : γ → α → ℕ} {list : γ → List α}
    (hkey : ComputableTidilyInPolyTime (fun p : γ × α => key p.1 p.2) (encPair encIn encA) encNat)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => argminBy (key x) (list x)) encIn (encOption encA) :=
  P1_argminBy_polytime hkey hlist

theorem subsetsUpTo_polytime {α : Type} {encA : α ↪ List Bool} [Inhabited α] (k : ℕ) :
    ComputableTidilyInPolyTime (subsetsUpTo (α := α) k) (encList encA) (encList (encList encA)) :=
  P1_subsetsUpTo k

theorem dedupL_polytime {α : Type} [DecidableEq α] {encA : α ↪ List Bool} :
    ComputableTidilyInPolyTime (dedupL (α := α)) (encList encA) (encList encA) :=
  P1_dedupL_polytime

theorem encCap_polytime (k : ℕ) : ComputableTidilyInPolyTime (encCap k) (encList encNat) encNat :=
  P1_encCap k

theorem canon_polytime : ComputableTidilyInPolyTime canon (encList encNat) (encList encNat) :=
  P1_canon_polytime

theorem encSet_polytime : ComputableTidilyInPolyTime encSet (encList encNat) encNat :=
  (encCap_polytime 9).comp' canon_polytime

theorem encFam_polytime (k : ℕ) :
    ComputableTidilyInPolyTime (encFam k) (encList (encList encNat)) encNat := by
  have h := selSort_polytime (encIn := encList (encList encNat)) (encA := encNat)
    (le := fun _ a b => decide (a ≤ b)) (list := fun L => L.map encSet)
    (binary_le' (by fun_prop) (by fun_prop)) (map encSet_polytime)
  exact (encCap_polytime k).comp' h

/-! ### Basic operations -/

theorem qadd_polytime :
    ComputableTidilyInPolyTime (fun p : Q × Q => qadd p.1 p.2) (encPair encQ encQ) encQ :=
  P1_qadd

theorem qmul_polytime :
    ComputableTidilyInPolyTime (fun p : Q × Q => qmul p.1 p.2) (encPair encQ encQ) encQ := by
  unfold qmul; fun_prop

theorem qsub_polytime :
    ComputableTidilyInPolyTime (fun p : Q × Q => qsub p.1 p.2) (encPair encQ encQ) encQ := by
  unfold qsub; fun_prop

theorem qlt_polytime :
    ComputableTidilyInPolyTime (fun p : Q × Q => qlt p.1 p.2) (encPair encQ encQ) encBool := by
  unfold qlt
  exact binary_lt' (by fun_prop) (by fun_prop)

theorem qeq_polytime :
    ComputableTidilyInPolyTime (fun p : Q × Q => qeq p.1 p.2) (encPair encQ encQ) encBool := by
  unfold qeq
  exact decide_eq' (by fun_prop) (by fun_prop)

theorem ldisj_polytime :
    ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => ldisj p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool :=
  P1_ldisj

theorem hw_polytime : ComputableTidilyInPolyTime hw (encList encWS) encQ := by
  unfold hw
  refine P1_qfold (list := fun P => P) (g := fun p : WS => p.2) id' (snd _ _) ?_
  intro p
  simp only [encWS, encQ, encPair_apply, List.length_append, length_frame, encNat_apply,
    Nat.size_eq_bits_len]
  omega

theorem hw2_polytime : ComputableTidilyInPolyTime hw2 (encList encWS) encQ := by
  unfold hw2
  refine P1_qfold (list := fun P => P) (g := fun p : WS => qmul p.2 p.2) id' ?_ ?_
  · have h : ComputableTidilyInPolyTime (fun p : WS => qmul p.2 p.2) encWS encQ :=
      qmul_polytime.comp' (g := fun p : WS => (p.2, p.2)) (by fun_prop)
    exact h
  · intro p
    have h1 := P1_size_mul_le p.2.1 p.2.1
    have h2 := P1_size_mul_le p.2.2 p.2.2
    simp only [qmul, encWS, encQ, encPair_apply, List.length_append, length_frame, encNat_apply,
      Nat.size_eq_bits_len] at *
    omega

theorem pdisj_polytime : ComputableTidilyInPolyTime pdisj (encList encWS) encBool := by
  unfold pdisj; fun_prop

theorem neighL_polytime :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => neighL p.1 p.2)
      (encPair (encList encWS) (encList encWS)) (encList encWS) := by
  unfold neighL; fun_prop

/-! ### `fun_prop` composition rules for downstream forks -/

section P1Compose
variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem P1_qadd'' {s t : γ → Q} (hs : ComputableTidilyInPolyTime s encIn encQ)
    (ht : ComputableTidilyInPolyTime t encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qadd (s x) (t x)) encIn encQ :=
  qadd_polytime.comp' (g := fun x => (s x, t x)) (hs.prod ht)

@[fun_prop] theorem P1_qmul'' {s t : γ → Q} (hs : ComputableTidilyInPolyTime s encIn encQ)
    (ht : ComputableTidilyInPolyTime t encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qmul (s x) (t x)) encIn encQ :=
  qmul_polytime.comp' (g := fun x => (s x, t x)) (hs.prod ht)

@[fun_prop] theorem P1_qsub'' {s t : γ → Q} (hs : ComputableTidilyInPolyTime s encIn encQ)
    (ht : ComputableTidilyInPolyTime t encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qsub (s x) (t x)) encIn encQ :=
  qsub_polytime.comp' (g := fun x => (s x, t x)) (hs.prod ht)

@[fun_prop] theorem P1_qlt'' {s t : γ → Q} (hs : ComputableTidilyInPolyTime s encIn encQ)
    (ht : ComputableTidilyInPolyTime t encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qlt (s x) (t x)) encIn encBool :=
  qlt_polytime.comp' (g := fun x => (s x, t x)) (hs.prod ht)

@[fun_prop] theorem P1_qeq'' {s t : γ → Q} (hs : ComputableTidilyInPolyTime s encIn encQ)
    (ht : ComputableTidilyInPolyTime t encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qeq (s x) (t x)) encIn encBool :=
  qeq_polytime.comp' (g := fun x => (s x, t x)) (hs.prod ht)

@[fun_prop] theorem P1_hw'' {s : γ → List WS} (hs : ComputableTidilyInPolyTime s encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => hw (s x)) encIn encQ :=
  hw_polytime.comp' hs

@[fun_prop] theorem P1_hw2'' {s : γ → List WS} (hs : ComputableTidilyInPolyTime s encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => hw2 (s x)) encIn encQ :=
  hw2_polytime.comp' hs

@[fun_prop] theorem P1_pdisj'' {s : γ → List WS} (hs : ComputableTidilyInPolyTime s encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => pdisj (s x)) encIn encBool :=
  pdisj_polytime.comp' hs

@[fun_prop] theorem P1_neighL'' {s t : γ → List WS}
    (hs : ComputableTidilyInPolyTime s encIn (encList encWS))
    (ht : ComputableTidilyInPolyTime t encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => neighL (s x) (t x)) encIn (encList encWS) :=
  neighL_polytime.comp' (g := fun x => (s x, t x)) (hs.prod ht)

@[fun_prop] theorem P1_canon'' {s : γ → List ℕ} (hs : ComputableTidilyInPolyTime s encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => canon (s x)) encIn (encList encNat) :=
  canon_polytime.comp' hs

@[fun_prop] theorem P1_encSet'' {s : γ → List ℕ} (hs : ComputableTidilyInPolyTime s encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => encSet (s x)) encIn encNat :=
  encSet_polytime.comp' hs

@[fun_prop] theorem P1_encFam'' (k : ℕ) {s : γ → List (List ℕ)}
    (hs : ComputableTidilyInPolyTime s encIn (encList (encList encNat))) :
    ComputableTidilyInPolyTime (fun x => encFam k (s x)) encIn encNat :=
  (encFam_polytime k).comp' hs

end P1Compose

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.PolySearch =====

/-! Polynomial time of the greedy initialisation and of the local searches (fork P2a). -/

namespace WeightedThreeSetPacking.Main.Impl
open Turing.MultiTapeTM

namespace P2a

theorem argminBy_foldl_mem {α : Type} (key : α → ℕ) :
    ∀ (l : List α) (init : Option α) (X : α),
      l.foldl (fun best x => match best with
        | none => some x
        | some b => if key x < key b then some x else some b) init = some X →
      init = some X ∨ X ∈ l := by
  intro l
  induction l with
  | nil => intro init X h; exact Or.inl h
  | cons a l ih =>
    intro init X h
    rw [List.foldl_cons] at h
    rcases ih _ X h with h' | h'
    · rcases init with _ | b
      · simp at h'; exact Or.inr (by simp [h'])
      · simp only at h'
        split_ifs at h' with hk
        · simp at h'; exact Or.inr (by simp [h'])
        · exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem argminBy_mem {α : Type} {key : α → ℕ} {l : List α} {X : α}
    (h : argminBy key l = some X) : X ∈ l := by
  rcases argminBy_foldl_mem key l none X h with h' | h'
  · cases h'
  · exact h'

theorem subStep_inv {α : Type} [Inhabited α] (l : List α) :
    ∀ st : List (List α × List α), (∀ p ∈ st, (p.1.reverse ++ p.2).Sublist l) →
      ∀ p ∈ subStep st, (p.1.reverse ++ p.2).Sublist l := by
  intro st hst p hp
  simp only [subStep, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hp
  obtain ⟨q, hq, hp⟩ := hp
  have hql := hst q hq
  rcases hp with rfl | ⟨i, hi, rfl⟩
  · simpa using (List.sublist_append_left _ _).trans hql
  · refine List.Sublist.trans ?_ hql
    have hd : q.2.drop i = q.2[i] :: q.2.drop (i + 1) := (List.drop_eq_getElem_cons hi)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine List.Sublist.append_left ?_ _
    rw [hd]
    simp only [List.headD_cons]
    rw [← hd]
    exact List.drop_sublist _ _

theorem mem_subsetsUpTo_sublist {α : Type} [Inhabited α] {k : ℕ} {l X : List α}
    (h : X ∈ subsetsUpTo k l) : X.reverse.Sublist l := by
  have key : ∀ n, ∀ p ∈ (subStep (α := α))^[n] [([], l)], (p.1.reverse ++ p.2).Sublist l := by
    intro n
    induction n with
    | zero => intro p hp; simp at hp; subst hp; simp
    | succ n ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp
      exact subStep_inv l _ ih p hp
  simp only [subsetsUpTo, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact (List.sublist_append_left _ _).trans (key k p hp)

theorem encList_length_sublist {β : Type} (enc : β ↪ List Bool) {l₁ l₂ : List β}
    (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length :=
  (h.flatMap (frame ∘ enc)).length_le

theorem encList_length_reverse {β : Type} (enc : β ↪ List Bool) (l : List β) :
    (encList enc l.reverse).length = (encList enc l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons]
    show (List.flatMap (frame ∘ enc) _).length = _
    rw [List.flatMap_append]
    simp only [List.length_append]
    change (encList enc l.reverse).length + _ = (encList enc (a :: l)).length
    rw [ih, encList_cons, List.length_append]
    simp; omega

theorem encList_length_append {β : Type} (enc : β ↪ List Bool) (l₁ l₂ : List β) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  show (List.flatMap (frame ∘ enc) _).length = _
  rw [List.flatMap_append, List.length_append]; rfl


variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop] theorem qlt' {l r : α → Q} (hl : ComputableTidilyInPolyTime l encIn encQ)
    (hr : ComputableTidilyInPolyTime r encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qlt (l x) (r x)) encIn encBool :=
  qlt_polytime.comp' (hl.prod hr)

@[fun_prop] theorem qeq' {l r : α → Q} (hl : ComputableTidilyInPolyTime l encIn encQ)
    (hr : ComputableTidilyInPolyTime r encIn encQ) :
    ComputableTidilyInPolyTime (fun x => qeq (l x) (r x)) encIn encBool :=
  qeq_polytime.comp' (hl.prod hr)

@[fun_prop] theorem encSet' {l : α → List ℕ} (hl : ComputableTidilyInPolyTime l encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => encSet (l x)) encIn encNat :=
  encSet_polytime.comp' hl

@[fun_prop] theorem ldisj' {l r : α → List ℕ} (hl : ComputableTidilyInPolyTime l encIn (encList encNat))
    (hr : ComputableTidilyInPolyTime r encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => ldisj (l x) (r x)) encIn encBool :=
  ldisj_polytime.comp' (hl.prod hr)

@[fun_prop] theorem bool_or' {l r : α → Bool} (hl : ComputableTidilyInPolyTime l encIn encBool)
    (hr : ComputableTidilyInPolyTime r encIn encBool) :
    ComputableTidilyInPolyTime (fun x => l x || r x) encIn encBool :=
  ComputableTidilyInPolyTime.bool_or.comp' (hl.prod hr)

theorem greedyLe_polytime :
    ComputableTidilyInPolyTime (fun p : WS × WS => greedyLe p.1 p.2) (encPair encWS encWS) encBool := by
  unfold greedyLe
  have h1 : ComputableTidilyInPolyTime (fun p : WS × WS => p.1.2) (encPair encWS encWS) encQ :=
    (ComputableTidilyInPolyTime.fst _ _).snd'
  have h2 : ComputableTidilyInPolyTime (fun p : WS × WS => p.2.2) (encPair encWS encWS) encQ :=
    (ComputableTidilyInPolyTime.snd _ _).snd'
  have h3 : ComputableTidilyInPolyTime (fun p : WS × WS => p.1.1) (encPair encWS encWS) (encList encNat) :=
    (ComputableTidilyInPolyTime.fst _ _).fst'
  have h4 : ComputableTidilyInPolyTime (fun p : WS × WS => p.2.1) (encPair encWS encWS) (encList encNat) :=
    (ComputableTidilyInPolyTime.snd _ _).fst'
  exact bool_or' (qlt' h2 h1) (ComputableTidilyInPolyTime.bool_and' (qeq' h2 h1)
    (ComputableTidilyInPolyTime.binary_le' (encSet' h3) (encSet' h4)))

theorem greedyStep_polytime :
    ComputableTidilyInPolyTime (fun p : List WS × WS => greedyStepL p.1 p.2)
      (encPair (encList encWS) encWS) (encList encWS) := by
  unfold greedyStepL
  fun_prop

@[fun_prop] theorem hw2' {l : α → List WS} (hl : ComputableTidilyInPolyTime l encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => hw2 (l x)) encIn encQ :=
  hw2_polytime.comp' hl

@[fun_prop] theorem pdisj' {l : α → List WS} (hl : ComputableTidilyInPolyTime l encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => pdisj (l x)) encIn encBool :=
  pdisj_polytime.comp' hl

@[fun_prop] theorem neighL' {l r : α → List WS} (hl : ComputableTidilyInPolyTime l encIn (encList encWS))
    (hr : ComputableTidilyInPolyTime r encIn (encList encWS)) :
    ComputableTidilyInPolyTime (fun x => neighL (l x) (r x)) encIn (encList encWS) :=
  neighL_polytime.comp' (hl.prod hr)

theorem improving_polytime :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => improving p.1 p.2)
      (encPair (encList encWS) (encList encWS)) (encBool) := by
  unfold improving
  have h1 : ComputableTidilyInPolyTime (fun p : List WS × List WS => p.1)
      (encPair (encList encWS) (encList encWS)) (encList encWS) := ComputableTidilyInPolyTime.fst _ _
  have h2 : ComputableTidilyInPolyTime (fun p : List WS × List WS => p.2)
      (encPair (encList encWS) (encList encWS)) (encList encWS) := ComputableTidilyInPolyTime.snd _ _
  exact ComputableTidilyInPolyTime.bool_and' (pdisj' h2) (qlt' (hw2' (neighL' h2 h1)) (hw2' h2))

theorem improving_test_polytime :
    ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List WS => improving q.1.2 q.2)
      (encPair (encPair (encList encWS) (encList encWS)) (encList encWS)) encBool :=
  improving_polytime.comp' ((ComputableTidilyInPolyTime.fst _ _).snd'.prod
        (ComputableTidilyInPolyTime.snd _ _))

theorem searchStep_eq (k : ℕ) (E P : List WS) :
    searchStep k E P = (argminBy (fun X => encFam k (X.map Prod.fst))
      ((subsetsUpTo k (E.filter fun e => !decide (e ∈ P))).filter (improving P))).elim P
      (fun X => (P.filter fun f => !decide (f ∈ neighL X P)) ++ X) := by
  unfold searchStep
  split <;> simp_all

theorem encList_cons_length (v : WS) (l : List WS) :
    (encList encWS (v :: l)).length = 2 * (encWS v).length + 1 + (encList encWS l).length := by
  rw [encList_cons, List.length_append, length_frame]

end P2a

open P2a in
theorem hyperGreedyL_polytime :
    ComputableTidilyInPolyTime hyperGreedyL (encList encWS) (encList encWS) := by
  have hsel : ComputableTidilyInPolyTime (fun x : List WS => selSort greedyLe x)
      (encList encWS) (encList encWS) :=
    selSort_polytime (le := fun _ => greedyLe) (list := fun x => x)
      (greedyLe_polytime.comp' ((ComputableTidilyInPolyTime.fst _ _).snd'.prod
        (ComputableTidilyInPolyTime.snd _ _))) ComputableTidilyInPolyTime.id'
  have hstep : ComputableTidilyInPolyTime
      (fun p : (List WS × List WS) × WS => greedyStepL p.1.2 p.2)
      (encPair (encPair (encList encWS) (encList encWS)) encWS) (encList encWS) :=
    greedyStep_polytime.comp' ((ComputableTidilyInPolyTime.fst _ _).snd'.prod
        (ComputableTidilyInPolyTime.snd _ _))
  have h := ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := encList encWS) (encA := encWS) (encB := encList encWS) (encL := encList encWS)
    (list := fun x => selSort greedyLe x) (init := fun _ => [])
    (step := fun _ M e => greedyStepL M e)
    (ComputableTidilyInPolyTime.const _) ⟨hsel, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList encWS (selSort greedyLe x)).length + 1)
    ⟨((PolyBounded.const 2).mul hsel.polyBounded_length).add (.const 1), fun x M e he => by
      have := SizedListEncoding.length_elem_le (encA := encWS) (encL := encList encWS) _ e he
      unfold greedyStepL
      split
      · rw [encList_cons_length]; omega
      · omega⟩
  exact h

namespace P2a

def cands (k : ℕ) (E P : List WS) : List (List WS) :=
  (subsetsUpTo k (E.filter fun e => !decide (e ∈ P))).filter (improving P)

def skey (k : ℕ) (X : List WS) : ℕ := encFam k (X.map Prod.fst)

def body (P X : List WS) : List WS := (P.filter fun f => !decide (f ∈ neighL X P)) ++ X

theorem searchStep_eq' (k : ℕ) (E P : List WS) :
    searchStep k E P = (argminBy (skey k) (cands k E P)).elim P (body P) :=
  searchStep_eq k E P

abbrev encEP : List WS × List WS ↪ List Bool := encPair (encList encWS) (encList encWS)

theorem filterNotMem_polytime :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => p.1.filter fun e => !decide (e ∈ p.2))
      encEP (encList encWS) := by
  have := ComputableTidilyInPolyTime.filterWithInput (encIn := encEP) (encA := encWS)
      (test := fun p e => !decide (e ∈ p.2))
      (list := fun p : List WS × List WS => p.1) (ComputableTidilyInPolyTime.fst _ _)
      (ComputableTidilyInPolyTime.bool_not.comp' (ComputableTidilyInPolyTime.decide_mem
        (list := fun q : (List WS × List WS) × WS => q.1.2) (value := fun q => q.2)
        (ComputableTidilyInPolyTime.fst _ _).snd' (ComputableTidilyInPolyTime.snd _ _)))
  exact this

theorem subs_polytime (k : ℕ) :
    ComputableTidilyInPolyTime
      (fun p : List WS × List WS => subsetsUpTo k (p.1.filter fun e => !decide (e ∈ p.2)))
      encEP (encList (encList encWS)) :=
  (subsetsUpTo_polytime (encA := encWS) k).comp' filterNotMem_polytime

theorem cands_polytime (k : ℕ) :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => cands k p.1 p.2)
      encEP (encList (encList encWS)) := by
  have := ComputableTidilyInPolyTime.filterWithInput
      (list := fun p : List WS × List WS => subsetsUpTo k (p.1.filter fun e => !decide (e ∈ p.2)))
      (test := fun p X => improving p.2 X) (subs_polytime k) improving_test_polytime
  exact this

theorem skey_polytime (k : ℕ) :
    ComputableTidilyInPolyTime (skey k) (encList encWS) encNat := by
  have h : ComputableTidilyInPolyTime (fun X : List WS => X.map Prod.fst)
      (encList encWS) (encList (encList encNat)) :=
    ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.fst _ _)
  exact (encFam_polytime k).comp' h

theorem body_polytime :
    ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List WS => body q.1.2 q.2)
      (encPair encEP (encList encWS)) (encList encWS) := by
  unfold body
  have hq1 : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List WS => q.1.2)
      (encPair encEP (encList encWS)) (encList encWS) :=
    (ComputableTidilyInPolyTime.fst _ _).snd'
  have hq2 : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List WS => q.2)
      (encPair encEP (encList encWS)) (encList encWS) :=
    ComputableTidilyInPolyTime.snd _ _
  have hN := neighL' hq2 hq1
  have hf := ComputableTidilyInPolyTime.filterWithInput
      (list := fun q : (List WS × List WS) × List WS => q.1.2)
      (test := fun q f => !decide (f ∈ neighL q.2 q.1.2)) hq1
      (ComputableTidilyInPolyTime.bool_not.comp' (ComputableTidilyInPolyTime.decide_mem
        (list := fun r : ((List WS × List WS) × List WS) × WS => neighL r.1.2 r.1.1.2)
        (value := fun r => r.2) (hN.comp' (ComputableTidilyInPolyTime.fst _ _))
        (ComputableTidilyInPolyTime.snd _ _)))
  exact ComputableTidilyInPolyTime.listAppend' hf hq2

end P2a

open P2a in
theorem searchStep_polytime (k : ℕ) :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => searchStep k p.1 p.2)
      (encPair (encList encWS) (encList encWS)) (encList encWS) := by
  simp only [searchStep_eq']
  have harg := argminBy_polytime (key := fun _ X => skey k X)
    (list := fun p : List WS × List WS => cands k p.1 p.2)
    ((skey_polytime k).comp' (ComputableTidilyInPolyTime.snd _ _)) (cands_polytime k)
  exact ComputableTidilyInPolyTime.optionElimWithInput (body := fun p X => body p.2 X)
    harg (ComputableTidilyInPolyTime.snd _ _) body_polytime


namespace P2a

theorem searchStep_growth (k : ℕ) (E P : List WS) :
    (encList encWS (searchStep k E P)).length ≤
      (encList encWS P).length + (encList encWS E).length := by
  rw [searchStep_eq']
  cases h : argminBy (skey k) (cands k E P) with
  | none => simp
  | some X =>
    simp only [Option.elim_some, body]
    rw [encList_length_append]
    have hX := argminBy_mem h
    simp only [cands, List.mem_filter] at hX
    have hsub := mem_subsetsUpTo_sublist hX.1
    have h1 := encList_length_sublist encWS (List.filter_sublist (l := P)
      (p := fun f => !decide (f ∈ neighL X P)))
    have h2 := encList_length_sublist encWS (hsub.trans (List.filter_sublist (l := E)
      (p := fun e => !decide (e ∈ P))))
    rw [encList_length_reverse] at h2
    omega

end P2a

open P2a in
/-- The fuel is read in unary. -/
theorem searchL_polytime (k : ℕ) :
    ComputableTidilyInPolyTime (fun p : ℕ × List WS × List WS => searchL k p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encWS) (encList encWS))) (encList encWS) := by
  have hE : ComputableTidilyInPolyTime (fun p : ℕ × List WS × List WS => p.2.1)
      (encPair encUnary (encPair (encList encWS) (encList encWS))) (encList encWS) :=
    (ComputableTidilyInPolyTime.snd _ _).fst'
  have h := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (par := fun p : ℕ × List WS × List WS => p.2.1) (count := fun p => p.1)
    (init := fun p => p.2.2) (step := fun E P => searchStep k E P)
    hE (ComputableTidilyInPolyTime.fst _ _) (ComputableTidilyInPolyTime.snd _ _).snd'
    (searchStep_polytime k) (growth := fun p => (encList encWS p.2.1).length)
    hE.polyBounded_length (fun x state => searchStep_growth k x.2.1 state)
  exact h

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.PolyRepair =====

/-! Polynomial time of Phase II and of the two-phase core (fork P2b). -/

namespace WeightedThreeSetPacking.Main.Impl

open Turing.MultiTapeTM ComputableTidilyInPolyTime

abbrev P2b_encFL : List WS ↪ List Bool := encList encWS
abbrev P2b_encEA : List WS × List WS ↪ List Bool := encPair P2b_encFL P2b_encFL

theorem P2b_filterNotIn :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => p.1.filter fun e => !decide (e ∈ p.2))
      P2b_encEA P2b_encFL := by
  fun_prop

theorem P2b_hwNeigh :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => hw (neighL p.1 p.2)) P2b_encEA encQ :=
  hw_polytime.comp neighL_polytime

theorem P2b_candTest :
    ComputableTidilyInPolyTime (fun p : List WS × List WS =>
      !p.2.isEmpty && pdisj p.2 && qlt (hw (neighL p.2 p.1)) (hw p.2)) P2b_encEA encBool := by
  have h1 : ComputableTidilyInPolyTime (fun p : List WS × List WS => !p.2.isEmpty) P2b_encEA encBool := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : List WS × List WS => pdisj p.2) P2b_encEA encBool :=
    pdisj_polytime.comp (snd _ _)
  have h3 : ComputableTidilyInPolyTime (fun p : List WS × List WS =>
      qlt (hw (neighL p.2 p.1)) (hw p.2)) P2b_encEA encBool :=
    qlt_polytime.comp ((hw_polytime.comp (neighL_polytime.comp ((snd _ _).prod (fst _ _)))).prod
      (hw_polytime.comp (snd _ _)))
  have := bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)
  exact this

theorem P2b_repairCands :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => repairCandsL p.1 p.2) P2b_encEA
      (encList P2b_encFL) := by
  unfold repairCandsL
  exact filterWith P2b_candTest (snd _ _) ((subsetsUpTo_polytime 3).comp P2b_filterNotIn)

theorem P2b_pick_mem {α π : Type} (c : π → α → α → Bool) (par : π) :
    ∀ (l : List α) (b : α),
      l.foldl (fun best X => if c par best X then X else best) b = b ∨
        l.foldl (fun best X => if c par best X then X else best) b ∈ l
  | [], b => by simp
  | a :: l, b => by
    simp only [List.foldl_cons]
    rcases P2b_pick_mem c par l (if c par b a then a else b) with h | h
    · rw [h]; split
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A fold that keeps the current element or replaces it by the next one. -/
theorem P2b_pick {γ α π : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encP : π ↪ List Bool} {c : π → α → α → Bool} {par : γ → π} {list : γ → List α} (d : α)
    (hc : ComputableTidilyInPolyTime (fun p : (π × α) × α => c p.1.1 p.1.2 p.2)
      (encPair (encPair encP encA) encA) encBool)
    (hpar : ComputableTidilyInPolyTime par encIn encP)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime
      (fun x => (list x).foldl (fun best X => if c (par x) best X then X else best) d)
      encIn encA := by
  refine foldlWith (step := fun p best X => if c p best X then X else best) hpar hlist (const d)
    (cond hc (snd _ _) ((snd _ _).comp (fst _ _))) (B := fun x => (encA d).length +
      (encList encA (list x)).length) ((PolyBounded.const _).add hlist.polyBounded_length) ?_
  intro x i _
  rcases P2b_pick_mem c (par x) ((list x).take i) d with h | h
  · rw [h]; omega
  · have := SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) (list x) _
      (List.mem_of_mem_take h)
    omega

theorem P2b_groundUnion : ComputableTidilyInPolyTime groundUnionL P2b_encFL (encList encNat) := by
  unfold groundUnionL
  have : ComputableTidilyInPolyTime (fun X : List WS => X.flatMap Prod.fst) P2b_encFL
      (encList encNat) := by fun_prop
  exact canon_polytime.comp this

abbrev P2b_encEAX : (List WS × List WS) × List WS ↪ List Bool := encPair P2b_encEA P2b_encFL
abbrev P2b_encEAX' : (List WS × List WS) × WS ↪ List Bool := encPair P2b_encEA encWS

theorem P2b_gainLt :
    ComputableTidilyInPolyTime (fun p : (List WS × List WS) × List WS => gainLt p.1.1 p.1.2 p.2)
      P2b_encEAX encBool := by
  have hX : ComputableTidilyInPolyTime (fun p : (List WS × List WS) × List WS => p.1.2)
      P2b_encEAX P2b_encFL := (snd _ _).comp (fst _ _)
  have hY : ComputableTidilyInPolyTime (fun p : (List WS × List WS) × List WS => p.2)
      P2b_encEAX P2b_encFL := snd _ _
  have hA : ComputableTidilyInPolyTime (fun p : (List WS × List WS) × List WS => p.1.1)
      P2b_encEAX P2b_encFL := (fst _ _).comp (fst _ _)
  have hn : ∀ {f g : (List WS × List WS) × List WS → List WS},
      ComputableTidilyInPolyTime f P2b_encEAX P2b_encFL → ComputableTidilyInPolyTime g P2b_encEAX P2b_encFL →
      ComputableTidilyInPolyTime (fun p => hw (neighL (f p) (g p))) P2b_encEAX encQ :=
    fun hf hg => by have h := hw_polytime.comp (neighL_polytime.comp (hf.prod hg)); exact h
  have hs : ∀ {f g : (List WS × List WS) × List WS → Q},
      ComputableTidilyInPolyTime f P2b_encEAX encQ → ComputableTidilyInPolyTime g P2b_encEAX encQ →
      ComputableTidilyInPolyTime (fun p => qadd (f p) (g p)) P2b_encEAX encQ :=
    fun hf hg => by have h := qadd_polytime.comp (hf.prod hg); exact h
  have h1 := hs (hw_polytime.comp hX) (hn hY hA)
  have h2 := hs (hw_polytime.comp hY) (hn hX hA)
  have h3 : ComputableTidilyInPolyTime (fun p : (List WS × List WS) × List WS =>
      qlt (qadd (hw p.1.2) (hw (neighL p.2 p.1.1))) (qadd (hw p.2) (hw (neighL p.1.2 p.1.1))))
      P2b_encEAX encBool := by have h := qlt_polytime.comp (h1.prod h2); exact h
  unfold gainLt
  exact h3

theorem P2b_gainQ :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => gainQ p.1 p.2) P2b_encEA encQ := by
  unfold gainQ
  have h := qsub_polytime.comp ((hw_polytime.comp (snd _ _)).prod
    (hw_polytime.comp (neighL_polytime.comp ((snd _ _).prod (fst _ _)))))
  exact h

abbrev P2b_encEAU : (List WS × List WS) × List ℕ ↪ List Bool := encPair P2b_encEA (encList encNat)

theorem P2b_encLe :
    ComputableTidilyInPolyTime (fun p : (((List WS × List WS) × List ℕ) × List WS) × List WS =>
      decide (encFam 3 (p.1.2.map Prod.fst) ≤ encFam 3 (p.2.map Prod.fst)))
      (encPair (encPair P2b_encEAU P2b_encFL) P2b_encFL) encBool := by
  have hm : ComputableTidilyInPolyTime (fun X : List WS => encFam 3 (X.map Prod.fst)) P2b_encFL
      encNat := by
    have h0 : ComputableTidilyInPolyTime (fun X : List WS => X.map Prod.fst) P2b_encFL
      (encList (encList encNat)) := by fun_prop
    have h := (encFam_polytime 3).comp h0
    exact h
  have h1 : ComputableTidilyInPolyTime
      (fun p : (((List WS × List WS) × List ℕ) × List WS) × List WS =>
        encFam 3 (p.1.2.map Prod.fst)) (encPair (encPair P2b_encEAU P2b_encFL) P2b_encFL) encNat :=
    by have h := hm.comp ((snd P2b_encEAU P2b_encFL).comp (fst (encPair P2b_encEAU P2b_encFL) P2b_encFL)); exact h
  have h2 : ComputableTidilyInPolyTime
      (fun p : (((List WS × List WS) × List ℕ) × List WS) × List WS =>
        encFam 3 (p.2.map Prod.fst)) (encPair (encPair P2b_encEAU P2b_encFL) P2b_encFL) encNat :=
    by have h := hm.comp (snd (encPair P2b_encEAU P2b_encFL) P2b_encFL); exact h
  exact binary_le' h1 h2

theorem P2b_representative :
    ComputableTidilyInPolyTime (fun x : (List WS × List WS) × List ℕ =>
      representativeL x.1.1 x.1.2 x.2) P2b_encEAU P2b_encFL := by
  have hc : ComputableTidilyInPolyTime (fun x : (List WS × List WS) × List ℕ =>
      repairCandsL x.1.1 x.1.2) P2b_encEAU (encList P2b_encFL) := by
    have h := P2b_repairCands.comp (fst P2b_encEA (encList encNat)); exact h
  have hg : ComputableTidilyInPolyTime (fun p : ((List WS × List WS) × List ℕ) × List WS =>
      groundUnionL p.2) (encPair P2b_encEAU P2b_encFL) (encList encNat) := by
    have h := P2b_groundUnion.comp (snd P2b_encEAU P2b_encFL); exact h
  have hu : ComputableTidilyInPolyTime (fun p : ((List WS × List WS) × List ℕ) × List WS =>
      p.1.2) (encPair P2b_encEAU P2b_encFL) (encList encNat) := by
    have h := (snd P2b_encEA (encList encNat)).comp (fst P2b_encEAU P2b_encFL); exact h
  have ht : ComputableTidilyInPolyTime (fun p : ((List WS × List WS) × List ℕ) × List WS =>
      decide (groundUnionL p.2 = p.1.2)) (encPair P2b_encEAU P2b_encFL) encBool := decide_eq' hg hu
  have hf := filterWithInput (test := fun x X => decide (groundUnionL X = x.2)) hc ht
  have hs := selSort_polytime (γ := (List WS × List WS) × List ℕ) (α := List WS)
    (encIn := P2b_encEAU) (encA := P2b_encFL) (le := fun _ X Y => decide (encFam 3 (X.map Prod.fst) ≤
    encFam 3 (Y.map Prod.fst))) P2b_encLe hf
  have hA : ComputableTidilyInPolyTime (fun x : (List WS × List WS) × List ℕ => x.1.2)
      P2b_encEAU P2b_encFL := by
    have h := (snd P2b_encFL P2b_encFL).comp (fst P2b_encEA (encList encNat)); exact h
  have hp := P2b_pick (γ := (List WS × List WS) × List ℕ) (α := List WS) (π := List WS)
    (encIn := P2b_encEAU) (encA := P2b_encFL) (encP := P2b_encFL) (c := gainLt) [] P2b_gainLt hA hs
  unfold representativeL
  exact hp

theorem P2b_aux :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => auxL p.1 p.2) P2b_encEA P2b_encFL := by
  have hm : ComputableTidilyInPolyTime (fun p : List WS × List WS =>
      (repairCandsL p.1 p.2).map groundUnionL) P2b_encEA (encList (encList encNat)) := by
    have h := (map P2b_groundUnion).comp P2b_repairCands; exact h
  have hd : ComputableTidilyInPolyTime (fun p : List WS × List WS =>
      dedupL ((repairCandsL p.1 p.2).map groundUnionL)) P2b_encEA (encList (encList encNat)) := by
    have h := (dedupL_polytime (encA := encList encNat)).comp hm; exact h
  have hA : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List ℕ => q.1.2)
      P2b_encEAU P2b_encFL := by
    have h := (snd P2b_encFL P2b_encFL).comp (fst P2b_encEA (encList encNat)); exact h
  have hq : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List ℕ =>
      gainQ q.1.2 (representativeL q.1.1 q.1.2 q.2)) P2b_encEAU encQ := by
    have h := P2b_gainQ.comp (hA.prod P2b_representative); exact h
  have hf : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List ℕ =>
      (q.2, gainQ q.1.2 (representativeL q.1.1 q.1.2 q.2))) P2b_encEAU encWS :=
    (snd P2b_encEA (encList encNat)).prod hq
  have h := mapWithInput (γ := List WS × List WS) (α := List ℕ) (β := WS) (encIn := P2b_encEA)
    (encA := encList encNat) (encB := encWS)
    (f := fun p U => (U, gainQ p.2 (representativeL p.1 p.2 U))) hd hf
  unfold auxL
  exact h

abbrev P2b_encPW : List WS × Q ↪ List Bool := encPair P2b_encFL encQ

/-- The scaled weight of `F` relative to `(E, W)`. -/
def P2b_sc (p : (List WS × Q) × WS) : ℕ :=
  (11 * p.1.1.length * p.2.2.1 * p.1.2.2) / (p.1.2.1 * p.2.2.2)

theorem P2b_sc_polytime : ComputableTidilyInPolyTime P2b_sc (encPair P2b_encPW encWS) encNat := by
  have hE : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.1.1)
      (encPair P2b_encPW encWS) P2b_encFL := by
    have h := (fst P2b_encFL encQ).comp (fst P2b_encPW encWS); exact h
  have hW : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.1.2)
      (encPair P2b_encPW encWS) encQ := by
    have h := (snd P2b_encFL encQ).comp (fst P2b_encPW encWS); exact h
  have hF : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.2.2)
      (encPair P2b_encPW encWS) encQ := by
    have h := (snd (encList encNat) encQ).comp (snd P2b_encPW encWS); exact h
  have hn : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.1.1.length)
      (encPair P2b_encPW encWS) encNat := by
    have h := unary_to_binary.comp ((length_list encWS).comp hE); exact h
  have h1 : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.2.2.1)
      (encPair P2b_encPW encWS) encNat := by have h := (fst encNat encNat).comp hF; exact h
  have h2 : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.2.2.2)
      (encPair P2b_encPW encWS) encNat := by have h := (snd encNat encNat).comp hF; exact h
  have h3 : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.1.2.1)
      (encPair P2b_encPW encWS) encNat := by have h := (fst encNat encNat).comp hW; exact h
  have h4 : ComputableTidilyInPolyTime (fun p : (List WS × Q) × WS => p.1.2.2)
      (encPair P2b_encPW encWS) encNat := by have h := (snd encNat encNat).comp hW; exact h
  have h11 : ComputableTidilyInPolyTime (fun _ : (List WS × Q) × WS => 11)
      (encPair P2b_encPW encWS) encNat := const _
  have hnum := binary_mul' (binary_mul' (binary_mul' h11 hn) h1) h4
  have hden := binary_mul' h3 h2
  have h := binary_div' hnum hden
  exact h

theorem P2b_scaledBerman_eq (E : List WS) : scaledBermanL E =
    if E.isEmpty then [] else
      (fun par : List WS × Q =>
        (fun surv : List WS => searchL 9 (121 * E.length ^ 3 + 1) surv (hyperGreedyL surv))
          ((E.filter fun F => decide (0 < P2b_sc (par, F))).map
            fun F => (F.1, ((P2b_sc (par, F), 1) : Q))))
        (E, hw (hyperGreedyL E)) := rfl

theorem P2b_scaledBerman : ComputableTidilyInPolyTime scaledBermanL P2b_encFL P2b_encFL := by
  have hpar : ComputableTidilyInPolyTime (fun E : List WS => (E, hw (hyperGreedyL E)))
      P2b_encFL P2b_encPW := by
    have h := (id' (encIn := P2b_encFL)).prod (hw_polytime.comp hyperGreedyL_polytime); exact h
  have hsc : ComputableTidilyInPolyTime (fun q : List WS × WS => P2b_sc ((q.1, hw (hyperGreedyL q.1)), q.2))
      (encPair P2b_encFL encWS) encNat := by
    have h := P2b_sc_polytime.comp ((hpar.comp (fst P2b_encFL encWS)).prod (snd P2b_encFL encWS)); exact h
  have htest : ComputableTidilyInPolyTime (fun q : List WS × WS =>
      decide (0 < P2b_sc ((q.1, hw (hyperGreedyL q.1)), q.2))) (encPair P2b_encFL encWS) encBool := by
    have h := binary_lt' (const (encIn := encPair P2b_encFL encWS) 0) hsc; exact h
  have hfil := filterWithInput (γ := List WS) (α := WS) (encIn := P2b_encFL) (encA := encWS)
    (test := fun E F => decide (0 < P2b_sc ((E, hw (hyperGreedyL E)), F))) id' htest
  have hmf : ComputableTidilyInPolyTime (fun q : List WS × WS =>
      (q.2.1, ((P2b_sc ((q.1, hw (hyperGreedyL q.1)), q.2), 1) : Q))) (encPair P2b_encFL encWS) encWS := by
    have h := ((fst (encList encNat) encQ).comp (snd P2b_encFL encWS)).prod
      (hsc.prod (const (encIn := encPair P2b_encFL encWS) (encMid := encNat) 1)); exact h
  have hsurv := mapWithInput (γ := List WS) (α := WS) (β := WS) (encIn := P2b_encFL) (encA := encWS)
    (encB := encWS) (f := fun E F => (F.1, ((P2b_sc ((E, hw (hyperGreedyL E)), F), 1) : Q))) hfil hmf
  have hfuel : ComputableTidilyInPolyTime (fun E : List WS => 121 * E.length ^ 3 + 1) P2b_encFL
      encUnary := by
    have hl := length_list encWS
    have h1 := (unary_pow 3).comp hl
    have h2 := unary_mul.comp ((const (encIn := P2b_encFL) (encMid := encUnary) 121).prod h1)
    have h3 := unary_add.comp (h2.prod (const (encIn := P2b_encFL) (encMid := encUnary) 1))
    exact h3
  have hs := (searchL_polytime 9).comp (hfuel.prod (hsurv.prod (hyperGreedyL_polytime.comp hsurv)))
  have hc := cond (listIsEmpty' encWS) (const (encIn := P2b_encFL) (encMid := P2b_encFL) []) hs
  have hfun : scaledBermanL = fun E => if E.isEmpty then [] else
      ((fun p : ℕ × List WS × List WS => searchL 9 p.1 p.2.1 p.2.2) ∘
        fun E => (121 * E.length ^ 3 + 1,
          (List.map (fun F => (F.1, ((P2b_sc ((E, hw (hyperGreedyL E)), F), 1) : Q)))
            (List.filter (fun F => decide (0 < P2b_sc ((E, hw (hyperGreedyL E)), F))) E)),
          hyperGreedyL (List.map (fun F => (F.1, ((P2b_sc ((E, hw (hyperGreedyL E)), F), 1) : Q)))
            (List.filter (fun F => decide (0 < P2b_sc ((E, hw (hyperGreedyL E)), F))) E)))) E := by
    funext E; rfl
  rw [hfun]
  exact hc

theorem P2b_notMem {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List WS} {value : γ → WS}
    (hl : ComputableTidilyInPolyTime list encIn P2b_encFL)
    (hv : ComputableTidilyInPolyTime value encIn encWS) :
    ComputableTidilyInPolyTime (fun x => !decide (value x ∈ list x)) encIn encBool := by
  have h := bool_not.comp (decide_mem hl hv)
  exact h

irreducible_def P2b_sel (p : List WS × List WS) : List (List WS) :=
  (scaledBermanL (auxL p.1 p.2)).map fun U => representativeL p.1 p.2 U.1

irreducible_def P2b_nb (p : List WS × List WS) : List WS :=
  (P2b_sel p).flatMap fun X => neighL X p.2

theorem P2b_repairedL_eq (p : List WS × List WS) : repairedL p.1 p.2 =
    (p.2.filter fun a => !decide (a ∈ P2b_nb p)) ++ (P2b_sel p).flatMap id := by
  rw [P2b_nb_def, P2b_sel_def]; rfl

theorem P2b_sel_polytime : ComputableTidilyInPolyTime P2b_sel P2b_encEA (encList P2b_encFL) := by
  have hsb : ComputableTidilyInPolyTime (fun p : List WS × List WS => scaledBermanL (auxL p.1 p.2))
      P2b_encEA P2b_encFL := by have h := P2b_scaledBerman.comp P2b_aux; exact h
  have hrep : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × WS =>
      representativeL q.1.1 q.1.2 q.2.1) P2b_encEAX' P2b_encFL := by
    have h := P2b_representative.comp ((fst P2b_encEA encWS).prod
      ((fst (encList encNat) encQ).comp (snd P2b_encEA encWS))); exact h
  have hsel := mapWithInput (γ := List WS × List WS) (α := WS) (β := List WS) (encIn := P2b_encEA)
    (encA := encWS) (encB := P2b_encFL) (f := fun p U => representativeL p.1 p.2 U.1) hsb hrep
  have he : P2b_sel = fun p => (scaledBermanL (auxL p.1 p.2)).map fun U => representativeL p.1 p.2 U.1 := by
    funext p; rw [P2b_sel_def]
  rw [he]; exact hsel

theorem P2b_nb_polytime : ComputableTidilyInPolyTime P2b_nb P2b_encEA P2b_encFL := by
  have hnf : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × List WS =>
      neighL q.2 q.1.2) (encPair P2b_encEA P2b_encFL) P2b_encFL := by
    have h := neighL_polytime.comp ((snd P2b_encEA P2b_encFL).prod
      ((snd P2b_encFL P2b_encFL).comp (fst P2b_encEA P2b_encFL))); exact h
  have hnb := flatMapWithInput (γ := List WS × List WS) (α := List WS) (β := WS) (encIn := P2b_encEA)
    (encA := P2b_encFL) (encB := encWS) (f := fun p X => neighL X p.2) P2b_sel_polytime hnf
  have he : P2b_nb = fun p => (P2b_sel p).flatMap fun X => neighL X p.2 := by
    funext p; rw [P2b_nb_def]
  rw [he]; exact hnb

theorem P2b_repaired :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => repairedL p.1 p.2) P2b_encEA P2b_encFL := by
  have htest : ComputableTidilyInPolyTime (fun q : (List WS × List WS) × WS =>
      !decide (q.2 ∈ P2b_nb q.1)) (encPair P2b_encEA encWS) encBool := by
    have h := P2b_notMem (P2b_nb_polytime.comp (fst P2b_encEA encWS)) (snd P2b_encEA encWS)
    exact h
  have hA : ComputableTidilyInPolyTime (fun p : List WS × List WS => p.2) P2b_encEA P2b_encFL := snd _ _
  have hfil := filterWithInput (γ := List WS × List WS) (α := WS) (encIn := P2b_encEA) (encA := encWS)
    (test := fun p a => !decide (a ∈ P2b_nb p)) hA htest
  have hfl : ComputableTidilyInPolyTime (fun p : List WS × List WS => (P2b_sel p).flatMap id)
      P2b_encEA P2b_encFL := by
    have h := (flatten encWS).comp P2b_sel_polytime
    simpa only [Function.comp_def, List.flatten_eq_flatMap] using h
  have h := listAppend' hfil hfl
  have he : (fun p : List WS × List WS => repairedL p.1 p.2) = fun p =>
      (p.2.filter fun a => !decide (a ∈ P2b_nb p)) ++ (P2b_sel p).flatMap id := by
    funext p; exact P2b_repairedL_eq p
  rw [he]; exact h

theorem P2b_core :
    ComputableTidilyInPolyTime (fun p : ℕ × List WS => coreL p.1 p.2)
      (encPair encUnary P2b_encFL) P2b_encFL := by
  have hE : ComputableTidilyInPolyTime (fun p : ℕ × List WS => p.2) (encPair encUnary P2b_encFL)
      P2b_encFL := snd _ _
  have hs := (searchL_polytime (3 * s₀)).comp ((fst encUnary P2b_encFL).prod
    (hE.prod (hyperGreedyL_polytime.comp hE)))
  have h := P2b_repaired.comp (hE.prod hs)
  unfold coreL
  exact h


theorem repairedL_polytime :
    ComputableTidilyInPolyTime (fun p : List WS × List WS => repairedL p.1 p.2)
      (encPair (encList encWS) (encList encWS)) (encList encWS) :=
  P2b_repaired

/-- The Phase I fuel is read in unary. -/
theorem coreL_polytime :
    ComputableTidilyInPolyTime (fun p : ℕ × List WS => coreL p.1 p.2)
      (encPair encUnary (encList encWS)) (encList encWS) :=
  P2b_core

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.PolyStages =====

/-! Polynomial time of the whole implementation on arbitrary record lists (fork P2c). -/

namespace WeightedThreeSetPacking.Main.Impl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def P2c_wbar (c : ℕ × Q) (H : WS) : ℕ :=
  (2500 * c.1 ^ 2 * H.2.1 * c.2.2) / (1727 * c.2.1 * H.2.2)

theorem P2c_wbar_polytime :
    ComputableTidilyInPolyTime (fun p : (ℕ × Q) × WS => P2c_wbar p.1 p.2)
      (encPair (encPair encNat encQ) encWS) encNat := by
  unfold P2c_wbar; fun_prop

theorem P2c_fuel_polytime :
    ComputableTidilyInPolyTime (fun n : ℕ => 3 * n ^ 5 + 1) encUnary encUnary := by
  fun_prop

def P2c_SF (x : List WS × WS) : List WS := x.1.filter fun H => ldisj H.1 x.2.1

def P2c_c (x : List WS × WS) : ℕ × Q := (x.1.length, hw (hyperGreedyL (P2c_SF x)))

def P2c_SF' (x : List WS × WS) : List WS :=
  ((P2c_SF x).filter fun H => decide (0 < P2c_wbar (P2c_c x) H)).map
    fun H => (H.1, ((P2c_wbar (P2c_c x) H, 1) : Q))

def P2c_core (x : List WS × WS) : List (List ℕ) :=
  (coreL (3 * x.1.length ^ 5 + 1) (P2c_SF' x)).map Prod.fst

theorem P2c_candL_eq (x : List WS × WS) : candL x.1 x.2 =
    if (P2c_SF x).isEmpty then [x.2] else
    x.1.filter fun H => decide (H.1 = x.2.1) || decide (H.1 ∈ P2c_core x) := rfl

abbrev P2c_encX : List WS × WS ↪ List Bool := encPair (encList encWS) encWS

theorem P2c_SF_polytime : ComputableTidilyInPolyTime P2c_SF P2c_encX (encList encWS) := by
  unfold P2c_SF
  exact filterWithInput (fst _ _)
    (ldisj_polytime.comp (((fst _ _).comp (snd _ _)).prod
      ((fst _ _).comp ((snd _ _).comp (fst _ _)))))

theorem P2c_c_polytime : ComputableTidilyInPolyTime P2c_c P2c_encX (encPair encNat encQ) := by
  unfold P2c_c
  exact (unary_to_binary.comp ((length_list encWS).comp (fst _ _))).prod
    (hw_polytime.comp (hyperGreedyL_polytime.comp P2c_SF_polytime))

theorem P2c_SF'_polytime : ComputableTidilyInPolyTime P2c_SF' P2c_encX (encList encWS) := by
  unfold P2c_SF'
  have hfilt : ComputableTidilyInPolyTime
      (fun x => (P2c_SF x).filter fun H => decide (0 < P2c_wbar (P2c_c x) H)) P2c_encX
      (encList encWS) :=
    filterWith (test := fun p : (ℕ × Q) × WS => decide (0 < P2c_wbar p.1 p.2))
      (binary_lt' (const 0) P2c_wbar_polytime) P2c_c_polytime P2c_SF_polytime
  exact mapWith (f := fun p : (ℕ × Q) × WS => (p.2.1, ((P2c_wbar p.1 p.2, 1) : Q)))
    (((fst _ _).comp (snd _ _)).prod (P2c_wbar_polytime.prod (const 1))) P2c_c_polytime hfilt

set_option maxRecDepth 100000 in
theorem P2c_core_polytime : ComputableTidilyInPolyTime P2c_core P2c_encX (encList (encList encNat)) := by
  have hfuel : ComputableTidilyInPolyTime (fun x : List WS × WS => 3 * x.1.length ^ 5 + 1)
      P2c_encX encUnary := P2c_fuel_polytime.comp ((length_list encWS).comp (fst _ _))
  have h0 := coreL_polytime.comp (hfuel.prod P2c_SF'_polytime)
  have h1 := (map (fst (encList encNat) encQ)).comp h0
  unfold P2c_core
  exact h1

theorem P2c_candL_polytime :
    ComputableTidilyInPolyTime (fun x : List WS × WS => candL x.1 x.2) P2c_encX (encList encWS) := by
  simp only [P2c_candL_eq]
  refine cond ((listIsEmpty' encWS).comp P2c_SF_polytime) (cons' (snd _ _) (const [])) ?_
  exact filterWith
    (test := fun p : (List ℕ × List (List ℕ)) × WS => decide (p.2.1 = p.1.1) || decide (p.2.1 ∈ p.1.2))
    (by fun_prop) (((fst _ _).comp (snd _ _)).prod P2c_core_polytime) (fst _ _)

def P2c_wstep (best P : List WS) : List WS := if qlt (hw best) (hw P) then P else best

theorem P2c_foldl_mem (l : List (List WS)) (b : List WS) :
    l.foldl P2c_wstep b = b ∨ l.foldl P2c_wstep b ∈ l := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (P2c_wstep b a) with h | h
    · rw [h]; unfold P2c_wstep; split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

def P2c_wlist (E : List WS) : List (List WS) :=
  (selSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) E).map (candL E)

theorem P2c_wlist_polytime :
    ComputableTidilyInPolyTime P2c_wlist (encList encWS) (encList (encList encWS)) := by
  have hsel : ComputableTidilyInPolyTime
      (fun E : List WS => selSort (fun F H => decide (encSet F.1 ≤ encSet H.1)) E)
      (encList encWS) (encList encWS) :=
    selSort_polytime (le := fun (_ : List WS) (F H : WS) => decide (encSet F.1 ≤ encSet H.1))
      (binary_le' (encSet_polytime.comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))
        (encSet_polytime.comp ((fst _ _).comp (snd _ _)))) id'
  exact mapWith (f := fun p : List WS × WS => candL p.1 p.2) P2c_candL_polytime id' hsel

theorem P2c_wrapperL_polytime :
    ComputableTidilyInPolyTime wrapperL (encList encWS) (encList encWS) := by
  have hstep : ComputableTidilyInPolyTime (fun p : List WS × List WS => P2c_wstep p.1 p.2)
      (encPair (encList encWS) (encList encWS)) (encList encWS) := by
    unfold P2c_wstep
    exact cond (qlt_polytime.comp ((hw_polytime.comp (fst _ _)).prod (hw_polytime.comp (snd _ _))))
      (snd _ _) (fst _ _)
  have h := foldl' (encA := encList encWS) (encL := encList (encList encWS))
    (list := P2c_wlist) (init := fun _ => ([] : List WS)) (step := P2c_wstep)
    P2c_wlist_polytime (const []) hstep
    (B := fun E => (encList (encList encWS) (P2c_wlist E)).length)
    P2c_wlist_polytime.polyBounded_length (fun E i _ => by
      rcases P2c_foldl_mem ((P2c_wlist E).take i) [] with h | h
      · rw [h]; simp
      · exact SizedListEncoding.length_elem_le (encA := encList encWS) _ _
          ((List.take_sublist i _).subset h))
  exact h

theorem P2c_weighted_polytime :
    ComputableTidilyInPolyTime weighted (encList encRec) (encList encWS) := by
  unfold weighted
  exact map ((canon_polytime.comp (fst _ _)).prod
    (((fst _ _).comp (snd _ _)).prod ((snd _ _).comp (snd _ _))))

theorem coreImpl_polytime :
    ComputableTidilyInPolyTime coreImpl (encList encRec) (encList (encList encNat)) := by
  have hWP : ComputableTidilyInPolyTime (fun R : List Rec => (wrapperL (weighted R)).map Prod.fst)
      (encList encRec) (encList (encList encNat)) :=
    (map (fst (encList encNat) encQ)).comp (P2c_wrapperL_polytime.comp P2c_weighted_polytime)
  have hfilt := filterWith (test := fun p : List (List ℕ) × Rec => decide (canon p.2.1 ∈ p.1))
    (decide_mem (fst _ _) (canon_polytime.comp ((fst _ _).comp (snd _ _)))) hWP id'
  exact (map (fst (encList encNat) (encPair encNat encNat))).comp hfilt

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.IO =====

/-! Parsing the input word and printing the output word (fork P3). -/

namespace WeightedThreeSetPacking.Main.Impl

open Turing.MultiTapeTM

theorem P3_toBits : ComputableTidilyInPolyTime (fun w : List Bool => w) (encList encBool) encBits :=
  (bits_encList_polyTime encBool).2.tidy

theorem P3_ofBits : ComputableTidilyInPolyTime (fun w : List Bool => w) encBits (encList encBool) :=
  (bits_encList_polyTime encBool).1.tidy

theorem P3_rep : ComputableTidilyInPolyTime (fun k : ℕ => List.replicate k true) encUnary encBits :=
  ComputableTidilyInPolyTime.of_eq fun _ => rfl

theorem P3_encodeNatural :
    ComputableTidilyInPolyTime encodeNatural encNat encBits := by
  unfold encodeNatural
  have hb : ComputableTidilyInPolyTime Nat.bits encNat encBits := ComputableTidilyInPolyTime.natBits
  have hl : ComputableTidilyInPolyTime (fun n : ℕ => n.bits.length) encNat encUnary :=
    ComputableTidilyInPolyTime.length_bits_comp hb
  have hr := P3_rep.comp hl
  exact ((hr.bitsAppend (ComputableTidilyInPolyTime.const [false])).bitsAppend hb)


theorem P3_flatMapBits {α : Type} {encA : α ↪ List Bool} {g : α → List Bool}
    (hg : ComputableTidilyInPolyTime g encA encBits) :
    ComputableTidilyInPolyTime (fun l : List α => l.flatMap g) (encList encA) encBits := by
  have h : ComputableTidilyInPolyTime (fun l : List α => l.flatMap fun a => g a)
      (encList encA) (encList encBool) :=
    ComputableTidilyInPolyTime.flatMapWithInput ComputableTidilyInPolyTime.id'
      (P3_ofBits.comp (hg.comp (ComputableTidilyInPolyTime.snd _ _)))
  exact P3_toBits.comp h

theorem P3_lenNat {α : Type} {encA : α ↪ List Bool} :
    ComputableTidilyInPolyTime (fun l : List α => l.length) (encList encA) encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.length_list encA)

theorem P3_encodeNaturalList :
    ComputableTidilyInPolyTime encodeNaturalList (encList encNat) encBits := by
  unfold encodeNaturalList
  exact (P3_encodeNatural.comp P3_lenNat).bitsAppend (P3_flatMapBits P3_encodeNatural)

theorem encodeOutput_polytime :
    ComputableTidilyInPolyTime encodeOutput (encList (encList encNat)) encBits := by
  unfold encodeOutput
  exact (P3_encodeNatural.comp P3_lenNat).bitsAppend (P3_flatMapBits P3_encodeNaturalList)


def P3_tokStep (s : List Bool × List ℕ) : List Bool × List ℕ :=
  if s.1.isEmpty then s else
  (s.1.drop (s.1.idxOf false + s.1.idxOf false + 1),
    s.2 ++ [ofBits ((s.1.drop (s.1.idxOf false + 1)).take (s.1.idxOf false))])

theorem P3_tokStep_polytime :
    ComputableTidilyInPolyTime P3_tokStep (encPair encBits (encList encNat))
      (encPair encBits (encList encNat)) := by
  unfold P3_tokStep
  have h1 := ComputableTidilyInPolyTime.fst encBits (encList encNat)
  have h2 := ComputableTidilyInPolyTime.snd encBits (encList encNat)
  have hk : ComputableTidilyInPolyTime (fun s : List Bool × List ℕ => s.1.idxOf false)
      (encPair encBits (encList encNat)) encUnary :=
    ComputableTidilyInPolyTime.idxOfWithInput
      (((bits_encList_polyTime encBool).1.tidy).comp h1) (ComputableTidilyInPolyTime.const false)
  have hadd := ComputableTidilyInPolyTime.unary_add
  have hk1 : ComputableTidilyInPolyTime (fun s : List Bool × List ℕ => s.1.idxOf false + 1)
      (encPair encBits (encList encNat)) encUnary :=
    hadd.comp (hk.prod (ComputableTidilyInPolyTime.const 1))
  have hk2 : ComputableTidilyInPolyTime
      (fun s : List Bool × List ℕ => s.1.idxOf false + s.1.idxOf false + 1)
      (encPair encBits (encList encNat)) encUnary :=
    hadd.comp ((hadd.comp (hk.prod hk)).prod (ComputableTidilyInPolyTime.const 1))
  have hrest := ComputableTidilyInPolyTime.bitsDropWithInput h1 hk2
  have hpay := ComputableTidilyInPolyTime.bitsTakeWithInput
    (ComputableTidilyInPolyTime.bitsDropWithInput h1 hk1) hk
  have htok := ComputableTidilyInPolyTime.bitsToNat.comp hpay
  have happ := ComputableTidilyInPolyTime.listAppend' h2
    (ComputableTidilyInPolyTime.cons' htok (ComputableTidilyInPolyTime.const []))
  have hc := ComputableTidilyInPolyTime.bitsIsEmpty.comp h1
  exact hc.ite' ComputableTidilyInPolyTime.id' (hrest.prod happ)


def P3_tokens (w : List Bool) : List ℕ := (P3_tokStep^[w.length] (w, [])).2

theorem P3_ofBits_len (w : List Bool) : (ofBits w).bits.length ≤ w.length := by
  rw [bits_ofBits]
  exact (List.rdropWhile_prefix (l := w) (p := fun b => !b)).length_le

theorem P3_tokStep_size (s : List Bool × List ℕ) :
    (encPair encBits (encList encNat) (P3_tokStep s)).length ≤
      (encPair encBits (encList encNat) s).length + 1 := by
  unfold P3_tokStep
  split
  · omega
  · rename_i hne
    have hr : s.1 ≠ [] := by simpa using hne
    have hp := P3_ofBits_len ((s.1.drop (s.1.idxOf false + 1)).take (s.1.idxOf false))
    simp only [List.length_take, List.length_drop] at hp
    simp only [encPair_apply, List.length_append, length_frame, encBits_apply, encList_append,
      encList_cons, encList_nil, encNat_apply, List.length_drop, List.append_nil]
    have : s.1.length ≠ 0 := by simpa using hr
    omega

theorem P3_tokens_polytime : ComputableTidilyInPolyTime P3_tokens encBits (encList encNat) := by
  unfold P3_tokens
  have h := ComputableTidilyInPolyTime.iterate_of_bounded_growth (encIn := encBits)
    (encState := encPair encBits (encList encNat)) (count := fun w : List Bool => w.length)
    (init := fun w => (w, [])) ComputableTidilyInPolyTime.length_bits
    (ComputableTidilyInPolyTime.id'.prod (ComputableTidilyInPolyTime.const []))
    P3_tokStep_polytime P3_tokStep_size
  exact (ComputableTidilyInPolyTime.snd encBits (encList encNat)).comp h

theorem P3_idxOf_enc (m : ℕ) (l : List Bool) :
    (List.replicate m true ++ false :: l).idxOf false = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]

theorem P3_ofBits_bits (n : ℕ) : ofBits n.bits = n := Nat.foldr_bit_bits n

theorem P3_tokStep_enc (n : ℕ) (w : List Bool) (acc : List ℕ) :
    P3_tokStep (encodeNatural n ++ w, acc) = (w, acc ++ [n]) := by
  have hk : (encodeNatural n ++ w).idxOf false = n.bits.length := by
    unfold encodeNatural
    simp [List.append_assoc]

  unfold P3_tokStep
  simp only [hk]
  have hne : (encodeNatural n ++ w).isEmpty = false := by
    simp [encodeNatural]
  rw [if_neg (by simp [hne])]
  unfold encodeNatural
  have h1 : (List.replicate n.bits.length true ++ [false] ++ n.bits ++ w).drop
      (n.bits.length + 1) = n.bits ++ w := by
    rw [show List.replicate n.bits.length true ++ [false] ++ n.bits ++ w =
      (List.replicate n.bits.length true ++ [false]) ++ (n.bits ++ w) by simp]
    exact List.drop_left' (by simp)
  have h2 : (List.replicate n.bits.length true ++ [false] ++ n.bits ++ w).drop
      (n.bits.length + n.bits.length + 1) = w := by
    exact List.drop_left' (by simp; omega)
  rw [h1, h2, List.take_left' rfl, P3_ofBits_bits]

theorem P3_tokStep_nil (acc : List ℕ) : P3_tokStep ([], acc) = ([], acc) := by
  simp [P3_tokStep]

theorem P3_iter_nil (k : ℕ) (acc : List ℕ) : P3_tokStep^[k] ([], acc) = ([], acc) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, P3_tokStep_nil, ih]

theorem P3_iter_enc (ns : List ℕ) (w : List Bool) (acc : List ℕ) :
    P3_tokStep^[ns.length] (ns.flatMap encodeNatural ++ w, acc) = (w, acc ++ ns) := by
  induction ns generalizing acc with
  | nil => simp
  | cons n ns ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      P3_tokStep_enc, ih]
    simp

theorem P3_length_flatMap_enc (ns : List ℕ) : ns.length ≤ (ns.flatMap encodeNatural).length := by
  induction ns with
  | nil => simp
  | cons n ns ih => simp [List.flatMap_cons, encodeNatural]; omega

theorem P3_tokens_flatMap (ns : List ℕ) : P3_tokens (ns.flatMap encodeNatural) = ns := by
  unfold P3_tokens
  have h := P3_length_flatMap_enc ns
  rw [show (ns.flatMap encodeNatural).length =
      ((ns.flatMap encodeNatural).length - ns.length) + ns.length by omega,
    Function.iterate_add_apply]
  have := P3_iter_enc ns [] []
  rw [List.append_nil] at this
  rw [this, P3_iter_nil]
  simp

abbrev P3_St := (ℕ × ℕ) × (Rec × List Rec)

abbrev P3_encSt : P3_St ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encRec (encList encRec))

def P3_recStep (s : P3_St) (t : ℕ) : P3_St :=
  if s.1.1 = 0 then
    (if t = 0 then (2, 0) else (1, t), (([], 0, 0), s.2.2))
  else if s.1.1 = 1 then
    (if s.1.2 ≤ 1 then (2, 0) else (1, s.1.2 - 1), ((s.2.1.1 ++ [t], s.2.1.2), s.2.2))
  else if s.1.1 = 2 then
    ((3, 0), ((s.2.1.1, t, s.2.1.2.2), s.2.2))
  else ((0, 0), (([], 0, 0), s.2.2 ++ [(s.2.1.1, s.2.1.2.1, t)]))

theorem P3_recStep_polytime :
    ComputableTidilyInPolyTime (fun p : P3_St × ℕ => P3_recStep p.1 p.2)
      (encPair P3_encSt encNat) P3_encSt := by
  unfold P3_recStep
  have hs := ComputableTidilyInPolyTime.fst P3_encSt encNat
  have ht := ComputableTidilyInPolyTime.snd P3_encSt encNat
  have hph := hs.fst'.fst'
  have hr := hs.fst'.snd'
  have hp := hs.snd'.fst'
  have hR := hs.snd'.snd'
  have c0 : ∀ n : ℕ, ComputableTidilyInPolyTime (fun _ : P3_St × ℕ => n)
      (encPair P3_encSt encNat) encNat := fun n => ComputableTidilyInPolyTime.const n
  have cE : ComputableTidilyInPolyTime (fun _ : P3_St × ℕ => (([], 0, 0) : Rec))
      (encPair P3_encSt encNat) encRec := ComputableTidilyInPolyTime.const _
  -- phase 0
  have b0 : ComputableTidilyInPolyTime
      (fun p : P3_St × ℕ => ((if p.2 = 0 then (2, 0) else (1, p.2) : ℕ × ℕ),
        ((([], 0, 0) : Rec), p.1.2.2))) (encPair P3_encSt encNat) P3_encSt :=
    (ComputableTidilyInPolyTime.ite_decide (ht.decide_eq' (c0 0)) ((c0 2).prod (c0 0))
      ((c0 1).prod ht)).prod (cE.prod hR)
  -- phase 1
  have b1 : ComputableTidilyInPolyTime
      (fun p : P3_St × ℕ => ((if p.1.1.2 ≤ 1 then (2, 0) else (1, p.1.1.2 - 1) : ℕ × ℕ),
        ((p.1.2.1.1 ++ [p.2], p.1.2.1.2), p.1.2.2))) (encPair P3_encSt encNat) P3_encSt :=
    (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' hr (c0 1))
      ((c0 2).prod (c0 0)) ((c0 1).prod (ComputableTidilyInPolyTime.binary_sub' hr (c0 1)))).prod
      (((ComputableTidilyInPolyTime.listAppend' hp.fst'
        (ComputableTidilyInPolyTime.cons' ht (ComputableTidilyInPolyTime.const []))).prod
        hp.snd').prod hR)
  have b2 : ComputableTidilyInPolyTime
      (fun p : P3_St × ℕ => (((3, 0) : ℕ × ℕ), ((p.1.2.1.1, p.2, p.1.2.1.2.2), p.1.2.2)))
      (encPair P3_encSt encNat) P3_encSt :=
    ((c0 3).prod (c0 0)).prod ((hp.fst'.prod (ht.prod hp.snd'.snd')).prod hR)
  have b3 : ComputableTidilyInPolyTime
      (fun p : P3_St × ℕ => (((0, 0) : ℕ × ℕ), ((([], 0, 0) : Rec),
        p.1.2.2 ++ [(p.1.2.1.1, p.1.2.1.2.1, p.2)])))
      (encPair P3_encSt encNat) P3_encSt :=
    ((c0 0).prod (c0 0)).prod (cE.prod (ComputableTidilyInPolyTime.listAppend' hR
      (ComputableTidilyInPolyTime.cons' (hp.fst'.prod (hp.snd'.fst'.prod ht))
        (ComputableTidilyInPolyTime.const []))))
  exact ComputableTidilyInPolyTime.ite_decide (hph.decide_eq' (c0 0)) b0
    (ComputableTidilyInPolyTime.ite_decide (hph.decide_eq' (c0 1)) b1
      (ComputableTidilyInPolyTime.ite_decide (hph.decide_eq' (c0 2)) b2 b3))

theorem P3_bits_small : (Nat.bits 0).length = 0 ∧ (Nat.bits 1).length = 1 ∧
    (Nat.bits 2).length = 2 ∧ (Nat.bits 3).length = 2 := by
  simp only [Nat.size_eq_bits_len]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [show (2 : ℕ) = Nat.bit false 1 from rfl, Nat.size_bit (by decide)]; simp
  · rw [show (3 : ℕ) = Nat.bit true 1 from rfl, Nat.size_bit (by decide)]; simp

theorem P3_recStep_size (s : P3_St) (t : ℕ) :
    (P3_encSt (P3_recStep s t)).length ≤ (P3_encSt s).length + 8 * (Nat.bits t).length + 20 := by
  obtain ⟨h0, h1, h2, h3⟩ := P3_bits_small
  rcases s with ⟨⟨ph, r⟩, ⟨⟨g, num, den⟩, R⟩⟩
  have hsub : (Nat.bits (r - 1)).length ≤ (Nat.bits r).length := by
    simp only [Nat.size_eq_bits_len]; exact Nat.size_le_size (Nat.sub_le _ _)
  have hph1 : ph ≠ 0 → ph ≠ 1 → ph ≠ 2 → 2 ≤ (Nat.bits ph).length := by
    intro a b c
    rw [Nat.size_eq_bits_len]
    have : 2 ≤ ph := by omega
    calc 2 = Nat.size 2 := by rw [← Nat.size_eq_bits_len]; exact h2.symm
      _ ≤ _ := Nat.size_le_size this
  unfold P3_recStep
  dsimp only
  split_ifs with ha hb hc hd he <;> (try subst ha) <;> (try subst hb) <;> (try subst hc) <;>
    simp only [encPair_apply, List.length_append, length_frame, encList_append,
      encList_cons, encList_nil, encNat_apply, List.append_nil, List.length_nil, h0, h1, h2, h3]
      at * <;>
    omega

def P3_recs (toks : List ℕ) : List Rec :=
  (toks.foldl P3_recStep ((0, 0), (([], 0, 0), []))).2.2

attribute [local irreducible] P3_recStep in
theorem P3_recs_polytime : ComputableTidilyInPolyTime P3_recs (encList encNat) (encList encRec) := by
  unfold P3_recs
  have hstep : ComputableTidilyInPolyTime
      (fun p : (List ℕ × P3_St) × ℕ => P3_recStep p.1.2 p.2)
      (encPair (encPair (encList encNat) P3_encSt) encNat) P3_encSt := by
    have hpair : ComputableTidilyInPolyTime (fun p : (List ℕ × P3_St) × ℕ => (p.1.2, p.2))
        (encPair (encPair (encList encNat) P3_encSt) encNat) (encPair P3_encSt encNat) :=
      (ComputableTidilyInPolyTime.fst (encPair (encList encNat) P3_encSt) encNat).snd'.prod
        (ComputableTidilyInPolyTime.snd (encPair (encList encNat) P3_encSt) encNat)
    have h0 := P3_recStep_polytime.comp' hpair
    exact h0
  have h := ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := encList encNat) (encA := encNat) (encB := P3_encSt) (encL := encList encNat)
    (list := fun x => x) (init := fun _ => ((0, 0), (([], 0, 0), [])))
    (step := fun _ s t => P3_recStep s t) (ComputableTidilyInPolyTime.const _)
    ⟨ComputableTidilyInPolyTime.id', hstep, inferInstance, inferInstance⟩
    (growth := fun x => 8 * (encList encNat x).length + 20)
    ⟨((PolyBounded.const 8).mul .self).add (.const 20), fun x s t ht => by
      have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) x t ht
      have h2 := P3_recStep_size s t
      simp only [encNat_apply] at this
      omega⟩
  exact (ComputableTidilyInPolyTime.snd _ _).comp ((ComputableTidilyInPolyTime.snd _ _).comp h)

def P3_recToks (e : InputEdge) : List ℕ := e.ground.length :: (e.ground ++ [e.numerator, e.denominator])

theorem P3_fold_ground (g : List ℕ) (hg : g ≠ []) (a : List ℕ) (x : ℕ × ℕ) (R : List Rec) :
    g.foldl P3_recStep ((1, g.length), ((a, x), R)) = ((2, 0), ((a ++ g, x), R)) := by
  induction g generalizing a with
  | nil => exact absurd rfl hg
  | cons t g ih =>
    rcases g with _ | ⟨u, g⟩
    · simp [P3_recStep]
    · rw [List.foldl_cons]
      have : P3_recStep ((1, (u :: g).length + 1), ((a, x), R)) t =
          ((1, (u :: g).length), ((a ++ [t], x), R)) := by
        simp [P3_recStep]
      rw [List.length_cons, this, ih (by simp)]
      simp

theorem P3_fold_rec (e : InputEdge) (R : List Rec) :
    (P3_recToks e).foldl P3_recStep ((0, 0), (([], 0, 0), R)) =
      ((0, 0), (([], 0, 0), R ++ [(e.ground, e.numerator, e.denominator)])) := by
  unfold P3_recToks
  rcases hg : e.ground with _ | ⟨u, g⟩
  · simp [P3_recStep]
  · rw [List.foldl_cons, List.foldl_append]
    have h1 : P3_recStep ((0, 0), (([], 0, 0), R)) (u :: g).length =
        ((1, (u :: g).length), (([], (0, 0)), R)) := by simp [P3_recStep]
    rw [h1, P3_fold_ground _ (by simp)]
    simp [P3_recStep]

theorem P3_fold_recs (es : List InputEdge) (R : List Rec) :
    (es.flatMap P3_recToks).foldl P3_recStep ((0, 0), (([], 0, 0), R)) =
      ((0, 0), (([], 0, 0), R ++ es.map fun e => (e.ground, e.numerator, e.denominator))) := by
  induction es generalizing R with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldl_append, P3_fold_rec, ih]
    simp

theorem P3_encodeInput_eq (I : Input) :
    encodeInput I = (I.entries.length :: I.entries.flatMap P3_recToks).flatMap encodeNatural := by
  unfold encodeInput
  rw [List.flatMap_cons, List.flatMap_assoc]
  congr 1
  congr 1
  funext e
  simp [P3_recToks, encodeNaturalList, List.flatMap_cons, List.append_assoc]

def P3_parse (w : List Bool) : List Rec := P3_recs (P3_tokens w).tail

theorem P3_parse_encodeInput (I : Input) : P3_parse (encodeInput I) = records I := by
  unfold P3_parse
  rw [P3_encodeInput_eq, P3_tokens_flatMap, List.tail_cons]
  unfold P3_recs
  rw [P3_fold_recs]
  simp [records]

theorem P3_parse_polytime : ComputableTidilyInPolyTime P3_parse encBits (encList encRec) := by
  unfold P3_parse
  exact P3_recs_polytime.comp
    ((ComputableTidilyInPolyTime.listTail encNat).comp P3_tokens_polytime)

theorem records_polytime (hI : Function.Injective encodeInput) :
    ComputableTidilyInPolyTime records ⟨encodeInput, hI⟩ (encList encRec) := by
  have hw : ComputableTidilyInPolyTime (fun I => encodeInput I) ⟨encodeInput, hI⟩ encBits :=
    ComputableTidilyInPolyTime.encode _
  have h := P3_parse_polytime.comp hw
  have heq : records = P3_parse ∘ fun I => encodeInput I := by
    funext I; simp [P3_parse_encodeInput]
  rw [heq]; exact h

end WeightedThreeSetPacking.Main.Impl


-- ===== Solutions.PT.Main =====

open WeightedThreeSetPacking.Main WeightedThreeSetPacking.Main.Impl Turing.MultiTapeTM

theorem solution (hI : Function.Injective encodeInput)
    (hO : Function.Injective encodeOutput) :
    Turing.MultiTapeTM.ComputableInPolyTime tongXuAlgorithmFueled
      ⟨encodeInput, hI⟩ ⟨encodeOutput, hO⟩ := by
  have h1 := encodeOutput_polytime.comp (coreImpl_polytime.comp (records_polytime hI))
  have h2 : ComputableTidilyInPolyTime tongXuAlgorithmFueled ⟨encodeInput, hI⟩
      ⟨encodeOutput, hO⟩ :=
    h1.of_enc_eq fun I => by simp [coreImpl_correct]
  exact h2.computableInPolyTime
