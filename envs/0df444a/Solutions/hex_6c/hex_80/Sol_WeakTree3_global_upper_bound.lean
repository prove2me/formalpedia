-- Prove2me | solution 1 for WeakTree3.global_upper_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T16:32:13.888064+00:00
-- url     : https://prove2.me/submissions/28bbceea-1f06-4805-b187-20e54f51c7fa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std

import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions

import Definitions.hex_86.hex_86.Def_WeakTree3_branches

-- 9 Open branch theorems (all at RootedTree layer); slug = full name with . -> _

import Theorems.hex_27.hex_be.Thm_WeakTree3_PartitionOpening_chain_length_le

import Theorems.hex_03.hex_19.Thm_WeakTree3_length_le

import Theorems.hex_50.hex_73.Thm_WeakTree3_PartitionOpening_spider_length_le

import Theorems.hex_6f.hex_2e.Thm_WeakTree3_StandardEarly_standard_opening_upper

import Theorems.hex_4f.hex_e5.Thm_WeakTree3_StarSmallOpenings_after_chain_upper

import Theorems.hex_aa.hex_cc.Thm_WeakTree3_StarSmallOpenings_after_root_fork_upper

import Theorems.hex_97.hex_71.Thm_WeakTree3_CaterpillarOpening_caterpillar_opening_upper

import Theorems.hex_33.hex_09.Thm_WeakTree3_after_cherry_upper

import Theorems.hex_bd.hex_94.Thm_WeakTree3_after_depthOne_upper

set_option linter.unusedSimpArgs false

-- === inline LowerBound ===


/-! Compact indexed attaining construction for weak `tree(3)`. -/
namespace WeakTree3.LowerBound

inductive Shape where
  | star
  | comb
  | fork (t a b : Nat)
  | chain (h : Nat)
  deriving DecidableEq, Repr

namespace Shape

def size : Shape → Nat
  | .star => 4
  | .comb => 5
  | .fork t a b => 1 + t + a + b
  | .chain h => h

def valid : Shape → Prop
  | .fork _ a b => 1 ≤ b ∧ b ≤ a
  | .chain h => 1 ≤ h
  | _ => True

instance (s : Shape) : Decidable s.valid := by
  cases s <;> unfold valid <;> infer_instance

/-- An upper approximation to embedding. Unused cases conservatively return `True`. -/
def mayEmbed : Shape → Shape → Prop
  | .star, .star => True
  | .star, _ => False
  | .comb, .fork .. => False
  | .comb, .chain _ => False
  | .fork t a b, .fork u c d => t ≤ u ∧ a ≤ c ∧ b ≤ d
  | .fork .., .chain _ => False
  | .chain h, .chain l => h ≤ l
  | _, _ => True

instance (s t : Shape) : Decidable (s.mayEmbed t) := by
  cases s <;> cases t <;> unfold mayEmbed <;> infer_instance

end Shape

/-- A length-`n` segment starting at node budget `B`; `P` records its family
    for the cross-segment badness checks. The `Fin` indexing avoids allocating
    the extremely long sequence as a list. -/
structure Segment (B n : Nat) (P : Shape → Prop) where
  get : Fin n → Shape
  fits : ∀ i, (get i).size ≤ B + i.val
  valid : ∀ i, (get i).valid
  member : ∀ i, P (get i)
  bad : ∀ i j, i < j → ¬ (get i).mayEmbed (get j)

namespace Segment

def weaken {B n : Nat} {P Q : Shape → Prop} (s : Segment B n P)
    (h : ∀ x, P x → Q x) : Segment B n Q :=
  ⟨s.get, s.fits, s.valid, fun i => h _ (s.member i), s.bad⟩

private def join {m n : Nat} (f : Fin m → Shape) (g : Fin n → Shape)
    (i : Fin (m+n)) : Shape :=
  if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val-m, by omega⟩

def append {B m n : Nat} {P Q : Shape → Prop}
    (s : Segment B m P) (t : Segment (B+m) n Q)
    (cross : ∀ p q, P p → Q q → ¬ p.mayEmbed q) : Segment B (m+n) (fun p => P p ∨ Q p) := by
  refine ⟨join s.get t.get, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold join
    split
    · exact s.fits _
    · rename_i h
      have fit := t.fits ⟨i.val-m, by omega⟩
      have eq : B+m+(i.val-m)=B+i.val := by omega
      exact eq ▸ fit
  · intro i
    unfold join
    split
    · exact s.valid _
    · exact t.valid _
  · intro i
    unfold join
    split
    · exact Or.inl (s.member _)
    · exact Or.inr (t.member _)
  · intro i j hij
    have lt : i.val < j.val := hij
    unfold join
    split <;> split
    · exact s.bad _ _ lt
    · exact cross _ _ (s.member _) (t.member _)
    · omega
    · apply t.bad
      change i.val-m < j.val-m
      omega

end Segment

def Row (t k : Nat) : Shape → Prop
  | .fork u _ b => u = t ∧ b = k
  | _ => False

def Rows (t k : Nat) : Shape → Prop
  | .fork u _ b => u = t ∧ b ≤ k
  | _ => False

def rowLength (t k B : Nat) : Nat := B-t-2*k

def row (t k B : Nat) (hk : 1 ≤ k) (hB : t+2*k+1 ≤ B) :
    Segment B (rowLength t k B) (Row t k) where
  get i := .fork t (B-t-1-k-i.val) k
  fits i := by
    have hi := i.isLt
    change i.val < B-t-2*k at hi
    simp [Shape.size]
    omega
  valid i := by
    have hi := i.isLt
    change i.val < B-t-2*k at hi
    simp [Shape.valid, hk]
    omega
  member _ := ⟨rfl,rfl⟩
  bad i j hij := by
    have hi := i.isLt
    have hj := j.isLt
    have lt : i.val < j.val := hij
    change i.val < B-t-2*k at hi
    change j.val < B-t-2*k at hj
    simp [Shape.mayEmbed]
    omega

def rowsLength (t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, B => rowLength t (k+1) B + rowsLength t k (B + rowLength t (k+1) B)

/-- Closed form for the next budget after the descending rows of a fixed stem. -/
theorem rows_next_budget (t k B : Nat) (hB : t+2*k+1 ≤ B) :
    B + rowsLength t k B + 2 = t + 2^k * (B-t-2*k+2) := by
  induction k generalizing B with
  | zero => simp [rowsLength]; omega
  | succ k ih =>
    let L := rowLength t (k+1) B
    have hL : L = B-t-2*(k+1) := rfl
    have hfit : t+2*k+1 ≤ B+L := by omega
    have ih' := ih (B+L) hfit
    have harg : B+L-t-2*k+2 = 2*(B-t-2*(k+1)+2) := by omega
    rw [harg, ← Nat.mul_assoc, ← Nat.pow_succ] at ih'
    simpa only [rowsLength, Nat.add_assoc] using ih'

def rows (t : Nat) : (k B : Nat) → (t+2*k+1 ≤ B) → Segment B (rowsLength t k B) (Rows t k)
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | k+1, B, hB => by
    let s := row t (k+1) B (by omega) hB
    let r := rows t k (B+rowLength t (k+1) B) (by omega)
    exact (s.append r (by
      intro p q hp hq
      cases p <;> cases q <;> simp [Row, Rows, Shape.mayEmbed] at *
      case fork.fork => omega)).weaken (by
        intro p hp
        cases p <;> simp [Row, Rows] at *
        case fork => rcases hp with h | h <;> exact ⟨h.1, by omega⟩)

def Chains : Shape → Prop
  | .chain _ => True
  | _ => False

def chains (B : Nat) : Segment B B Chains where
  get i := .chain (B-i.val)
  fits i := by simp [Shape.size]; omega
  valid i := by have := i.isLt; simp [Shape.valid]; omega
  member _ := by trivial
  bad i j hij := by
    have hj := j.isLt
    have lt : i.val < j.val := hij
    simp [Shape.mayEmbed]
    omega

def prefixGet (i : Fin 8) : Shape :=
  match i.val with
  | 0 => .star
  | 1 => .comb
  | 2 => .fork 3 1 1
  | 3 => .fork 2 2 2
  | 4 => .fork 2 4 1
  | 5 => .fork 2 3 1
  | 6 => .fork 2 2 1
  | _ => .fork 2 1 1

def Prefix : Shape → Prop
  | .star | .comb => True
  | .fork t _ _ => 2 ≤ t
  | _ => False

instance (s : Shape) : Decidable (Prefix s) := by
  cases s <;> unfold Prefix <;> infer_instance

def initial : Segment 4 8 Prefix where
  get := prefixGet
  fits := by decide
  valid := by decide
  member := by decide
  bad := by decide

def NoChains : Shape → Prop
  | .chain _ => False
  | _ => True

theorem rows_length_first : rowsLength 1 5 12 = 83 := by decide

theorem rows_length_second : 95 + rowsLength 0 47 95 = 3*2^47-2 := by decide

def firstPhases : Segment 4 91 (fun s => Prefix s ∨ Rows 1 5 s) := by
  exact initial.append (rows 1 5 12 (by decide)) (by
    intro p q hp hq
    cases p <;> cases q <;> simp [Prefix, Rows, Shape.mayEmbed] at *
    case fork.fork => omega)

def allForkPhases : Segment 4 (91+rowsLength 0 47 95) NoChains := by
  exact (firstPhases.append (rows 0 47 95 (by decide)) (by
    intro p q hp hq
    cases p <;> cases q <;> simp [Prefix, Rows, Shape.mayEmbed] at *
    case fork.fork => rcases hp with h | h <;> omega)).weaken (by
      intro p hp
      cases p <;> simp_all [NoChains, Prefix, Rows])

/-- The eight opening moves, 83 stem-one forks, all admissible rows of stem
    zero in descending short-arm order, and then descending chains. -/
def attaining : Segment 4 (3 * 2^48 - 8) (fun _ => True) := by
  exact (allForkPhases.append (chains (4+(91+rowsLength 0 47 95))) (by
    intro p q hp hq
    cases p <;> cases q <;> simp [NoChains, Chains, Shape.mayEmbed] at *)).weaken (by
      intro _ _; trivial)

end WeakTree3.LowerBound


-- === inline LowerBoundBridge ===


/-! The proof-to-tree interface for the lower bound. -/
namespace WeakTree3.LowerBound

/-- A realization needs only the necessary direction of the embedding test.
    The target may be more restrictive than the abstract comparison. -/
structure TreeRealization where
  tree : Shape → RootedTree
  size : ∀ s, s.valid → (tree s).vertices.length = s.size
  mayEmbed : ∀ s t, s.valid → t.valid → Embeds (tree s) (tree t) → s.mayEmbed t

/-- Arithmetic, pairwise badness and all index shifts are discharged by `attaining`;
    the only remaining input here is the realization in the target tree model. -/
theorem attaining_of_realization (r : TreeRealization) :
    ∃ trees : Fin (3 * 2^48 - 8) → RootedTree, BoundedBad trees := by
  refine ⟨fun i => r.tree (attaining.get i), ?_, ?_⟩
  · intro i
    rw [r.size (attaining.get i) (attaining.valid i), Nat.add_comm]
    exact attaining.fits i
  · intro i j hij h
    exact attaining.bad i j hij (r.mayEmbed _ _ (attaining.valid i) (attaining.valid j) h)

section Realization

variable (starTree combTree : RootedTree) (forkTree : Nat → Nat → Nat → RootedTree)
  (chainTree : Nat → RootedTree)

/-- Translate the positive arm lengths in the sequence to zero-based tree parameters. -/
def realizeShape : Shape → RootedTree
  | .star => starTree
  | .comb => combTree
  | .fork t a b => forkTree t (a-1) (b-1)
  | .chain h => chainTree (h-1)

/-- Turn tree constructors with their sizes and the necessary embedding rules
    into the realization required by `attaining_of_realization`. -/
def realizationOfConstructors
    (star_size : starTree.vertices.length = 4)
    (comb_size : combTree.vertices.length = 5)
    (fork_size : ∀ t a b, (forkTree t a b).vertices.length = t+a+b+3)
    (chain_size : ∀ h, (chainTree h).vertices.length = h+1)
    (star_comb : ¬ Embeds starTree combTree)
    (star_fork : ∀ t a b, ¬ Embeds starTree (forkTree t a b))
    (star_chain : ∀ h, ¬ Embeds starTree (chainTree h))
    (comb_fork : ∀ t a b, ¬ Embeds combTree (forkTree t a b))
    (comb_chain : ∀ h, ¬ Embeds combTree (chainTree h))
    (fork_fork : ∀ t a b u c d, b ≤ a → d ≤ c →
      Embeds (forkTree t a b) (forkTree u c d) → t ≤ u ∧ a ≤ c ∧ b ≤ d)
    (fork_chain : ∀ t a b h, ¬ Embeds (forkTree t a b) (chainTree h))
    (chain_chain : ∀ h l, Embeds (chainTree h) (chainTree l) → h ≤ l) : TreeRealization where
  tree := realizeShape starTree combTree forkTree chainTree
  size s hs := by
    cases s with
    | star => exact star_size
    | comb => exact comb_size
    | fork t a b =>
      rcases hs with ⟨hb, hba⟩
      simp [realizeShape, Shape.size, fork_size]
      omega
    | chain h =>
      change 1 ≤ h at hs
      simp [realizeShape, Shape.size, chain_size]
      omega
  mayEmbed s t hs ht he := by
    cases s <;> cases t <;> simp [realizeShape] at he <;> simp [Shape.mayEmbed]
    case star.comb => exact star_comb he
    case star.fork => exact star_fork _ _ _ he
    case star.chain => exact star_chain _ he
    case comb.fork => exact comb_fork _ _ _ he
    case comb.chain => exact comb_chain _ he
    case fork.fork t a b u c d =>
      rcases hs with ⟨hb, hba⟩
      rcases ht with ⟨hd, hdc⟩
      have ⟨htu, hac, hbd⟩ :=
        fork_fork t (a-1) (b-1) u (c-1) (d-1) (by omega) (by omega) he
      exact ⟨htu, by omega, by omega⟩
    case fork.chain => exact fork_chain _ _ _ _ he
    case chain.chain h l =>
      change 1 ≤ h at hs
      change 1 ≤ l at ht
      have hh := chain_chain (h-1) (l-1) he
      omega

end Realization

end WeakTree3.LowerBound


-- === inline TreeSemanticsReduction ===


namespace WeakTree3

/-- Maximal vertex addresses, i.e. the leaves of the finite tree. -/
def IsLeaf (t : RootedTree) (x : Address) : Prop :=
  x ∈ t.vertices ∧ ∀ y ∈ t.vertices, Ancestor x y → x = y

/-- Each vertex lies on a path to a leaf. -/
theorem exists_leaf_above {t : RootedTree} {x : Address} (hx : x ∈ t.vertices) :
    ∃ y, IsLeaf t y ∧ Ancestor x y := by
  have list_max : ∀ (l : List Address) (z : Address), z ∈ l →
      ∃ y ∈ l, ∀ w ∈ l, w.length ≤ y.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro z hz
      cases l with
      | nil => exact ⟨a, by simp, by simp⟩
      | cons b l =>
        obtain ⟨y,hy,hy'⟩ := ih b List.mem_cons_self
        by_cases h : a.length ≤ y.length
        · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact h
          · exact hy' w hm
        · refine ⟨a,List.mem_cons_self,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact Nat.le_refl _
          · exact Nat.le_trans (hy' _ hm) (by omega)
  let candidates := t.vertices.filter (fun y => decide (Ancestor x y))
  have hx' : x ∈ candidates := by simp [candidates,hx,ancestor_refl]
  obtain ⟨y,hy,hbest⟩ := list_max candidates x hx'
  have hym : y ∈ t.vertices ∧ Ancestor x y := by simpa [candidates] using hy
  refine ⟨y,⟨hym.1,?_⟩,hym.2⟩
  intro z hz h
  have hz' : z ∈ candidates := by simp [candidates,hz,ancestor_trans hym.2 h]
  exact ancestor_eq_of_length h (Nat.le_antisymm (ancestor_length h) (hbest _ hz'))

/-- The distinct leaves of a tree are incomparable. -/
theorem leaf_incomparable {t : RootedTree} {x y : Address} (hx : IsLeaf t x) (hy : IsLeaf t y)
    (hne : x ≠ y) : ¬ Ancestor x y := fun h => hne (hx.2 _ hy.1 h)

private theorem address_prefix_comparable {w z x : Address} (a : Ancestor w x) (b : Ancestor z x) :
    Ancestor w z ∨ Ancestor z w := List.prefix_or_prefix_of_prefix a b

/-- Given a meet of x and y and a meet of x and z, the shorter (if distinct)
    is also the meet of y and z. -/
theorem meet_three_of_strict {p q x y z : Address} (hxy : Meet p x y) (hxz : Meet q x z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Meet p y z := by
  refine ⟨hxy.2.1, ancestor_trans hpq hxz.2.1,?_⟩
  intro r hry hrz
  rcases address_prefix_comparable hrz hxz.2.1 with hrq | hqr
  · exact hxy.2.2 _ (ancestor_trans hrq hxz.1) hry
  · have hqp := hxy.2.2 q hxz.1 (ancestor_trans hqr hry)
    exact (hne (ancestor_eq_of_length hpq (Nat.le_antisymm (ancestor_length hpq) (ancestor_length hqp)))).elim

/-- The three pairwise meets are either equal, or two are equal to a proper ancestor of the third. -/
theorem three_meets {x y z : Address} :
    (∃ p, Meet p x y ∧ Meet p x z ∧ Meet p y z) ∨
    (∃ p q, Meet p x y ∧ Meet p x z ∧ Meet q y z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p y x ∧ Meet p y z ∧ Meet q x z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p z x ∧ Meet p z y ∧ Meet q x y ∧ Ancestor p q ∧ p ≠ q) := by
  obtain ⟨p,hp⟩ := meet_exists x y
  obtain ⟨q,hq⟩ := meet_exists x z
  obtain ⟨r,hr⟩ := meet_exists y z
  by_cases he : p = q
  · subst q
    by_cases he' : p = r
    · subst r; exact Or.inl ⟨p,hp,hq,hr⟩
    · rcases address_prefix_comparable hp.2.1 hr.1 with hpr | hrp
      · exact Or.inr (Or.inl ⟨p,r,hp,hq,hr,hpr,he'⟩)
      · have h := meet_three_of_strict hr (meet_comm hp) hrp (Ne.symm he')
        have he := meet_unique h (meet_comm hq)
        exact (he' he.symm).elim
  · rcases address_prefix_comparable hp.1 hq.1 with hpq | hqp
    · have h := meet_three_of_strict hp hq hpq he
      exact Or.inr (Or.inr (Or.inl ⟨p,q,meet_comm hp,h,hq,hpq,he⟩))
    · have h := meet_three_of_strict hq hp hqp (Ne.symm he)
      exact Or.inr (Or.inr (Or.inr ⟨q,p,meet_comm hq,h,hp,hqp,Ne.symm he⟩))

private theorem embed_of_map {s t : RootedTree} (f : Address → Address)
    (hf : ∀ x ∈ s.vertices, f x ∈ t.vertices)
    (hi : ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, f x = f y → x = y)
    (hm : ∀ w ∈ s.vertices, ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, Meet w x y → Meet (f w) (f x) (f y)) :
    Embeds s t := by
  refine ⟨fun x => ⟨f x.val,hf _ x.property⟩,?_,?_⟩
  · intro x y h
    exact Subtype.ext (hi _ x.property _ y.property (congrArg (fun z : Node t => z.val) h))
  · intro w x y h
    exact hm _ w.property _ x.property _ y.property h

private theorem strictMeet_of_incomp {p x y : Address} (h : Meet p x y)
    (hxy : ¬ Ancestor x y) (hyx : ¬ Ancestor y x) : StrictMeet p x y := by
  refine ⟨h,?_,?_⟩
  · rintro rfl; exact hxy h.2.1
  · rintro rfl; exact hyx h.1

private theorem star_mem_reduction {x : Address} (h : x ∈ starTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [3] := by simpa [starTree] using h

private theorem meet_preserved_from_table (f : Address → Address) {p w x y : Address}
    (hm : Meet w x y) (h₀ : Meet p x y) (hf : Meet (f p) (f x) (f y)) :
    Meet (f w) (f x) (f y) := by rw [meet_unique hm h₀]; exact hf

/-- Three mutually incomparable descendants with a common pairwise meet contain a three-leaf star. -/
theorem star_embeds_of_meet3 {t : RootedTree} {p x y z : Address}
    (hp : p ∈ t.vertices) (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hxy : StrictMeet p x y) (hxz : StrictMeet p x z) (hyz : StrictMeet p y z) : Embeds starTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => y
    | [3] => z
    | _ => p
  have epx := hxy.2.1
  have epy := hxy.2.2
  have epz := hxz.2.2
  have exy : x ≠ y := fun e => strictMeet_not_ancestor hxy (e ▸ ancestor_refl _)
  have exz : x ≠ z := fun e => strictMeet_not_ancestor hxz (e ▸ ancestor_refl _)
  have eyz : y ≠ z := fun e => strictMeet_not_ancestor hyz (e ▸ ancestor_refl _)
  apply embed_of_map f
  · intro u hu
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (exy e).elim | exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (exy e.symm).elim | exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat}, i ≠ j → Meet ([] : Address) [i] [j] := fun he => meet_diverge (p:=[]) (l:=[]) (r:=[]) he
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxz.1.2.1))
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hxy.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hxz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hyz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxy.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxz.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hyz.1)

private theorem comb_mem_reduction {x : Address} (h : x ∈ combTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [2,1] ∨ x = [2,2] := by simpa [combTree] using h

/-- An adjacent two-fork comb embeds into any tree witnessing the same branching pattern. -/
theorem comb_embeds_of_meets {t : RootedTree} {p q x y z : Address}
    (hp : p ∈ t.vertices) (hq : q ∈ t.vertices) (hx : x ∈ t.vertices)
    (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hpxq : StrictMeet p x q) (hpxy : StrictMeet p x y) (hpxz : StrictMeet p x z)
    (hqyz : StrictMeet q y z) : Embeds combTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => q
    | [2,1] => y
    | [2,2] => z
    | _ => p
  have epx := hpxq.2.1
  have epq := hpxq.2.2
  have epy := hpxy.2.2
  have epz := hpxz.2.2
  have eqy := hqyz.2.1
  have eqz := hqyz.2.2
  have neq_of_strict : ∀ {p x y}, StrictMeet p x y → x ≠ y :=
    fun h e => strictMeet_not_ancestor h (e ▸ ancestor_refl _)
  have exq := neq_of_strict hpxq
  have exy := neq_of_strict hpxy
  have exz := neq_of_strict hpxz
  have eyz := neq_of_strict hqyz
  apply embed_of_map f
  · intro u hu
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epq e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (eqy e).elim | exact (eqz e).elim | exact (exq e).elim | exact (exy e).elim |
        exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epq e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (eqy e.symm).elim | exact (eqz e.symm).elim | exact (exq e.symm).elim | exact (exy e.symm).elim |
        exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat} {l r : Address}, i ≠ j → Meet ([] : Address) (i::l) (j::r) :=
      fun he => meet_diverge (p:=[]) he
    have table₂ : ∀ {i : Nat}, Meet ([2] : Address) [2] [2,i] := fun {i} => meet_of_ancestor ⟨[i],rfl⟩
    have table₃ : Meet ([2] : Address) [2,1] [2,2] := meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2)
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxy.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxy.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxz.1.2.1))
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxq.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxy.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxq.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxy.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxz.1)
      | exact meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.1)
      | exact meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.1))
      | exact meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.2.1))
      | exact meet_preserved_from_table f hm table₃ hqyz.1
      | exact meet_preserved_from_table f hm (meet_comm table₃) (meet_comm hqyz.1)

private theorem comb_of_three_leaves {t : RootedTree} {p q x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z)
    (hxy : Meet p x y) (hxz : Meet p x z) (hyz : Meet q y z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Embeds combTree t := by
  have hsxy := strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁))
  have hsxz := strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂))
  have hsyz := strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))
  have hpxq : Meet p x q := ⟨hxy.1,hpq,fun w hw hq => hxy.2.2 w hw (ancestor_trans hq hyz.1)⟩
  exact comb_embeds_of_meets (t.prefixClosed _ _ hx.1 hxy.1) (t.prefixClosed _ _ hy.1 hyz.1)
    hx.1 hy.1 hz.1 ⟨hpxq,hsxy.2.1,hne⟩ hsxy hsxz hsyz

/-- A tree with three distinct leaves contains at least one of the two opening trees. -/
theorem star_or_comb_of_three_leaves {t : RootedTree} {x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z) : Embeds starTree t ∨ Embeds combTree t := by
  rcases three_meets (x:=x) (y:=y) (z:=z) with ⟨p,hxy,hxz,hyz⟩ |
    ⟨p,q,hxy,hxz,hyz,hpq,hne⟩ | ⟨p,q,hyx,hyz,hxz,hpq,hne⟩ | ⟨p,q,hzx,hzy,hxy,hpq,hne⟩
  · exact Or.inl (star_embeds_of_meet3 (t.prefixClosed _ _ hx.1 hxy.1) hx.1 hy.1 hz.1
      (strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁)))
      (strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂)))
      (strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))))
  · exact Or.inr (comb_of_three_leaves hx hy hz hne₁ hne₂ hne₃ hxy hxz hyz hpq hne)
  · exact Or.inr (comb_of_three_leaves hy hx hz (Ne.symm hne₁) hne₃ hne₂ hyx hyz hxz hpq hne)
  · exact Or.inr (comb_of_three_leaves hz hx hy (Ne.symm hne₂) (Ne.symm hne₃) hne₁ hzx hzy hxy hpq hne)

private theorem nodup_subset_length {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have har := hs List.mem_cons_self
    have hsub : l ⊆ r.erase a := by
      intro x hx
      exact (hr.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx), hs (List.mem_cons_of_mem _ hx)⟩
    have hle := ih (List.nodup_cons.mp hl).2 (hr.erase _) hsub
    rw [List.length_erase_of_mem har] at hle
    have hpos : 0 < r.length := List.length_pos_of_mem har
    simp only [List.length_cons]
    omega

private theorem nodup_map_reduction {α β : Type} {l : List α} (f : α → β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    have h := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact hl.1 (h ▸ hb)

private theorem nodup_append_reduction {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x ∈ l, x ∈ r → False) : (l++r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    simp only [List.cons_append,List.nodup_cons] at hl ⊢
    refine ⟨?_,ih hl.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro h; exact (List.mem_append.mp h).elim hl.1 (hd a List.mem_cons_self)

private theorem size_eq_of_vertex_sets {t : RootedTree} {l : List Address} (hl : l.Nodup)
    (h : ∀ x, x ∈ t.vertices ↔ x ∈ l) : t.vertices.length = l.length :=
  Nat.le_antisymm (nodup_subset_length t.nodup hl (fun _ hx => (h _).mp hx))
    (nodup_subset_length hl t.nodup (fun _ hx => (h _).mpr hx))

/-- A finite embedding between trees of equal size has an inverse embedding. -/
theorem embeds_reverse_of_size_eq {s t : RootedTree} (he : Embeds s t)
    (hlen : s.vertices.length = t.vertices.length) : Embeds t s := by
  classical
  obtain ⟨f,hi,hf⟩ := he
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hm : (s.vertices.map F).Nodup := by
    apply nodup_map_reduction F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    have e' : F a.val = F b.val := e
    rw [hF,hF] at e'
    exact congrArg (fun z : Node s => z.val) (hi a b (Subtype.ext e'))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]; exact (f a).property
  have hs : ∀ y : Node t, ∃ x, f x = y := by
    intro y
    by_cases hy : y.val ∈ s.vertices.map F
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hy
      let a : Node s := ⟨x,hx⟩
      refine ⟨a,Subtype.ext ?_⟩
      exact (hF a).symm.trans e
    · have hs' : s.vertices.map F ⊆ t.vertices.erase y.val := by
        intro x hx
        exact t.nodup.mem_erase_iff.mpr ⟨fun e => hy (e ▸ hx),hsub hx⟩
      have hle := nodup_subset_length hm (t.nodup.erase _) hs'
      rw [List.length_map, hlen,List.length_erase_of_mem y.property] at hle
      have hp := List.length_pos_of_mem y.property
      omega
  let g (y : Node t) : Node s := Classical.choose (hs y)
  have hfg (y : Node t) : f (g y) = y := Classical.choose_spec (hs y)
  refine ⟨g,?_,?_⟩
  · intro x y e; exact (hfg x).symm.trans ((congrArg f e).trans (hfg y))
  · intro w u v hw
    obtain ⟨p,hp⟩ := meet_exists (g u).val (g v).val
    let P : Node s := ⟨p,s.prefixClosed _ _ (g u).property hp.1⟩
    have hk := hf P (g u) (g v) hp
    rw [hfg,hfg] at hk
    have he := hi P (g w) (Subtype.ext ((meet_unique hk hw).trans
      (congrArg (fun x : Node t => x.val) (hfg w)).symm))
    have hp' : Meet P.val (g u).val (g v).val := hp
    simpa [he] using hp'

private theorem prefix_eq_take {x p : Address} (h : Ancestor x p) : x = p.take x.length :=
  List.prefix_iff_eq_take.mp h

private def path (p : Address) : List Address := (List.range (p.length+1)).map (fun i => p.take i)

private theorem path_mem (p x : Address) : x ∈ path p ↔ Ancestor x p := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.take_prefix _ _
  · intro h
    exact List.mem_map.mpr ⟨x.length,List.mem_range.mpr (by have h' := ancestor_length h; omega),(prefix_eq_take h).symm⟩

private theorem path_nodup (p : Address) : (path p).Nodup := by
  apply nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : i ≤ p.length),Nat.min_eq_left (by omega : j ≤ p.length)] at hle
  exact hle

private theorem size_of_one_leaf {t : RootedTree} {p : Address} (hp : IsLeaf t p)
    (h : ∀ x, IsLeaf t x → x = p) : t.vertices.length = p.length+1 := by
  have he := size_eq_of_vertex_sets (path_nodup p) (fun x => by
    rw [path_mem]
    refine ⟨?_,fun h => t.prefixClosed _ _ hp.1 h⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    simpa [h y hy] using hxy)
  simpa [path] using he

private def pathTail (p : Address) (k : Nat) : List Address :=
  (List.range (p.length-k)).map (fun i => p.take (k+1+i))

private theorem pathTail_mem {p x : Address} {k : Nat} :
    x ∈ pathTail p k ↔ Ancestor x p ∧ k < x.length := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    refine ⟨List.take_prefix _ _,?_⟩
    simp [Nat.min_eq_left (by omega : k+1+i ≤ p.length)]; omega
  · rintro ⟨h,hlen⟩
    have hle := ancestor_length h
    apply List.mem_map.mpr
    refine ⟨x.length-k-1,List.mem_range.mpr (by omega),?_⟩
    rw [show k+1+(x.length-k-1)=x.length by omega]
    exact (prefix_eq_take h).symm

private theorem pathTail_nodup (p : Address) (k : Nat) : (pathTail p k).Nodup := by
  apply nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : k+1+i ≤ p.length),Nat.min_eq_left (by omega : k+1+j ≤ p.length)] at hle
  omega

private theorem size_of_two_leaves {t : RootedTree} {p q w : Address} (hp : IsLeaf t p) (hq : IsLeaf t q)
    (h : ∀ x, IsLeaf t x → x = p ∨ x = q) (hm : Meet w p q) :
    t.vertices.length = p.length+1+(q.length-w.length) := by
  have hn : (path p ++ pathTail q w.length).Nodup := by
    apply nodup_append_reduction (path_nodup _) (pathTail_nodup _ _)
    intro x hx hx'
    have hx₁ := (path_mem _ _).mp hx
    have hx₂ := pathTail_mem.mp hx'
    have hle := ancestor_length (hm.2.2 _ hx₁ hx₂.1)
    omega
  have he := size_eq_of_vertex_sets hn (fun x => by
    rw [List.mem_append,path_mem,pathTail_mem]
    refine ⟨?_,fun hx => hx.elim (fun k => t.prefixClosed _ _ hp.1 k) (fun k => t.prefixClosed _ _ hq.1 k.1)⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    rcases h y hy with rfl | rfl
    · exact Or.inl hxy
    · by_cases hle : w.length < x.length
      · exact Or.inr ⟨hxy,hle⟩
      · exact Or.inl (ancestor_trans (ancestor_of_prefix_length hxy hm.2.1 (by omega)) hm.1))
  simpa [path,pathTail] using he

/-- The canonical tree has the same size and admits embeddings in both directions. -/
def SameShape (s t : RootedTree) : Prop := s.vertices.length = t.vertices.length ∧ Embeds s t ∧ Embeds t s

/-- Canonical reduction for the standard opening, directly from the address semantics. -/
theorem standard_opening_shapes (t : RootedTree) (hs : ¬ Embeds starTree t) (hc : ¬ Embeds combTree t) :
    (∃ n, SameShape (chainTree n) t) ∨ (∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t) := by
  classical
  obtain ⟨p,hp,_⟩ := exists_leaf_above t.root
  by_cases h : ∃ q, IsLeaf t q ∧ p ≠ q
  · obtain ⟨q,hq,hpq⟩ := h
    have honly (x : Address) (hx : IsLeaf t x) : x = p ∨ x = q := by
      by_cases hpx : x = p
      · exact Or.inl hpx
      · by_cases hqx : x = q
        · exact Or.inr hqx
        · exact ((star_or_comb_of_three_leaves hp hq hx hpq (Ne.symm hpx) (Ne.symm hqx)).elim hs hc).elim
    have build (x y : Address) (hx : IsLeaf t x) (hy : IsLeaf t y) (hne : x ≠ y)
        (honly : ∀ z, IsLeaf t z → z = x ∨ z = y) (hle : y.length ≤ x.length) :
        ∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t := by
      obtain ⟨w,hw⟩ := meet_exists x y
      have hk := strictMeet_of_incomp hw (leaf_incomparable hx hy hne) (leaf_incomparable hy hx (Ne.symm hne))
      have hlt₁ : w.length < x.length := by
        have hle₁ := ancestor_length hw.1
        exact (Nat.lt_of_le_of_ne hle₁ (fun e => hk.2.1 (ancestor_eq_of_length hw.1 e)))
      have hlt₂ : w.length < y.length := by
        have hle₂ := ancestor_length hw.2.1
        exact (Nat.lt_of_le_of_ne hle₂ (fun e => hk.2.2 (ancestor_eq_of_length hw.2.1 e)))
      let a := x.length-w.length-1
      let b := y.length-w.length-1
      have hab : b ≤ a := by dsimp [a,b]; omega
      have hsz : (forkTree w.length a b).vertices.length = t.vertices.length := by
        rw [forkTree_size,size_of_two_leaves hx hy honly hw]
        dsimp [a,b]; omega
      have he : Embeds (forkTree w.length a b) t := by
        apply forkTree_embeds_of_witness
        exact ⟨w,x,y,t.prefixClosed _ _ hx.1 hw.1,hx.1,hy.1,hw,Nat.le_refl _,by dsimp [a]; omega,by dsimp [b]; omega⟩
      exact ⟨w.length,a,b,hab,hsz,he,embeds_reverse_of_size_eq he hsz⟩
    rcases Nat.le_total q.length p.length with hqp | hpq'
    · exact Or.inr (build p q hp hq hpq honly hqp)
    · exact Or.inr (build q p hq hp (Ne.symm hpq) (fun z hz => (honly z hz).symm) hpq')
  · have honly (x : Address) (hx : IsLeaf t x) : x = p := by
      by_cases e : x = p
      · exact e
      · exact (h ⟨x,hx,Ne.symm e⟩).elim
    have hsz : (chainTree p.length).vertices.length = t.vertices.length := by
      rw [chainTree_size,size_of_one_leaf hp honly]
    have he := chainTree_embeds_tree_iff.mpr ⟨p,hp.1,Nat.le_refl _⟩
    exact Or.inl ⟨p.length,hsz,he,embeds_reverse_of_size_eq he hsz⟩

theorem sameShape_embeds_iff {s t u v : RootedTree} (hs : SameShape s t) (hu : SameShape u v) :
    Embeds s u ↔ Embeds t v :=
  ⟨fun h => embeds_trans (embeds_trans hs.2.2 h) hu.2.1,
   fun h => embeds_trans (embeds_trans hs.2.1 h) hu.2.2⟩

/-- In the standard opening model, a chain embeds in a sorted fork exactly up to its height. -/
theorem chainTree_embeds_forkTree_iff {n t a b : Nat} (hab : b ≤ a) :
    Embeds (chainTree n) (forkTree t a b) ↔ n ≤ t+a+1 := by
  rw [chainTree_embeds_tree_iff]
  constructor
  · rintro ⟨x,hx,hl⟩
    rcases mem_forkTree.mp hx with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ | ⟨i,hi,e⟩
    · rw [e,List.length_replicate] at hl; omega
    · rw [e,armAddr_length] at hl; omega
    · rw [e,armAddr_length] at hl; omega
  · intro h
    refine ⟨armAddr t 0 a,mem_forkTree.mpr (Or.inr (Or.inl ⟨a,Nat.le_refl _,rfl⟩)),?_⟩
    rw [armAddr_length]; omega

end WeakTree3


-- === inline LowerBoundActual ===


/-! The lower bound in the actual rooted-tree model. -/
namespace WeakTree3.LowerBound

noncomputable def actualRealization : TreeRealization :=
  realizationOfConstructors starTree combTree forkTree chainTree
    (by simpa only using starTree_size)
    (by simpa only using combTree_size)
    (fun t a b => by simpa only using forkTree_size t a b)
    (fun h => by simpa only using chainTree_size h)
    not_starTree_embeds_combTree
    (fun _ _ _ => not_starTree_embeds_forkTree)
    (fun _ => not_starTree_embeds_chainTree)
    (fun _ _ _ => not_combTree_embeds_forkTree)
    (fun _ => not_combTree_embeds_chainTree)
    (fun _ _ _ _ _ _ => forkTree_embeds_le)
    (fun _ _ _ _ => not_forkTree_embeds_chainTree)
    (fun _ _ => chainTree_embeds_iff.mp)

noncomputable def rootedSequence (i : Fin (3 * 2^48 - 8)) : RootedTree :=
  actualRealization.tree (attaining.get i)

theorem rootedSequence_bad : BoundedBad rootedSequence := by
  constructor
  · intro i
    change (actualRealization.tree (attaining.get i)).vertices.length ≤ i.val+4
    rw [actualRealization.size _ (attaining.valid i), Nat.add_comm]
    exact attaining.fits i
  · intro i j hij h
    exact attaining.bad i j hij
      (actualRealization.mayEmbed _ _ (attaining.valid i) (attaining.valid j) h)

theorem tree3_lower_bound :
    ∃ trees : Fin (3 * 2^48 - 8) → RootedTree, BoundedBad trees :=
  ⟨rootedSequence, rootedSequence_bad⟩

end WeakTree3.LowerBound


-- === inline FirstOpening ===


/-! The first two opening classifications in the prefix-closed address model. -/
namespace WeakTree3

private theorem opening_nodup_length {xs ys : List Address} (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := hsub List.mem_cons_self
    have hxs : xs ⊆ ys.erase a := by
      intro b hb
      exact (hy.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb),
        hsub (List.mem_cons_of_mem _ hb)⟩
    have h := ih (List.nodup_cons.mp hx).2 (hy.erase _) hxs
    have hp := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at h
    simp only [List.length_cons]
    omega

private theorem opening_map_nodup {l : List Address} (f : Address → Address) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    exact hl.1 ((hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e) ▸ hb)

/-- An injection on address-tree vertices cannot decrease vertex count. -/
theorem size_le_of_embeds {s t : RootedTree} (h : Embeds s t) :
    s.vertices.length ≤ t.vertices.length := by
  obtain ⟨f,hi,_⟩ := h
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hnodup : (s.vertices.map F).Nodup := by
    apply opening_map_nodup F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    change F a.val = F b.val at e
    rw [hF,hF] at e
    exact congrArg Subtype.val (hi a b (Subtype.ext e))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]
    exact (f a).property
  simpa only [List.length_map] using opening_nodup_length hnodup t.nodup hsub

/-- The first-move extension options, all of size four. `forkTree` counts
arm lengths minus one, so `forkTree 0 1 0` has arm lengths two and one. -/
def FirstOpening.Choices (t : RootedTree) : Prop :=
  t = chainTree 3 ∨ t = forkTree 0 1 0 ∨ t = forkTree 1 0 0 ∨ t = starTree

theorem FirstOpening.choices_size {t : RootedTree} (h : Choices t) : t.vertices.length = 4 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Every first move is covered by one of the four size-four openings. -/
theorem FirstOpening.cover (t : RootedTree) (hle : t.vertices.length ≤ 4) :
    ∃ s, Choices s ∧ Embeds t s := by
  by_cases hstar : Embeds starTree t
  · have hl := size_le_of_embeds hstar
    rw [starTree_size] at hl
    exact ⟨starTree, Or.inr (Or.inr (Or.inr rfl)),
      embeds_reverse_of_size_eq hstar (by rw [starTree_size]; omega)⟩
  have hcomb : ¬ Embeds combTree t := by
    intro h
    have hl := size_le_of_embeds h
    rw [combTree_size] at hl
    omega
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 3, Or.inl rfl, embeds_trans hs.2.2 (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases hd : d = 0
    · exact ⟨forkTree 0 1 0, Or.inr (Or.inl rfl), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩
    · exact ⟨forkTree 1 0 0, Or.inr (Or.inr (Or.inl rfl)), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩

/-- If the first move has size four already, this classification preserves
size and the original tree embeds both ways with its representative. -/
theorem FirstOpening.exact (t : RootedTree) (he : t.vertices.length = 4) :
    ∃ s, Choices s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := cover t (by omega)
  have hl := (choices_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- Second moves following the star, listed at maximal budget five. -/
def FirstOpening.AfterStar (t : RootedTree) : Prop :=
  t = combTree ∨ t = chainTree 4 ∨ t = forkTree 0 2 0 ∨ t = forkTree 0 1 1 ∨
  t = forkTree 1 1 0 ∨ t = forkTree 2 0 0

theorem FirstOpening.afterStar_size {t : RootedTree} (h : AfterStar t) : t.vertices.length = 5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem FirstOpening.afterStar_avoids_star {t : RootedTree} (h : AfterStar t) :
    ¬ Embeds starTree t := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_starTree_embeds_combTree
  · exact not_starTree_embeds_chainTree
  all_goals exact not_starTree_embeds_forkTree

/-- Every legal second move after the star extends to a legal opening of full
budget, including the standard comb case. -/
theorem FirstOpening.afterStar_cover (t : RootedTree) (hle : t.vertices.length ≤ 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ Embeds t s := by
  by_cases hcomb : Embeds combTree t
  · have hl := size_le_of_embeds hcomb
    rw [combTree_size] at hl
    exact ⟨combTree, Or.inl rfl, embeds_reverse_of_size_eq hcomb (by rw [combTree_size]; omega)⟩
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 4, Or.inr (Or.inl rfl), embeds_trans hs.2.2
      (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases h₂ : 2 ≤ d
    · exact ⟨forkTree 2 0 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by omega,by omega,by omega⟩)⟩
    · by_cases h₁ : d = 1
      · exact ⟨forkTree 1 1 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
            ⟨by omega,by omega,by omega⟩)⟩
      · by_cases hb : b = 0
        · exact ⟨forkTree 0 2 0, Or.inr (Or.inr (Or.inl rfl)),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩
        · exact ⟨forkTree 0 1 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩

theorem FirstOpening.afterStar_exact (t : RootedTree) (he : t.vertices.length = 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := afterStar_cover t (by omega) hstar
  have hl := (afterStar_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- A legal extension of the first move leaves the entire old tail legal. -/
theorem FirstOpening.replace_head {s t : RootedTree} {tail : List RootedTree}
    (h : Embeds s t) (bad : (s :: tail).Pairwise fun p q => ¬ Embeds p q) :
    (t :: tail).Pairwise fun p q => ¬ Embeds p q := by
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp bad
  exact List.pairwise_cons.mpr ⟨fun q hq htq => hhead q hq (embeds_trans h htq), htail⟩

/-- Normalize the first two positions without changing the length or the tail.
Nonstar starts need only have their first position normalized. Star starts
also have their second position normalized to one of the six full-budget moves. -/
theorem FirstOpening.classify_two (p q : RootedTree) (tail : List RootedTree)
    (hp : p.vertices.length ≤ 4) (hq : q.vertices.length ≤ 5)
    (bad : (p :: q :: tail).Pairwise fun s t => ¬ Embeds s t) :
    (∃ p', (p' = chainTree 3 ∨ p' = forkTree 0 1 0 ∨ p' = forkTree 1 0 0) ∧
      (p' :: q :: tail).Pairwise (fun s t => ¬ Embeds s t)) ∨
    ∃ q', AfterStar q' ∧ (starTree :: q' :: tail).Pairwise (fun s t => ¬ Embeds s t) := by
  obtain ⟨p', hp', hpp'⟩ := cover p hp
  have hb := replace_head hpp' bad
  rcases hp' with h | h | h | rfl
  · exact Or.inl ⟨p', Or.inl h, hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inl h), hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inr h), hb⟩
  · obtain ⟨hs, hqt⟩ := List.pairwise_cons.mp hb
    obtain ⟨q', hq', hqq'⟩ := afterStar_cover q hq (hs q List.mem_cons_self)
    refine Or.inr ⟨q', hq', List.pairwise_cons.mpr ⟨?_, replace_head hqq' hqt⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact afterStar_avoids_star hq'
    · exact hs t (List.mem_cons_of_mem _ ht)

end WeakTree3


-- === inline Tree3Assembly ===


namespace WeakTree3

/-- Interface left by normalizing the first two terms of a bounded bad list. -/
structure OpeningBounds : Prop where
  nonstar : ∀ (p q : RootedTree) (tail : List RootedTree),
    (p = chainTree 3 ∨ p = forkTree 0 1 0 ∨ p = forkTree 1 0 0) →
    q.vertices.length ≤ 5 →
    (∀ i : Fin tail.length, (tail.get i).vertices.length ≤ 6+i.val) →
    (p :: q :: tail).Pairwise (fun s t => ¬ Embeds s t) → 2+tail.length ≤ 3*2^48-8
  star : ∀ (q : RootedTree) (tail : List RootedTree), FirstOpening.AfterStar q →
    (∀ i : Fin tail.length, (tail.get i).vertices.length ≤ 6+i.val) →
    (starTree :: q :: tail).Pairwise (fun s t => ¬ Embeds s t) → 2+tail.length ≤ 3*2^48-8

/-- The remaining opening bounds, once proved, are sufficient for the exact
value. This theorem does not assert that those hypotheses have been proved. -/
theorem exact_of_openingBounds (cases : OpeningBounds) : Tree3Target := by
  refine ⟨LowerBound.tree3_lower_bound, ?_⟩
  rintro n ⟨ts, hf, hb⟩
  let xs := List.ofFn ts
  have hxlen : xs.length = n := List.length_ofFn
  have hfit (i : Fin xs.length) : (xs.get i).vertices.length ≤ i.val+4 := by
    have hi : i.val < n := by simpa only [hxlen] using i.isLt
    simpa only [xs, List.get_eq_getElem, List.getElem_ofFn] using hf ⟨i.val,hi⟩
  have hbad : xs.Pairwise (fun p q => ¬ Embeds p q) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hni : i < n := by simpa only [hxlen] using hi
    have hnj : j < n := by simpa only [hxlen] using hj
    simpa only [xs,List.getElem_ofFn] using hb ⟨i,hni⟩ ⟨j,hnj⟩ hij
  revert hxlen hfit hbad
  generalize xs = zs
  intro hxlen hfit hbad
  cases zs with
  | nil => simp at hxlen; omega
  | cons p xs =>
    cases xs with
    | nil => simp at hxlen; omega
    | cons q tail =>
      have hp : p.vertices.length ≤ 4 := hfit ⟨0,by simp⟩
      have hq : q.vertices.length ≤ 5 := hfit ⟨1,by simp⟩
      have ht (i : Fin tail.length) : (tail.get i).vertices.length ≤ 6+i.val := by
        have h := hfit ⟨i.val+2,by simp only [List.length_cons]; omega⟩
        change (tail.get i).vertices.length ≤ i.val+2+4 at h
        omega
      have h := FirstOpening.classify_two p q tail hp hq hbad
      have hh : 2+tail.length ≤ 3*2^48-8 := by
        rcases h with ⟨p', hp', hbad'⟩ | ⟨q', hq', hbad'⟩
        · exact cases.nonstar p' q tail hp' hq ht hbad'
        · exact cases.star q' tail hq' ht hbad'
      simp only [List.length_cons] at hxlen
      omega

end WeakTree3



-- === reduction: fits_of_get + OpeningBounds assembly + top-level solution ===
open WeakTree3

private theorem fits_of_get {α : Type} (size : α → Nat) (B : Nat) (xs : List α)
    (f : ∀ i : Fin xs.length, size (xs.get i) ≤ B+i.val) : RowCharging.Fits size B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨f ⟨0,by simp⟩, ih (B+1) ?_⟩
    intro i
    have h := f ⟨i.val+1,by simpa only [List.length_cons] using Nat.succ_lt_succ i.isLt⟩
    change size (xs.get i) ≤ B+(i.val+1) at h
    omega

private theorem solution_opening_bounds : OpeningBounds := by
  constructor
  · intro p q tail hp hq ht bad
    rcases hp with rfl | rfl | rfl
    · have h := WeakTree3.PartitionOpening.chain_length_le (q :: tail)
        ⟨hq, fits_of_get _ 6 tail ht⟩ bad
      simp only [List.length_cons] at h
      omega
    · have h := WeakTree3.length_le (q :: tail)
        ⟨hq, fits_of_get _ 6 tail ht⟩ bad
      simp only [List.length_cons] at h
      omega
    · have h := WeakTree3.PartitionOpening.spider_length_le (q :: tail)
        ⟨hq, fits_of_get _ 6 tail ht⟩ bad
      simp only [List.length_cons] at h
      omega
  · intro q tail hq ht bad
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact WeakTree3.StandardEarly.standard_opening_upper tail ht bad
    · have h := WeakTree3.StarSmallOpenings.after_chain_upper tail bad
      omega
    · have h := WeakTree3.StarSmallOpenings.after_root_fork_upper tail bad (fits_of_get _ 6 tail ht)
      omega
    · have hs := (List.pairwise_cons.mp bad).1
      have hb := (List.pairwise_cons.mp bad).2
      have h := WeakTree3.CaterpillarOpening.caterpillar_opening_upper tail
        (fun t hm => hs t (List.mem_cons_of_mem _ hm))
        (List.pairwise_cons.mp hb).1 (List.pairwise_cons.mp hb).2
        (fits_of_get _ 6 tail ht)
      omega
    · have h := WeakTree3.after_cherry_upper tail bad (fits_of_get _ 6 tail ht)
      omega
    · have h := WeakTree3.after_depthOne_upper tail bad (fits_of_get _ 6 tail ht)
      omega

theorem solution :
    ∀ (n : Nat), (∃ t : Fin n → RootedTree, BoundedBad t) → n ≤ 3 * 2^48 - 8 := by
  intro n h
  exact (exact_of_openingBounds solution_opening_bounds).2 n h

