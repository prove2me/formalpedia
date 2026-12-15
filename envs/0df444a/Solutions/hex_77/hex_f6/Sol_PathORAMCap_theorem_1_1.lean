-- Prove2me | solution 1 for PathORAMCap.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:37.740944+00:00
-- url     : https://prove2.me/submissions/01fb67c0-0bdf-49e6-803d-281ddde08a0a

import Definitions.hex_9e.hex_c4.Def_PathORAMCap_QLaw
import Definitions.hex_2f.hex_b5.Def_PathORAMCap_Leaf
import Definitions.hex_88.hex_b0.Def_PathORAMCap_targetLoads
import Definitions.hex_41.hex_a1.Def_OAI_Combinatorics_TreeEdit_FiniteProbability
import Definitions.hex_57.hex_86.Def_PathORAMCap_regionF
import Definitions.hex_be.hex_48.Def_PathORAMCap_overflowAux
import Mathlib
import Definitions.hex_ce.hex_8c.Def_PathORAMCap_HasUEST
import Definitions.hex_98.hex_47.Def_PathORAMCap_stashSize

section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
noncomputable section

/-- Each bucket records its observed load. Leaf flags record past reads. -/
inductive Tree : ℕ → Type
  | leaf (visited : Bool) : Tree 0
  | node {h : ℕ} (count : ℕ) (left right : Tree h) : Tree (h+1)
deriving DecidableEq

def seen {h : ℕ} : Tree h → Bool
  | .leaf b => b
  | .node _ l r => seen l || seen r

def empty : (h : ℕ) → Tree h
  | 0 => .leaf false
  | h+1 => .node 0 (empty h) (empty h)

def readPath : {h : ℕ} → Tree h → Leaf h → Tree h
  | 0, _, _ => .leaf true
  | _+1, .node a l r, x =>
    if x.head then .node a l (readPath r x.tail) else .node a (readPath l x.tail) r

def assignPath : {h : ℕ} → Tree h → Leaf h → Tree h
  | 0, s, _ => s
  | _+1, .node a l r, x =>
    if x.head then
      if seen r then .node a l (assignPath r x.tail)
      else .node (if seen l then a+1 else a) l r
    else
      if seen l then .node a (assignPath l x.tail) r
      else .node (if seen r then a+1 else a) l r

@[simp] theorem seen_read {h : ℕ} (s : Tree h) (x : Leaf h) : seen (readPath s x) = true := by
  induction s with
  | leaf => rfl
  | node a l r il ir => cases e : x.head <;> simp [readPath,e,seen,il,ir]

@[simp] theorem seen_assign {h : ℕ} (s : Tree h) (x : Leaf h) : seen (assignPath s x) = seen s := by
  induction s with
  | leaf => rfl
  | node a l r il ir =>
    cases e : x.head <;> cases hl : seen l <;> cases hr : seen r <;> simp [assignPath,e,hl,hr,seen,il,ir]

/-- Completed overflow law given the observed part of the tree. A node with
both children visited has revealed its entire load. -/
def loadLaw (a : ℕ) (closed : Bool) : PMF ℕ :=
  if closed then PMF.pure a else geomHalf.bind fun g => PMF.pure (a+g)

def pack (Z : ℕ) (p l r : PMF ℕ) : PMF ℕ :=
  p.bind fun g => l.bind fun i => r.bind fun j => PMF.pure (g+i+j-Z)

def law (Z : ℕ) {h : ℕ} : Tree h → PMF ℕ
  | .leaf _ => PMF.pure 0
  | .node a l r => pack Z (loadLaw a (seen l && seen r)) (law Z l) (law Z r)

@[simp] theorem seen_empty (h : ℕ) : seen (empty h) = false := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,seen,ih]

theorem empty_law (Z h : ℕ) : law Z (empty h) = QLaw Z h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,law,loadLaw,pack,ih,QLaw,PMF.bind_pure]

theorem first_read_law (Z : ℕ) {h : ℕ} (s : Tree h) (x : Leaf h) (hs : seen s=false) :
    law Z (readPath s x) = law Z s := by
  induction s with
  | leaf => rfl
  | node a l r il ir =>
    have hh : seen l = false ∧ seen r = false := by simpa [seen] using hs
    cases e : x.head <;> simp [readPath,e,law,hh.1,hh.2,il _ hh.1,ir _ hh.2]

def half : ℝ≥0∞ := ENNReal.ofReal (1/2)

private theorem geom_atom (g : ℕ) : geomHalf g = ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹) := by
  change ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ g) = _
  congr 1
  simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]

private theorem geom_succ (g : ℕ) : geomHalf (g+1) = half * geomHalf g := by
  rw [geom_atom,geom_atom,half,← ENNReal.ofReal_mul (by norm_num),pow_succ (2:ℝ) (g+1)]
  congr 1; field_simp

/-- A mixture identity stated pointwise, to transport it through PMF binds. -/
def Split (p a b : PMF ℕ) : Prop := ∀ k, p k = half * a k + half * b k

private theorem half_add : half+half=1 := by
  unfold half; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private theorem same (p : PMF ℕ) : Split p p p := by
  intro k; rw [← add_mul,half_add,one_mul]

private theorem split_load (a : ℕ) : Split (loadLaw a false) (loadLaw (a+1) false) (loadLaw a true) := by
  intro k
  simp only [loadLaw,Bool.false_eq_true,if_false,if_true,PMF.bind_apply]
  rw [tsum_eq_zero_add' ENNReal.summable,geom_atom 0]
  simp only [zero_add,pow_one,Nat.add_zero]
  rw [show ENNReal.ofReal (2:ℝ)⁻¹ = half by simp [half,one_div]]
  rw [add_comm,ENNReal.tsum_mul_left.symm]
  congr 1
  apply tsum_congr; intro g
  rw [geom_succ,mul_assoc,show a+(g+1)=a+1+g by omega]

private theorem bind_split {p a b : PMF ℕ} (e : Split p a b) (f : ℕ → PMF ℕ) :
    Split (p.bind f) (a.bind f) (b.bind f) := by
  unfold Split at e; intro k; simp only [PMF.bind_apply,e,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]

private theorem split_bind (p : PMF ℕ) {f a b : ℕ → PMF ℕ} (e : ∀ i, Split (f i) (a i) (b i)) :
    Split (p.bind f) (p.bind a) (p.bind b) := by
  intro k; simp only [PMF.bind_apply, e _ k,mul_add,ENNReal.tsum_add]
  simp_rw [← mul_assoc, mul_comm _ half,mul_assoc,ENNReal.tsum_mul_left]

private theorem left_mix (Z : ℕ) (p r : PMF ℕ) {l a b : PMF ℕ} (e : Split l a b) :
    Split (pack Z p l r) (pack Z p a r) (pack Z p b r) :=
  split_bind p (fun _ => bind_split e _)

private theorem right_mix (Z : ℕ) (p l : PMF ℕ) {r a b : PMF ℕ} (e : Split r a b) :
    Split (pack Z p l r) (pack Z p l a) (pack Z p l b) :=
  split_bind p (fun _ => split_bind l (fun _ => bind_split e _))

/-- Given any revealed tree and any arrival location, a fair choice of assignment
or read preserves the completed overflow law. -/
theorem fair_step (Z : ℕ) {h : ℕ} (s : Tree h) (x : Leaf h) :
    Split (law Z s) (law Z (assignPath s x)) (law Z (readPath s x)) := by
  induction s with
  | leaf => exact same _
  | node a l r il ir =>
    cases dir : x.head
    · cases hl : seen l
      · cases hr : seen r <;> simp only [assignPath,readPath,dir,hl,hr,law,seen_read,
          Bool.false_eq_true,if_true,if_false,Bool.false_and,Bool.true_and,first_read_law Z l x.tail hl]
        · exact same _
        · exact bind_split (split_load a) _
      · simpa [assignPath,readPath,dir,hl,law] using left_mix Z
          (loadLaw a (seen r)) (law Z r) (il x.tail)
    · cases hr : seen r
      · cases hl : seen l <;> simp only [assignPath,readPath,dir,hr,hl,law,seen_read,
          Bool.false_eq_true,if_true,if_false,Bool.and_false,Bool.and_true,first_read_law Z r x.tail hr]
        · exact same _
        · exact bind_split (split_load a) _
      · simpa [assignPath,readPath,dir,hr,law] using right_mix Z
          (loadLaw a (seen l)) (law Z l) (ir x.tail)

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
open Classical
noncomputable section

def visited {h : ℕ} (s : Tree h) : List Bool → Bool
  | [] => seen s
  | b::t => match s with
    | .leaf _ => false
    | .node _ l r => if b then visited r t else visited l t

def tally {h : ℕ} (s : Tree h) : List Bool → ℕ
  | [] => match s with
    | .leaf _ => 0
    | .node a _ _ => a
  | b::t => match s with
    | .leaf _ => 0
    | .node _ l r => if b then tally r t else tally l t

private theorem assign_unseen {h : ℕ} (s : Tree h) (x : Leaf h) (hs : seen s=false) :
    assignPath s x = s := by
  cases s with
  | leaf => rfl
  | node a l r =>
    have hl : seen l=false ∧ seen r=false := by simpa [seen] using hs
    simp [assignPath,hl.1,hl.2]

private theorem assign_left {h : ℕ} (a : ℕ) (l r : Tree h) (x : Leaf h) :
    assignPath (.node a l r) (List.Vector.cons false x) =
    .node (if seen l=false ∧ seen r=true then a+1 else a) (assignPath l x) r := by
  cases e : seen l <;> simp [assignPath,e,assign_unseen,ite_apply] <;> cases seen r <;> rfl

private theorem assign_right {h : ℕ} (a : ℕ) (l r : Tree h) (x : Leaf h) :
    assignPath (.node a l r) (List.Vector.cons true x) =
    .node (if seen r=false ∧ seen l=true then a+1 else a) l (assignPath r x) := by
  cases e : seen r <;> simp [assignPath,e,assign_unseen,ite_apply] <;> cases seen l <;> rfl

theorem visited_read {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) :
    visited (readPath s x) t ↔ visited s t ∨ t <+: x.toList := by
  induction s generalizing t with
  | leaf b =>
    have emp : x.toList = [] := List.eq_nil_of_length_eq_zero x.2
    cases t <;> simp [readPath,visited,seen,emp]
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil => simp [visited]
    | cons c t => cases b <;> cases c <;> simp [readPath,visited,il,ir,List.cons_prefix_cons]

theorem visited_assign {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) :
    visited (assignPath s x) t = visited s t := by
  induction s generalizing t with
  | leaf => rfl
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil => simpa only [visited] using (seen_assign (.node a l r) (List.Vector.cons b y))
    | cons c t => cases b <;> cases c <;> simp [assign_left,assign_right,visited,il,ir]

theorem tally_read {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) :
    tally (readPath s x) t = tally s t := by
  induction s generalizing t with
  | leaf => cases t <;> rfl
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil => cases b <;> rfl
    | cons c t => cases b <;> cases c <;> simp [readPath,tally,il,ir]

def endsAt {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) : Prop :=
  (t <+: x.toList ∧ visited s t) ∧
    ∀ c : Bool, ¬(t++[c] <+: x.toList ∧ visited s (t++[c]))

theorem tally_assign {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) (ht : t.length<h) :
    tally (assignPath s x) t = tally s t + (if endsAt s x t then 1 else 0) := by
  induction s generalizing t with
  | leaf => omega
  | @node h a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil =>
      cases b <;> cases hl : seen l <;> cases hr : seen r <;>
        simp [assign_left,assign_right,tally,endsAt,visited,seen,hl,hr,Bool.forall_bool,List.cons_prefix_cons]
    | cons c t =>
      have short : t.length<h := by simp at ht; omega
      cases b <;> cases c <;>
        simp [assign_left,assign_right,tally,endsAt,visited,List.cons_prefix_cons,il _ t short,ir _ t short]

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

private def exchange {N s : ℕ} (b : Fin N) (j : Fin s) (ω : Labels N s) : Labels N s :=
  (Function.update ω.1 b (ω.2 j), Function.update ω.2 j (ω.1 b))

private def exchangeEquiv {N s : ℕ} (b : Fin N) (j : Fin s) : Equiv.Perm (Labels N s) :=
  let inv : Function.Involutive (exchange b j) := by
    intro ω
    apply Prod.ext
    · funext i; by_cases eq : i=b <;> simp [exchange,Function.update,eq]
    · funext i; by_cases eq : i=j <;> simp [exchange,Function.update,eq]
  { toFun := exchange b j, invFun := exchange b j, left_inv := inv, right_inv := inv }

/-- Each access swaps its address's current label with its fresh random input. -/
def labelPermutation {N s : ℕ} (α : Fin s → Fin N) : ℕ → Equiv.Perm (Labels N s)
  | 0 => Equiv.refl _
  | t+1 => if e : t < s then (labelPermutation α t).trans (exchangeEquiv (α ⟨t,e⟩) ⟨t,e⟩)
    else labelPermutation α t

theorem labelPermutation_coords {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) :
    ((labelPermutation α t) ω).1 = posAfter α ω t ∧
    ∀ j : Fin s, ((labelPermutation α t) ω).2 j =
      if j.val < t then oldLabel α ω j else ω.2 j := by
  induction t with
  | zero => simp [labelPermutation,posAfter]
  | succ t ih =>
    by_cases ht : t < s
    · let j : Fin s := ⟨t,ht⟩
      simp only [labelPermutation,dif_pos ht,Equiv.trans_apply,posAfter]
      change Function.update _ (α j) _ = Function.update _ (α j) _ ∧ _
      constructor
      · rw [ih.1, ih.2 j, if_neg (show ¬ j.val < t by simp [j])]
      · intro k
        change Function.update ((labelPermutation α t) ω).2 j (((labelPermutation α t) ω).1 (α j)) k = _
        by_cases hk : k=j
        · subst k; simp [ih.1,j,oldLabel]
        · rw [Function.update_of_ne hk,ih.2]
          have neq : k.val ≠ t := by intro he; exact hk (Fin.ext he)
          by_cases h : k.val < t <;> simp [h,show (k.val < t+1) ↔ k.val < t by omega]
    · simp only [labelPermutation,dif_neg ht,posAfter]
      exact ⟨ih.1,fun j => by rw [ih.2]; simp [show j.val < t by omega,show j.val < t+1 by omega]⟩

/-- Final labels and old read-path labels have the full joint product-uniform law. -/
theorem mean_final_and_reads {N s : ℕ} (α : Fin s → Fin N) (F : Labels N s → ℝ) :
    mean (fun ω : Labels N s => F (posAfter α ω s, oldLabel α ω)) = mean F := by
  have eq (ω : Labels N s) : (labelPermutation α s) ω = (posAfter α ω s,oldLabel α ω) := by
    apply Prod.ext (labelPermutation_coords α ω s).1
    funext j
    simpa [j.isLt] using (labelPermutation_coords α ω s).2 j
  unfold mean
  simp_rw [← eq]
  rw [Equiv.sum_comp (labelPermutation α s) F]

private theorem last_scan {N : ℕ} (b : Fin N) : lastAccess (fun i => i) N b = b.val := by
  unfold lastAccess
  have eq : (Finset.univ.filter fun j : Fin N => j.val < N ∧ j=b) = {b} := by
    ext j; simp [j.isLt]
  rw [eq]; simp

/-- Deepest common prefix of the block label with a suffix of independent read paths. -/
def scanTarget {N : ℕ} (ω : Labels N N) (b : Fin N) : List Bool :=
  let y := (ω.1 b).toList
  y.take ((Finset.univ.filter (fun j : Fin N => b ≤ j)).sup
    (fun j => (commonPrefix y (ω.2 j).toList).length))

theorem scanTarget_eq {N : ℕ} (ω : Labels N N) (b : Fin N) :
    scanTarget (labelPermutation (fun i => i) N ω) b = target (fun i => i) ω N b := by
  simp only [scanTarget,target,last_scan,(labelPermutation_coords (fun i => i) ω N).1]
  simp only [(labelPermutation_coords (fun i => i) ω N).2,Fin.is_lt,if_true,and_true,Fin.le_def]

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

private theorem lcp (x y : List Bool) :
    (commonPrefix x y <+: x) ∧ (commonPrefix x y <+: y) ∧
      ∀ v : List Bool, v <+: x → v <+: y → v <+: commonPrefix x y := by
  induction x generalizing y with
  | nil => simp [commonPrefix]
  | cons a x ih =>
    cases y with
    | nil => simp [commonPrefix]
    | cons b y =>
      by_cases h : a=b
      · subst b; obtain ⟨hx,hy,hxy⟩ := ih y
        simp only [commonPrefix,if_true,List.cons_prefix_cons,true_and]
        refine ⟨hx,hy,?_⟩
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]
      · simp only [commonPrefix,if_neg h,List.nil_prefix,true_and]
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]

/-- A target reaches a prefix exactly when both its assigned leaf and at least
one read path since the block's access reach that prefix. -/
theorem prefix_scanTarget_iff {N : ℕ} (ω : Labels N N) (b : Fin N) (v : List Bool) :
    v <+: scanTarget ω b ↔ v <+: (ω.1 b).toList ∧
      ∃ j : Fin N, b ≤ j ∧ v <+: (ω.2 j).toList := by
  let T := Finset.univ.filter (fun j : Fin N => b ≤ j)
  let f := fun j : Fin N => (commonPrefix (ω.1 b).toList (ω.2 j).toList).length
  change v <+: (ω.1 b).toList.take (T.sup f) ↔ _
  rw [List.prefix_take_iff]
  constructor
  · rintro ⟨hv,hlen⟩
    obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_sup T ⟨b,by simp [T]⟩ f
    obtain ⟨hx,hy,_⟩ := lcp (ω.1 b).toList (ω.2 j).toList
    exact ⟨hv,j,(Finset.mem_filter.mp hj).2,(List.prefix_of_prefix_length_le hv hx (show v.length ≤ f j by rwa [← eq])).trans hy⟩
  · rintro ⟨hv,j,hbj,hj⟩
    have pre := (lcp (ω.1 b).toList (ω.2 j).toList).2.2 v hv hj
    exact ⟨hv,pre.length_le.trans (Finset.le_sup (f:=f) (show j ∈ T by simp [T,hbj]))⟩

private theorem avg_pi {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (f : I → A → ℝ) :
    mean (fun x : I → A => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  classical
  unfold mean
  rw [← Fintype.prod_sum]
  simp [Finset.prod_mul_distrib,Fintype.card_fun,inv_pow]

private theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun w : A × B => f w.1*g w.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp [Fintype.card_prod,mul_inv_rev]; ring

private theorem avg_one {A : Type*} [Fintype A] [Nonempty A] :
    mean (fun _ : A => (1:ℝ)) = 1 := by
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos.ne']

private theorem avg_compl {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean (fun x => 1-f x) = 1-mean f := by
  conv_rhs => lhs; rw [← avg_one (A:=A)]
  simp only [mean,Finset.sum_sub_distrib,mul_sub]

private def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

/-- The single-leaf prefix probability under the uniform leaf law. -/
noncomputable def prefixMass (L : ℕ) (v : List Bool) : ℝ :=
  mean (fun x : Leaf L => bit (v <+: x.toList))

theorem scan_prefix_probability {N : ℕ} (b : Fin N) (v : List Bool) :
    probability (fun ω : Labels N N => v <+: target (fun i => i) ω N b) =
      prefixMass (treeDepth N) v * (1-(1-prefixMass (treeDepth N) v)^(N-b.val)) := by
  classical
  let A := Leaf (treeDepth N)
  let P := fun x : A => v <+: x.toList
  let good := fun y : Fin N → A => bit (P (y b))
  let hit := fun x : Fin N → A => bit (∃ j, b ≤ j ∧ P (x j))
  have leaf : mean good = prefixMass (treeDepth N) v := by
    let f := fun (j : Fin N) (y : A) => if j=b then bit (P y) else (1:ℝ)
    have pt (y : Fin N → A) : (∏ j, f j (y j)) = good y := by simp [f,good]
    rw [show mean good = mean (fun y : Fin N → A => ∏ j, f j (y j)) by simp_rw [pt],avg_pi]
    have fac (j : Fin N) : mean (f j) = if j=b then prefixMass (treeDepth N) v else 1 := by
      by_cases h : j=b <;> simp [f,h,avg_one,prefixMass,P]
      congr 1
    simp_rw [fac]; simp
  let miss := fun (j : Fin N) (y : A) => if b ≤ j ∧ P y then (0:ℝ) else 1
  have pt (x : Fin N → A) : hit x = 1-∏ j, miss j (x j) := by
    by_cases h : ∃ j, b ≤ j ∧ P (x j)
    · obtain ⟨j,hj⟩ := h
      have z : ∏ i, miss i (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [miss,hj])
      simp [hit,bit,z,show ∃ j, b ≤ j ∧ P (x j) from ⟨j,hj⟩]
    · have zero (j : Fin N) : ¬ (b ≤ j ∧ P (x j)) := fun hj => h ⟨j,hj⟩
      simp [hit,bit,h,miss,zero]
  have fac (j : Fin N) : mean (miss j) = if b ≤ j then 1-prefixMass (treeDepth N) v else 1 := by
    by_cases h : b ≤ j
    · simp only [if_pos h]
      unfold prefixMass; rw [← avg_compl]
      congr 1; funext x; by_cases hx : P x <;> simp_all [miss,prefixMass,P,bit]
    · simp [miss,h,avg_one]
  have hits : mean hit = 1-(1-prefixMass (treeDepth N) v)^(N-b.val) := by
    rw [show hit = _ from funext pt,avg_compl,avg_pi]
    simp_rw [fac]
    rw [← Finset.prod_filter]
    simp [show Finset.univ.filter (fun j : Fin N => b ≤ j) = Finset.Ici b by ext; simp, Fin.card_Ici]
  let F := fun ω : Labels N N => good ω.1 * hit ω.2
  have reflaw : probability (fun ω : Labels N N => v <+: target (fun i => i) ω N b) =
      mean (fun ω => F (labelPermutation (fun i => i) N ω)) := by
    unfold probability
    congr 1; funext ω
    let w := labelPermutation (fun i : Fin N => i) N ω
    have iff : v <+: target (fun i => i) ω N b ↔ P (w.1 b) ∧ ∃ j, b ≤ j ∧ P (w.2 j) := by
      rw [← scanTarget_eq ω b]; exact prefix_scanTarget_iff _ _ _
    by_cases a : P (w.1 b) <;> by_cases c : ∃ j, b ≤ j ∧ P (w.2 j) <;>
      change _ = good w.1 * hit w.2 <;>
      simp [iff,good,hit,bit,a,c]
  rw [reflaw]
  have eq : mean (fun ω => F (labelPermutation (fun i => i) N ω)) = mean F := by
    unfold mean; rw [Equiv.sum_comp _ F]
  rw [eq]
  exact (avg_prod good hit).trans (by rw [leaf,hits])

private def consLeaf (d : ℕ) : (Bool × Leaf d) ≃ Leaf (d+1) where
  toFun x := List.Vector.cons x.1 x.2
  invFun x := (x.head,x.tail)
  left_inv x := by simp
  right_inv x := List.Vector.cons_head_tail x

private theorem prefixMass_cons (L : ℕ) (a : Bool) (v : List Bool) :
    prefixMass (L+1) (a::v) = (2:ℝ)⁻¹ * prefixMass L v := by
  unfold prefixMass mean
  rw [← Equiv.sum_comp (consLeaf L) (fun x => bit (a::v <+: x.toList)),Fintype.sum_prod_type]
  cases a <;> simp [bit,consLeaf,Fintype.sum_bool,Leaf,pow_succ,mul_inv_rev,mul_assoc]

theorem prefixMass_exact (v : List Bool) (L : ℕ) (h : v.length ≤ L) :
    prefixMass L v = (2:ℝ)⁻¹ ^ v.length := by
  induction v generalizing L with
  | nil => simp [prefixMass,bit,avg_one]
  | cons a v ih =>
    cases L with
    | zero => simp at h
    | succ L =>
      rw [prefixMass_cons,ih L (by simpa using h)]
      simp [pow_succ,mul_comm]

/-- Exact marginal law for a prefix of length at most the scan tree depth. -/
theorem full_scan_prefix_law {N : ℕ} (b : Fin N) (v : List Bool) (hv : v.length ≤ treeDepth N) :
    probability (fun ω : Labels N N => v <+: target (fun i => i) ω N b) =
      ((2:ℝ)⁻¹ ^ v.length) * (1-(1-(2:ℝ)⁻¹ ^ v.length)^(N-b.val)) := by
  rw [scan_prefix_probability,prefixMass_exact _ _ hv]

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open OAI.TreeEdit.FiniteProbability
open Classical
noncomputable section

/-- Outside leaves have no mark; inside leaves record the next H routing bits. -/
def mark {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (y : Leaf D) : Option (Leaf H) :=
  if v <+: y.toList then some ⟨(y.toList.drop v.length).take H,
    List.length_take_of_le (by simp; omega)⟩ else none

def hits {H : ℕ} (u : Option (Leaf H)) (t : List Bool) : Prop :=
  ∃ x, u = some x ∧ t <+: x.toList

theorem hits_mark {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (y : Leaf D)
    (t : List Bool) (ht : t.length ≤ H) :
    hits (mark v hd y) t ↔ v++t <+: y.toList := by
  by_cases h : v <+: y.toList
  · obtain ⟨s,hs⟩ := h
    simp only [hits,mark,← hs,List.prefix_append,if_true,List.drop_left,
      List.prefix_append_right_inj]
    constructor
    · rintro ⟨x,hx,pt⟩; cases hx
      exact (List.prefix_take_iff.mp pt).1
    · intro pt; exact ⟨_,rfl,List.prefix_take_iff.mpr ⟨pt,ht⟩⟩
  · have no : ¬ v++t <+: y.toList := fun e => h ((List.prefix_append _ _).trans e)
    simp [hits,mark,h,no]

theorem mark_some {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (y : Leaf D) (x : Leaf H) :
    mark v hd y = some x ↔ v++x.toList <+: y.toList := by
  rw [← hits_mark v hd y x.toList (by simp)]
  constructor
  · intro e; exact ⟨x,e,by simp⟩
  · rintro ⟨z,h,p⟩
    have eq : x=z := Subtype.ext (p.eq_of_length (by simp))
    simpa [eq] using h

def mass {H : ℕ} (d : ℕ) (x : Option (Leaf H)) : ℝ :=
  match x with
  | none => 1-(2:ℝ)⁻¹^d
  | some _ => (2:ℝ)⁻¹^(d+H)

theorem mark_law {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (x : Option (Leaf H)) :
    probability (fun y : Leaf D => mark v hd y = x) = mass v.length x := by
  have one : mean (fun _ : Leaf D => (1:ℝ)) = 1 := by simp [mean,Leaf]
  cases x with
  | some x =>
    calc
      _ = prefixMass D (v++x.toList) := by
        unfold probability prefixMass; congr 1; funext a
        change (@ite ℝ (mark v hd a = some x) (Classical.propDecidable _) 1 0) =
          (if v++x.toList <+: a.toList then 1 else 0)
        by_cases h : mark v hd a = some x
        · simp [h,(mark_some v hd a x).mp h]
        · simp [h]; exact mt (mark_some v hd a x).mpr h
      _ = _ := by rw [prefixMass_exact _ _ (by simpa using hd)]; simp [mass]
  | none =>
    calc
      _ = mean (fun y : Leaf D => 1-(if v <+: y.toList then (1:ℝ) else 0)) := by
        unfold probability; congr 1; funext y; by_cases h : v <+: y.toList <;> simp [mark,h]
      _ = mean (fun _ : Leaf D => (1:ℝ)) - prefixMass D v := by
        unfold mean prefixMass
        rw [Finset.sum_sub_distrib,mul_sub]; rfl
      _ = _ := by rw [one,prefixMass_exact _ _ (by omega)]; rfl

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open Classical
noncomputable section
abbrev Window (n H : ℕ) := Fin n → Option (Leaf H) × Option (Leaf H)

def slot {N n : ℕ} (hn : n ≤ N) : Fin n ↪ Fin N where
  toFun i := ⟨N-n+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j e; apply Fin.ext; have := congrArg Fin.val e; simpa using this

def window {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (z : Labels N N) : Window n H := fun i =>
  (mark v hd (z.1 (slot hn i)), mark v hd (z.2 (slot hn i)))

def reaches {n H : ℕ} (m : Window n H) (i : Fin n) (t : List Bool) : Prop :=
  hits (m i).1 t ∧ ∃ j, i ≤ j ∧ hits (m j).2 t

def stops {n H : ℕ} (m : Window n H) (i : Fin n) (t : List Bool) : Prop :=
  reaches m i t ∧ ∀ c : Bool, ¬ reaches m i (t++[c])

theorem reaches_iff {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (z : Labels N N) (i : Fin n) (t : List Bool) (ht : t.length ≤ H) :
    reaches (window hn v hd z) i t ↔ v++t <+: scanTarget z (slot hn i) := by
  rw [prefix_scanTarget_iff]
  unfold reaches window
  simp only [hits_mark _ _ _ _ ht]
  constructor
  · rintro ⟨a,j,hj,h⟩
    exact ⟨a,slot hn j,Nat.add_le_add_left hj _,h⟩
  · rintro ⟨a,j,hj,h⟩
    change N-n+i.val ≤ j.val at hj
    let k : Fin n := ⟨j.val-(N-n),by have := j.isLt; omega⟩
    have eq : slot hn k = j := Fin.ext (by change N-n+(j.val-(N-n))=j.val; omega)
    exact ⟨a,k,(show i.val ≤ j.val-(N-n) by omega),eq ▸ h⟩

private theorem stop_list (w y : List Bool) :
    (w <+: y ∧ ∀ c : Bool, ¬ w++[c] <+: y) ↔ y=w := by
  constructor
  · rintro ⟨⟨s,rfl⟩,h⟩
    cases s with
    | nil => simp
    | cons c s => exact False.elim (h c (by simp))
  · rintro rfl; exact ⟨by simp,fun c h => by have := h.length_le; simp at this⟩

theorem stops_iff {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (z : Labels N N) (i : Fin n) (t : List Bool) (ht : t.length < H) :
    stops (window hn v hd z) i t ↔ scanTarget z (slot hn i) = v++t := by
  rw [← stop_list]
  unfold stops
  have child (c : Bool) := reaches_iff hn v hd z i (t++[c]) (by simp; omega)
  simp_rw [reaches_iff hn v hd z i t ht.le,child,List.append_assoc]

def score {n H : ℕ} (K : ℕ) (m : Window n H) : ℝ :=
  min (K:ℝ) (overflowAux 3 H (fun t => ((Finset.univ.filter fun i => stops m i t).card:ℝ)) [])

theorem region_score (L H K n : ℕ) (hn : n ≤ 2^L) (v : List Bool)
    (hd : v.length+H ≤ treeDepth (2^L)) (ω : Labels (2^L) (2^L)) :
    regionF L H K n ω v =
      score K (window hn v hd (labelPermutation (fun i => i) (2^L) ω)) := by
  let z := labelPermutation (fun i : Fin (2^L) => i) (2^L) ω
  let m := window hn v hd z
  have load (t : List Bool) (ht : t.length < H) : regionLoad L H n ω v (v++t) =
      (Finset.univ.filter fun i => stops m i t).card := by
    unfold regionLoad
    rw [← Finset.card_map (f:=slot hn)]
    congr 1; ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,List.prefix_append,
      List.length_append,Nat.add_lt_add_iff_left,ht,and_true]
    constructor
    · rintro ⟨hb,he⟩
      let i : Fin n := ⟨b.val-(2^L-n),by have := b.isLt; omega⟩
      have eq : slot hn i = b := Fin.ext (by change 2^L-n+(b.val-(2^L-n))=b.val; omega)
      refine ⟨i,(stops_iff hn v hd z i t ht).mpr ?_,eq⟩
      rw [eq]; exact (scanTarget_eq ω b).trans he
    · rintro ⟨i,hi,rfl⟩
      exact ⟨Nat.le_add_right _ _,(scanTarget_eq ω _).symm.trans ((stops_iff hn v hd z i t ht).mp hi)⟩
  have aux (h : ℕ) (t : List Bool) (len : t.length+h ≤ H) :
      overflowAux 3 h (fun w => (regionLoad L H n ω v w:ℝ)) (v++t) =
      overflowAux 3 h (fun w => ((Finset.univ.filter fun i => stops m i w).card:ℝ)) t := by
    induction h generalizing t with
    | zero => rfl
    | succ h ih =>
      simp only [overflowAux,load t (by omega),List.append_assoc,ih (t++[false]) (by simp; omega),
        ih (t++[true]) (by simp; omega)]
  unfold regionF score
  exact congrArg (min (K:ℝ)) (by simpa using aux H [] (by simp))

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

/-- A map with constant fibre size preserves the normalized finite average. -/
theorem mean_pullback {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [DecidableEq B] (f : A → B) (fib : ∀ y, Fintype.card A =
      Fintype.card B * (Finset.univ.filter (fun x => f x = y)).card) (F : B → ℝ) :
    mean (fun x => F (f x)) = mean F := by
  classical
  have posA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have posB : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have card (y : B) : ((Finset.univ.filter (fun x => f x = y)).card:ℝ) =
        (Fintype.card A : ℝ) / Fintype.card B := by
    apply (eq_div_iff posB.ne').mpr
    rw [mul_comm]; exact_mod_cast (fib y).symm
  have sum : (∑ x, F (f x)) = ∑ y, ((Fintype.card A:ℝ)/Fintype.card B)*F y := by
    calc
      _ = ∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), F (f x) :=
        (Finset.sum_fiberwise Finset.univ f (fun x => F (f x))).symm
      _ = _ := by
        apply Finset.sum_congr rfl; intro y _
        rw [← card y,← nsmul_eq_mul,← Finset.sum_const]
        apply Finset.sum_congr rfl; intro x hx
        rw [(Finset.mem_filter.mp hx).2]
  unfold mean; rw [sum,← Finset.mul_sum]
  field_simp

/-- Root overflow from independent block labels and independent read paths. -/
noncomputable def independentScanOverflow (L : ℕ) (ω : Labels (2^L) (2^L)) : ℝ :=
  overflowD 4 L (fun v => (Finset.univ.filter (fun b => scanTarget ω b = v)).card)

private theorem overflow_reindex (L : ℕ) (ω : Labels (2^L) (2^L)) :
    independentScanOverflow L (labelPermutation (fun i => i) (2^L) ω) =
      overflowD 4 (treeDepth (2^L)) (targetLoads (fun i => i) ω (2^L)) := by
  have depth : treeDepth (2^L) = L := by simp [treeDepth,Nat.clog_pow 2 L (by decide)]
  rw [depth]; unfold independentScanOverflow
  congr 1; funext v; unfold targetLoads
  congr 1; ext b
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,scanTarget_eq]
  exact ⟨fun h => ⟨⟨b,b.isLt,rfl⟩,h⟩,And.right⟩

/-- The two remaining comparisons are a pathwise full-scan coupling (Lemma 4.12)
and a moment estimate on two arrays of independent labels. -/
theorem proposition_4_3_of_scan_comparisons (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s)
    (α : Fin s → Fin N) (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2)
    (couple : ∃ (Ω' : Type) (_ : Fintype Ω'), Nonempty Ω' ∧
      ∃ (f : Ω' → Labels N s) (g : Ω' → Labels (2 ^ treeDepth N) (2 ^ treeDepth N)),
        (∀ ω : Labels N s, Fintype.card Ω' =
          Fintype.card (Labels N s) * (Finset.univ.filter (fun ω' => f ω' = ω)).card) ∧
        (∀ ω : Labels (2 ^ treeDepth N) (2 ^ treeDepth N), Fintype.card Ω' =
          Fintype.card (Labels (2 ^ treeDepth N) (2 ^ treeDepth N)) *
            (Finset.univ.filter (fun ω' => g ω' = ω)).card) ∧
        ∀ ω' : Ω', (stashSize 4 α (f ω') s : ℝ) ≤
          overflowD 4 (treeDepth (2 ^ treeDepth N))
            (targetLoads (fun i => i) (g ω') (2 ^ treeDepth N)))
    (scan : ENNReal.ofReal (mean (fun ω => u ^ independentScanOverflow (treeDepth N) ω)) ≤
      QMoment 4 (treeDepth N + 1) u) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u := by
  classical
  obtain ⟨Ω,inst,nonempty,f,g,hf,hg,bound⟩ := couple
  let L := treeDepth N
  let F := fun ω : Labels N s => u ^ stashSize 4 α ω s
  let G := fun ω => u ^ independentScanOverflow L ω
  let e := labelPermutation (fun i : Fin (2^L) => i) (2^L)
  apply le_trans _ scan
  apply ENNReal.ofReal_le_ofReal
  change mean F ≤ mean G
  rw [← mean_pullback f hf F]
  have eq : mean (fun ω => G (e ω)) = mean G := by
    unfold mean; rw [Equiv.sum_comp e G]
  rw [← eq,← mean_pullback g hg]
  unfold mean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  change u ^ stashSize 4 α (f i) s ≤ u ^ independentScanOverflow L (e (g i))
  rw [overflow_reindex]
  exact_mod_cast Real.rpow_le_rpow_of_exponent_le hu1.le (bound i)

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap

/-- Reading distinct coordinates of a uniform array, followed by a bijective
change of variables, gives an exactly uniform finite marginal. -/
theorem uniform_coordinate_fibres {I K X B : Type} [Fintype I] [Fintype K] [DecidableEq K] [Fintype X]
    [Fintype B] [DecidableEq B] (i : I ↪ K) (decode : (I → X) ≃ B) (b : B) :
    Fintype.card (K → X) = Fintype.card B *
      (Finset.univ.filter (fun z : K → X => decode (fun j => z (i j)) = b)).card := by
  classical
  let C := {k : K // k ∉ Set.range i} → X
  let e₁ := Equiv.piEquivPiSubtypeProd (fun k => k ∈ Set.range i) (fun _ => X)
  let e₂ : (Set.range i → X) ≃ (I → X) :=
    (Equiv.ofInjective i i.injective).symm.arrowCongr (Equiv.refl X)
  let e : (K → X) ≃ B × C :=
    e₁.trans ((e₂.trans decode).prodCongr (Equiv.refl C))
  have fst (z) : (e z).1 = decode (fun j => z (i j)) := rfl
  let S := Finset.univ.filter (fun z : K → X => decode (fun j => z (i j)) = b)
  have mem (z) : z ∈ S ↔ (e z).1 = b := by simp [S,fst]
  let fibre : S ≃ C := {
    toFun := fun z => (e z.val).2
    invFun := fun c => ⟨e.symm (b,c),(mem _).mpr (by simp)⟩
    left_inv := by
      intro z; apply Subtype.ext; apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext ((mem _).mp z.property).symm rfl
    right_inv := by intro c; simp }
  have eq : S.card = Fintype.card C := by simpa using Fintype.card_congr fibre
  change Fintype.card (K → X) = Fintype.card B * S.card
  rw [eq,Fintype.card_congr e,Fintype.card_prod]

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open OAI.TreeEdit.FiniteProbability
open Classical
noncomputable section

private def ind (p : Prop) : ℝ := if p then 1 else 0

private theorem prod_ind {I : Type*} [Fintype I] (p : I → Prop) :
    (∏ i, ind (p i)) = ind (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [ind,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind,hi]),ind,if_neg h]

private theorem prod_avg {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun z : A × B => f z.1 * g z.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  simp [Fintype.card_prod,mul_inv_rev]; ring

private theorem array_law {N n H D : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ D)
    (x : Fin n → Option (Leaf H)) :
    mean (fun u : Fin N → Leaf D => ∏ i, ind (mark v hd (u (slot hn i)) = x i)) =
      ∏ i, mass v.length (x i) := by
  let F := fun u : Fin n → Leaf D => ∏ i, ind (mark v hd (u i) = x i)
  have changeVars := mean_pullback (fun (z : Fin N → Leaf D) (i : Fin n) => z (slot hn i))
    (uniform_coordinate_fibres (slot hn) (Equiv.refl _)) F
  rw [changeVars]
  have prodlaw {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] (f : I → A → ℝ) :
      mean (fun u : I → A => ∏ i, f i (u i)) = ∏ i, mean (f i) := by
    unfold mean
    rw [← Fintype.prod_sum]; simp [Finset.prod_mul_distrib]
  dsimp only [F]
  rw [prodlaw (fun i (a : Leaf D) => ind (mark v hd a = x i))]
  exact Finset.prod_congr rfl (fun i _ => mark_law v hd (x i))

def weight {n H : ℕ} (d : ℕ) (m : Window n H) : ℝ :=
  ∏ i, mass d (m i).1 * mass d (m i).2

/-- The joint atom probability of a marked suffix of the actual full scan. -/
theorem window_law {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (m : Window n H) :
    probability (fun ω : Labels N N =>
      window hn v hd (labelPermutation (fun i => i) N ω) = m) = weight v.length m := by
  let A := Fin N → Leaf (treeDepth N)
  let f := fun u : A => ∏ i, ind (mark v hd (u (slot hn i)) = (m i).1)
  let g := fun u : A => ∏ i, ind (mark v hd (u (slot hn i)) = (m i).2)
  have eq (z : Labels N N) : ind (window hn v hd z = m) = f z.1 * g z.2 := by
    dsimp only [f,g]; rw [prod_ind,prod_ind]
    have iff : window hn v hd z = m ↔
        (∀ i, mark v hd (z.1 (slot hn i)) = (m i).1) ∧
        ∀ i, mark v hd (z.2 (slot hn i)) = (m i).2 := by
      constructor
      · intro h; exact ⟨fun i => congrArg Prod.fst (congrFun h i),fun i => congrArg Prod.snd (congrFun h i)⟩
      · rintro ⟨a,b⟩; exact funext (fun i => Prod.ext (a i) (b i))
    unfold ind; rw [iff]; split_ifs <;> simp_all
  let e := labelPermutation (fun i : Fin N => i) N
  change mean (fun ω => ind (window hn v hd (e ω) = m)) = _
  have perm : mean (fun ω => ind (window hn v hd (e ω) = m)) =
      mean (fun ω => ind (window hn v hd ω = m)) := by
    unfold mean; rw [Equiv.sum_comp e (fun ω => ind (window hn v hd ω = m))]
  rw [perm]; simp_rw [eq]
  rw [prod_avg f g,weight,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (array_law hn v hd _) (array_law hn v hd _)

theorem mean_window {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (F : Window n H → ℝ) :
    mean (fun ω => F (window hn v hd (labelPermutation (fun i => i) N ω))) =
      ∑ m, weight v.length m * F m := by
  let W := fun ω : Labels N N => window hn v hd (labelPermutation (fun i => i) N ω)
  have pt (ω : Labels N N) : F (W ω) = ∑ m, ind (W ω=m) * F m := by simp [ind,ite_mul]
  change mean (fun ω => F (W ω)) = _
  unfold mean; simp_rw [pt]; rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [← Finset.sum_mul,← mul_assoc]
  exact congrArg (· * F m) (window_law hn v hd m)

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap.RegionCoverage
open OAI.TreeEdit.FiniteProbability
open Classical
noncomputable section
private theorem avg_pi {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (f : I → A → ℝ) :
    mean (fun x : I → A => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  classical
  unfold mean
  rw [← Fintype.prod_sum]
  simp [Finset.prod_mul_distrib,Fintype.card_fun,inv_pow]

private theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun w : A × B => f w.1*g w.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp [Fintype.card_prod,mul_inv_rev]; ring

private theorem avg_one {A : Type*} [Fintype A] [Nonempty A] :
    mean (fun _ : A => (1:ℝ)) = 1 := by
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos.ne']

private theorem avg_compl {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean (fun x => 1-f x) = 1-mean f := by
  conv_rhs => lhs; rw [← avg_one (A:=A)]
  simp only [mean,Finset.sum_sub_distrib,mul_sub]

/-- A suffix misses a depth-d cylinder with the exact Bernoulli probability. -/
theorem miss_probability {N : ℕ} (b : Fin N) (w : List Bool) (hw : w.length ≤ treeDepth N) :
    probability (fun ω : Labels N N => ¬ ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList) =
    (1-(2:ℝ)⁻¹^w.length)^(N-b.val) := by
  let A := Leaf (treeDepth N)
  let miss := fun (j : Fin N) (y : A) => if b ≤ j ∧ w <+: y.toList then (0:ℝ) else 1
  let F := fun ω : Labels N N => (1:ℝ) * ∏ j, miss j (ω.2 j)
  have e : probability (fun ω : Labels N N => ¬ ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList) =
      mean (fun ω => F (posAfter (fun i => i) ω N,oldLabel (fun i => i) ω)) := by
    unfold probability; congr 1; funext ω
    by_cases h : ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList
    · obtain ⟨j,hj⟩ := h
      have z := Finset.prod_eq_zero (s:=Finset.univ) (f:=fun k => miss k (oldLabel (fun i => i) ω k))
        (Finset.mem_univ j) (by simp [miss,hj])
      simp [F,z,show ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList from ⟨j,hj⟩]
    · have no (j : Fin N) : ¬ (b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList) := fun hj => h ⟨j,hj⟩
      simp [F,miss,h,no]
  rw [e,mean_final_and_reads]
  change mean (fun ω : (Fin N → A) × (Fin N → A) => (fun _ => (1:ℝ)) ω.1 *
    (fun y => ∏ j, miss j (y j)) ω.2) = _
  rw [avg_prod (fun _ : Fin N → A => (1:ℝ)) (fun y : Fin N → A => ∏ j, miss j (y j)),avg_one,one_mul,avg_pi]
  have fac (j : Fin N) : mean (miss j) = if b ≤ j then 1-prefixMass (treeDepth N) w else 1 := by
    by_cases hj : b ≤ j
    · rw [if_pos hj]
      unfold prefixMass
      rw [← avg_compl]
      congr 1; funext x
      change miss j x = 1 - (if w <+: x.toList then (1:ℝ) else 0)
      by_cases h : w <+: x.toList <;> simp [miss,hj,h]
    · simp [miss,hj,avg_one]
  simp_rw [fac]
  rw [← Finset.prod_filter]
  simp [show Finset.univ.filter (fun j : Fin N => b ≤ j) = Finset.Ici b by ext; simp,
    Fin.card_Ici,prefixMass_exact _ _ hw]

def Covered {N : ℕ} (ω : Labels N N) (b : Fin N) (v : List Bool) (H : ℕ) : Prop :=
  ∀ x : Leaf H, ∃ j : Fin N, b ≤ j ∧ v ++ x.toList <+: (oldLabel (fun i => i) ω j).toList

theorem failure_probability {N : ℕ} (b : Fin N) (v : List Bool) (H : ℕ)
    (hd : v.length + H ≤ treeDepth N) :
    probability (fun ω : Labels N N => ¬ Covered ω b v H) ≤
      (2:ℝ)^H * (1-(2:ℝ)⁻¹^(v.length+H))^(N-b.val) := by
  let M := fun (x : Leaf H) (ω : Labels N N) => ¬ ∃ j : Fin N, b ≤ j ∧
    v ++ x.toList <+: (oldLabel (fun i => i) ω j).toList
  calc
    _ ≤ ∑ x : Leaf H, probability (M x) := by
      unfold probability mean
      rw [← Finset.mul_sum,Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro ω _
      split_ifs with h
      · obtain ⟨x,hx⟩ : ∃ x, M x ω := by simpa [Covered,M] using h
        simpa only [if_pos hx] using Finset.single_le_sum (f:=fun x : Leaf H => @ite ℝ (M x ω) (Classical.propDecidable _) 1 0)
          (fun _ _ => by positivity) (Finset.mem_univ x)
      · positivity
    _ = _ := by
      have one (x : Leaf H) : probability (M x) = (1-(2:ℝ)⁻¹^(v.length+H))^(N-b.val) := by
        simpa [M] using miss_probability b (v++x.toList) (by simpa using hd)
      simp [one,Leaf]

/-- Once the suffix covers every boundary prefix, every earlier block targeting
the region reaches at least its boundary. -/
theorem earlier_deep {N : ℕ} (ω : Labels N N) (b a : Fin N) (hab : a ≤ b)
    (v : List Bool) (H : ℕ) (hd : v.length + H ≤ treeDepth N)
    (hc : Covered ω b v H) (hv : v <+: target (fun i => i) ω N a) :
    v.length + H ≤ (target (fun i => i) ω N a).length := by
  let z := labelPermutation (fun i : Fin N => i) N ω
  rw [← scanTarget_eq] at hv ⊢
  obtain ⟨s,hs⟩ := ((prefix_scanTarget_iff z a v).mp hv).1
  have len := (z.1 a).2
  change (z.1 a).toList.length = _ at len
  have eql : v ++ s = (z.1 a).toList := hs
  rw [← eql,List.length_append] at len
  let x : Leaf H := ⟨s.take H, List.length_take_of_le (by omega)⟩
  obtain ⟨j,hj,hit⟩ := hc x
  have read : z.2 j = oldLabel (fun i => i) ω j := by
    simpa [z,j.isLt] using (labelPermutation_coords (fun i : Fin N => i) ω N).2 j
  have ext : v ++ x.toList <+: (z.1 a).toList := by
    rw [← eql]; exact ⟨s.drop H,by simp [x]⟩
  have deep := ((prefix_scanTarget_iff z a (v++x.toList)).mpr
    ⟨ext,j,hab.trans hj,read ▸ hit⟩).length_le
  simpa using deep

theorem regionF_stable (L H K n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2^L)
    (ω : Labels (2^L) (2^L)) (v : List Bool) (hd : v.length + H ≤ L)
    (hc : Covered ω ⟨2^L-n,by omega⟩ v H) :
    regionF L H K n ω v = regionF L H K (2^L) ω v := by
  have load (w : List Bool) : regionLoad L H n ω v w = regionLoad L H (2^L) ω v w := by
    unfold regionLoad
    congr 1; ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.sub_self,Nat.zero_le]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      by_contra! short
      have deep := earlier_deep ω ⟨2^L-n,by omega⟩ a (by exact short.le) v H
        (by simpa [treeDepth,Nat.clog_pow 2 L (by decide)] using hd) hc (h.1.symm ▸ h.2.1)
      rw [h.1] at deep; exact (Nat.not_lt_of_ge deep) h.2.2
  simp only [regionF,load]

/-- The finite suffix loses at most the cap times the boundary-cover failure
probability, for the actual full-scan labels. -/
theorem extension_loss (L H K n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2^L)
    (v : List Bool) (hd : v.length + H ≤ L)
    (f : Labels (2^L) (2^L) → ℝ) (cap : ∀ ω, f ω ≤ K)
    (agree : ∀ ω, Covered ω ⟨2^L-n,by omega⟩ v H → f ω ≤ regionF L H K n ω v) :
    mean f - mean (fun ω => regionF L H K n ω v) ≤
      K * 2^H * Real.exp (-((n : ℝ) * (2:ℝ)⁻¹^v.length / 2^H)) := by
  let b : Fin (2^L) := ⟨2^L-n,by omega⟩
  let p := (2:ℝ)⁻¹^(v.length+H)
  let bad := fun ω : Labels (2^L) (2^L) => ¬ Covered ω b v H
  have one (ω : Labels (2^L) (2^L)) :
      f ω - regionF L H K n ω v ≤ (K:ℝ)*(@ite ℝ (bad ω) (Classical.propDecidable _) 1 0) := by
    by_cases h : Covered ω b v H
    · simpa [bad,h] using sub_nonpos.mpr (agree ω h)
    · have nn : 0 ≤ regionF L H K n ω v := by
        unfold regionF; apply le_min (by positivity)
        cases H <;> simp [overflowAux]
      have ub := cap ω
      simp [bad,h]; linarith
  have expect : mean f - mean (fun ω => regionF L H K n ω v) ≤
      K * probability bad := by
    unfold probability mean
    rw [← mul_sub,← Finset.sum_sub_distrib,mul_left_comm]
    conv_rhs => rhs; rw [Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => one ω)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have fail := failure_probability b v H (by simpa [treeDepth,Nat.clog_pow 2 L (by decide)] using hd)
  have count : 2^L-b.val=n := by dsimp [b]; omega
  change probability bad ≤ 2^H*(1-p)^(2^L-b.val) at fail
  rw [count] at fail
  have p1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have base : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have bound := pow_le_pow_left₀ (sub_nonneg.mpr p1) base n
  rw [← Real.exp_nat_mul] at bound
  have scale : (n:ℝ)*(-p) = -((n:ℝ)*(2:ℝ)⁻¹^v.length/2^H) := by
    simp [p,pow_add,inv_pow,div_eq_mul_inv,mul_assoc]
  rw [scale] at bound
  rw [mul_assoc]
  exact expect.trans (mul_le_mul_of_nonneg_left
    (fail.trans (mul_le_mul_of_nonneg_left bound (by positivity))) (by positivity))


/-- The finite suffix loses at most the cap times the boundary-cover failure
probability, for the actual full-scan labels. -/
theorem truncation_loss (L H K n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2^L)
    (v : List Bool) (hd : v.length + H ≤ L) :
    mean (fun ω => regionF L H K (2^L) ω v) - mean (fun ω => regionF L H K n ω v) ≤
      K * 2^H * Real.exp (-((n : ℝ) * (2:ℝ)⁻¹^v.length / 2^H)) := by
  apply extension_loss L H K n hn hnN v hd
  · intro ω; exact min_le_left _ _
  · intro ω h; rw [regionF_stable L H K n hn hnN ω v hd h]


end
end PathORAMCap.RegionCoverage
end


section
set_option autoImplicit false
namespace PathORAMCap.ArrivalOverlap
open ProbabilityTheory

/-- Common mass on no arrivals and on one arrival of either kind.
The two count pairs are respectively independent Bernoulli(q) and Poisson(q). -/
noncomputable def simpleMass (q : NNReal) : ℝ :=
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  min ((1-(q:ℝ))^2) (p₀*p₀) + 2*min ((q:ℝ)*(1-q)) (p₁*p₀)

theorem simpleMass_bounds (q : NNReal) (hq : (q:ℝ) ≤ 1) :
    0 ≤ simpleMass q ∧ simpleMass q ≤ 1 ∧ 1-3*(q:ℝ)^2 ≤ simpleMass q := by
  let x : ℝ := q
  have x0 : 0 ≤ x := q.property
  have x1 : x ≤ 1 := hq
  have e : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have zz := mul_self_le_mul_self (sub_nonneg.mpr x1) e
  have ee : 1-2*x ≤ Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; linarith [Real.add_one_le_exp (-x + -x)]
  have ss : x*(1-2*x) ≤ Real.exp (-x)*x*Real.exp (-x) := by
    nlinarith [mul_le_mul_of_nonneg_left ee x0]
  have a : x*(1-2*x) ≤ x*(1-x) := by nlinarith [sq_nonneg x]
  unfold simpleMass
  simp only [poissonMeasure_real_singleton,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,pow_zero,pow_one,mul_one,div_one]
  change 0 ≤ min ((1-x)^2) _ + 2*min (x*(1-x)) _ ∧
    min ((1-x)^2) _ + 2*min (x*(1-x)) _ ≤ 1 ∧
    1-3*x^2 ≤ min ((1-x)^2) _ + 2*min (x*(1-x)) _
  rw [min_eq_left (by simpa [pow_two] using zz)]
  have lo := le_min a ss
  have hi := min_le_left (x*(1-x)) (Real.exp (-x)*x*Real.exp (-x))
  have nn : 0 ≤ min (x*(1-x)) (Real.exp (-x)*x*Real.exp (-x)) :=
    le_min (mul_nonneg x0 (sub_nonneg.mpr x1)) (by positivity)
  exact ⟨by positivity, by nlinarith [sq_nonneg x], by nlinarith⟩

/-- Product of the common subprobabilities on n independent slots.
Its missing mass accounts for all simultaneous and multiple arrivals. -/
theorem window_deficit (q : NNReal) (hq : (q:ℝ) ≤ 1) (n : ℕ) :
    1 - simpleMass q ^ n ≤ 3*(n:ℝ)*(q:ℝ)^2 := by
  obtain ⟨h0,h1,hl⟩ := simpleMass_bounds q hq
  induction n with
  | zero => simp
  | succ n ih =>
    have hpower := pow_le_one₀ h0 h1 (n:=n)
    have inc := mul_le_mul_of_nonneg_right hpower (sub_nonneg.mpr h1)
    rw [pow_succ,Nat.cast_succ]
    nlinarith

end PathORAMCap.ArrivalOverlap
end


section
set_option autoImplicit false
open OAI.TreeEdit.FiniteProbability
namespace PathORAMCap
open RegionCoverage ArrivalOverlap

/-- A region score on the real scan can dominate the ideal score up to
the discarded arrival mass. It only has to agree with the scan on coverage. -/
theorem lemma_5_4_of_marked_comparison (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d)
    (score : Labels (2^L) (2^L) → ℝ) (cap : ∀ ω, score ω ≤ K)
    (agree : ∀ ω, Covered ω ⟨2^L-n,by omega⟩ v.toList H →
      score ω ≤ regionF L H K n ω v.toList)
    (model : (QCapMean 3 H K).toReal ≤ mean score +
      K * (1-simpleMass ((2:NNReal)⁻¹^d)^n)) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  have cover := extension_loss L H K n hn1 hn2 v.toList (by simpa using hd) score cap agree
  simp only [List.Vector.toList_length] at cover
  have arr := window_deficit ((2:NNReal)⁻¹^d) (by
    push_cast; exact pow_le_one₀ (by norm_num) (by norm_num)) n
  push_cast at arr
  have loss := mul_le_mul_of_nonneg_left arr (Nat.cast_nonneg K (α:=ℝ))
  nlinarith

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open OAI.TreeEdit.FiniteProbability
open RegionCoverage ArrivalOverlap Classical
noncomputable section

theorem region_score_mean (L H K n : ℕ) (hn : n ≤ 2^L) (v : List Bool)
    (hd : v.length+H ≤ L) :
    mean (fun ω => regionF L H K n ω v) =
      ∑ m : Window n H, weight v.length m * score K m := by
  have depth : treeDepth (2^L) = L := by simp [treeDepth,Nat.clog_pow 2 L (by decide)]
  have h : v.length+H ≤ treeDepth (2^L) := by rwa [depth]
  simp_rw [region_score L H K n hn v h]
  exact mean_window hn v h (score K)

def covers {n H : ℕ} (m : Window n H) : Prop :=
  ∀ x : Leaf H, ∃ i, (m i).2 = some x

def envelope {n H : ℕ} (K : ℕ) (m : Window n H) : ℝ :=
  if covers m then score K m else K

private theorem covers_of_covered {N n H : ℕ} (hn : n ≤ N) (npos : 1 ≤ n) (v : List Bool)
    (hd : v.length+H ≤ treeDepth N) (ω : Labels N N)
    (hc : Covered ω ⟨N-n,by omega⟩ v H) :
    covers (window hn v hd (labelPermutation (fun i => i) N ω)) := by
  intro x; obtain ⟨j,hj,hit⟩ := hc x
  change N-n ≤ j.val at hj
  let i : Fin n := ⟨j.val-(N-n),by have := j.isLt; omega⟩
  have eq : slot hn i = j := Fin.ext (by change N-n+(j.val-(N-n))=j.val; omega)
  refine ⟨i, (mark_some v hd _ x).mpr ?_⟩
  rw [eq,(labelPermutation_coords (fun i : Fin N => i) ω N).2,if_pos j.isLt]
  exact hit

/-- The outstanding ideal-law estimate involves only a finite marked window.
Its inputs are independent of the ambient tree and of the chosen region. -/
theorem lemma_5_4_of_window (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ L) (v : Leaf d)
    (ideal : (QCapMean 3 H K).toReal ≤
      (∑ m : Window n H, weight d m * envelope K m) + K*(1-simpleMass ((2:NNReal)⁻¹^d)^n)) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  have h : v.toList.length+H ≤ treeDepth (2^L) := by
    simpa [treeDepth,Nat.clog_pow 2 L (by decide)] using hd
  let W := fun ω : Labels (2^L) (2^L) =>
    window hn2 v.toList h (labelPermutation (fun i => i) (2^L) ω)
  apply lemma_5_4_of_marked_comparison L H K d n hH hK hd hn1 hn2 v (fun ω => envelope K (W ω))
  · intro ω; unfold envelope; split
    · exact min_le_left _ _
    · exact le_rfl
  · intro ω hc
    have c : covers (W ω) := covers_of_covered hn2 hn1 v.toList h ω hc
    rw [envelope,if_pos c,region_score L H K n hn2 v.toList h ω]
  · simpa only [W,mean_window,List.Vector.toList_length] using ideal

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open ArrivalOverlap ProbabilityTheory MeasureTheory Classical
noncomputable section

/-- Probability shared on simple slots, including the uniform boundary location. -/
def commonSlot {H : ℕ} (d : ℕ) (s : Option (Leaf H) × Option (Leaf H)) : ℝ :=
  let q : NNReal := 2⁻¹^d
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  match s with
  | (none,none) => min ((1-(q:ℝ))^2) (p₀*p₀)
  | (some _,none) | (none,some _) => min ((q:ℝ)*(1-q)) (p₁*p₀) / 2^H
  | (some _,some _) => 0

theorem commonSlot_le {H : ℕ} (d : ℕ) (s : Option (Leaf H) × Option (Leaf H)) :
    0 ≤ commonSlot d s ∧ commonSlot d s ≤ mass d s.1 * mass d s.2 := by
  let q : NNReal := 2⁻¹^d
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  have q1 : (q:ℝ) ≤ 1 := by dsimp [q]; push_cast; exact pow_le_one₀ (by norm_num) (by norm_num)
  have q0 := q.property
  have a0 := sub_nonneg.mpr q1
  have u0 : 0 ≤ p₀ := measureReal_nonneg
  have u1 : 0 ≤ p₁ := measureReal_nonneg
  have hmin : 0 ≤ min ((q:ℝ)*(1-q)) (p₁*p₀) := le_min (mul_nonneg q0 a0) (mul_nonneg u1 u0)
  have upper := div_le_div_of_nonneg_right (min_le_left ((q:ℝ)*(1-q)) (p₁*p₀))
    (show 0 ≤ (2:ℝ)^H by positivity)
  have cast : (q:ℝ) = (2:ℝ)⁻¹^d := by simp [q]
  have loc : (2:ℝ)⁻¹^(d+H) = (q:ℝ) / 2^H := by simp [cast,pow_add,div_eq_mul_inv]
  rcases s with ⟨a,b⟩; cases a <;> cases b
  · change 0 ≤ min _ (p₀*p₀) ∧ min ((1-(q:ℝ))^2) _ ≤ _
    simp only [mass,← cast]
    exact ⟨le_min (sq_nonneg _) (mul_nonneg u0 u0),(min_le_left _ _).trans_eq (pow_two _)⟩
  · change 0 ≤ min _ (p₁*p₀) / 2^H ∧ min ((q:ℝ)*(1-q)) _ / 2^H ≤ _
    simp only [mass,loc,← cast]; exact ⟨by positivity,upper.trans_eq (by ring)⟩
  · change 0 ≤ min _ (p₁*p₀) / 2^H ∧ min ((q:ℝ)*(1-q)) _ / 2^H ≤ _
    simp only [mass,loc,← cast]; exact ⟨by positivity,upper.trans_eq (by ring)⟩
  · change 0 ≤ (0:ℝ) ∧ 0 ≤ _; simp [mass]

theorem commonSlot_sum (d H : ℕ) :
    (∑ s : Option (Leaf H) × Option (Leaf H), commonSlot d s) = simpleMass ((2:NNReal)⁻¹^d) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_option,commonSlot,simpleMass,Leaf]
  <;> field_simp <;> ring

def commonWeight {H n : ℕ} (d : ℕ) (m : Window n H) : ℝ := ∏ i, commonSlot d (m i)

theorem commonWeight_sum (d H n : ℕ) :
    (∑ m : Window n H, commonWeight d m) = simpleMass ((2:NNReal)⁻¹^d)^n := by
  unfold commonWeight
  rw [← Fintype.prod_sum]
  simp [commonSlot_sum]

theorem commonWeight_le {H n : ℕ} (d : ℕ) (m : Window n H) : commonWeight d m ≤ weight d m :=
  Finset.prod_le_prod (fun i _ => (commonSlot_le d (m i)).1) (fun i _ => (commonSlot_le d (m i)).2)

/-- Poisson slot mass restricted to empty slots or a single uniformly marked arrival. -/
def poissonSimple {H : ℕ} (d : ℕ) (s : Option (Leaf H) × Option (Leaf H)) : ℝ :=
  let q : NNReal := 2⁻¹^d
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  match s with
  | (none,none) => p₀*p₀
  | (some _,none) | (none,some _) => p₁*p₀ / 2^H
  | (some _,some _) => 0

theorem commonWeight_le_poisson {H n : ℕ} (d : ℕ) (m : Window n H) :
    commonWeight d m ≤ ∏ i, poissonSimple d (m i) := by
  apply Finset.prod_le_prod (fun i _ => (commonSlot_le d (m i)).1)
  intro i _
  rcases m i with ⟨a,b⟩; cases a <;> cases b
  · exact min_le_right _ _
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  · exact le_rfl

/-- It suffices to see the unused capacity on the common marked histories
inside the ideal model. The ideal histories outside that part may all score K. -/
theorem lemma_5_4_of_common_deficit (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hd : d + H ≤ L) (hn1 : 1 ≤ n) (hn2 : n ≤ 2^L) (v : Leaf d)
    (ideal : (∑ m : Window n H, commonWeight d m * (K - envelope K m)) ≤
      (K:ℝ) - (QCapMean 3 H K).toReal) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      OAI.TreeEdit.FiniteProbability.mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  apply lemma_5_4_of_window L H K d n hH hK hd hn1 hn2 v
  have nn (m : Window n H) : 0 ≤ envelope K m := by
    unfold envelope; split
    · apply le_min (by positivity)
      cases H <;> simp [overflowAux]
    · positivity
  have cmp := Finset.sum_le_sum (s:=Finset.univ) (fun (m : Window n H) _ =>
    mul_le_mul_of_nonneg_right (commonWeight_le d m) (nn m))
  simp_rw [mul_sub] at ideal
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,commonWeight_sum] at ideal
  linarith


end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
open Boundary ArrivalOverlap Classical
noncomputable section

def capped (p : PMF ℕ) (K : ℕ) : ℝ≥0∞ := ∑' k, p k * (min K k : ℕ)
def deficit (p : PMF ℕ) (K : ℕ) : ℝ := K - (capped p K).toReal

private theorem capped_le (p : PMF ℕ) (K : ℕ) : capped p K ≤ K := by
  calc
    _ ≤ ∑' k, p k * (K:ℝ≥0∞) := ENNReal.tsum_le_tsum (fun k => by
      apply mul_le_mul_of_nonneg_left _ zero_le; exact_mod_cast min_le_left K k)
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem deficit_nonneg (p : PMF ℕ) (K : ℕ) : 0 ≤ deficit p K := by
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top K) (capped_le p K)
  simpa [deficit] using sub_nonneg.mpr this

theorem deficit_pure (a K : ℕ) : deficit (PMF.pure a) K = K-(min K a : ℕ) := by
  simp [deficit,capped,PMF.pure_apply,ite_mul]

theorem split_deficit {p a b : PMF ℕ} (e : Split p a b) (K : ℕ) :
    deficit a K + deficit b K = 2*deficit p K := by
  have c : capped p K = half * capped a K + half * capped b K := by
    unfold Split at e; simp only [capped,e,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  have fin (s : PMF ℕ) : capped s K ≠ ⊤ := ne_top_of_le_ne_top (by simp) (capped_le s K)
  unfold deficit; rw [c,ENNReal.toReal_add (ENNReal.mul_ne_top (by simp [half]) (fin a))
    (ENNReal.mul_ne_top (by simp [half]) (fin b))]
  simp [half,ENNReal.toReal_mul]; ring

abbrev Slot (h : ℕ) := Option (Leaf h) × Option (Leaf h)
def step {h : ℕ} (s : Tree h) (u : Slot h) : Tree h :=
  let s' := u.2.elim s (readPath s)
  u.1.elim s' (assignPath s')

def run {h : ℕ} (s : Tree h) : {n : ℕ} → Window n h → Tree h
  | 0,_ => s
  | _+1,m => step (run s (fun i => m i.succ)) (m 0)

theorem slot_bound (d Z K : ℕ) {h : ℕ} (s : Tree h) :
    (∑ u : Slot h, commonSlot d u * deficit (law Z (step s u)) K) ≤ deficit (law Z s) K := by
  let f := fun t : Tree h => deficit (law Z t) K
  let q : NNReal := 2⁻¹^d
  let z := (ProbabilityTheory.poissonMeasure q).real {0}
  let o := (ProbabilityTheory.poissonMeasure q).real {1}
  let A := min ((1-(q:ℝ))^2) (z*z)
  let B := min ((q:ℝ)*(1-q)) (o*z) / 2^h
  have e (x : Leaf h) : f (assignPath s x) + f (readPath s x) = 2*f s :=
    split_deficit (fair_step Z s x) K
  have total : A + ∑ _x : Leaf h, (B+B) = simpleMass q := by
    rw [← commonSlot_sum d h,Fintype.sum_prod_type]
    simp [Fintype.sum_option,commonSlot,A,B,q,z,o,Leaf] <;> ring
  have lim := (simpleMass_bounds q (by dsimp [q]; push_cast; exact pow_le_one₀ (by norm_num) (by norm_num))).2.1
  have eq : (∑ u : Slot h, commonSlot d u * f (step s u)) =
      (A + ∑ _x : Leaf h, (B+B)) * f s := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_option,commonSlot,step,Option.elim,zero_mul,Finset.sum_const_zero,add_zero]
    change A*f s + (∑ x, B*f (readPath s x)) + (∑ x, B*f (assignPath s x)) = _
    rw [add_assoc,← Finset.sum_add_distrib,add_mul,Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [← mul_add,add_comm (f (readPath s x)),e x]; ring
  exact eq.le.trans (by rw [total]; simpa using mul_le_mul_of_nonneg_right lim (deficit_nonneg (law Z s) K))

theorem window_bound (d Z K : ℕ) {h : ℕ} (s : Tree h) (n : ℕ) :
    (∑ m : Window n h, commonWeight d m * deficit (law Z (run s m)) K) ≤ deficit (law Z s) K := by
  induction n with
  | zero => simp [commonWeight,run]
  | succ n ih =>
    let F := fun m : Window (n+1) h => commonWeight d m * deficit (law Z (run s m)) K
    change ∑ m, F m ≤ _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Slot h)) F,Fintype.sum_prod_type,Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum (fun (m : Window n h) _ => ?_)) ih
    have eq (u : Slot h) : F (Fin.cons u m) =
        commonWeight d m * (commonSlot d u * deficit (law Z (step (run s m) u)) K) := by
      dsimp only [F,commonWeight,run]
      rw [Fin.prod_univ_succ]; simp [mul_left_comm,mul_assoc]
    change (∑ u : Slot h, F (Fin.cons u m)) ≤ _
    simp_rw [eq]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (slot_bound d Z K _) (Finset.prod_nonneg (fun i _ => (commonSlot_le d (m i)).1))

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
open Boundary Classical
noncomputable section

private theorem empty_visit (h : ℕ) (t : List Bool) : visited (empty h) t=false := by
  induction h generalizing t with
  | zero => cases t <;> rfl
  | succ h ih => cases t <;> simp [visited,empty,ih,seen,seen_empty]

private theorem empty_tally (h : ℕ) (t : List Bool) : tally (empty h) t=0 := by
  induction h generalizing t with
  | zero => cases t <;> rfl
  | succ h ih => cases t <;> simp [tally,empty,ih]

def preRead {h : ℕ} (s : Tree h) (r : Option (Leaf h)) := r.elim s (readPath s)

private theorem visit_pre {h : ℕ} (s : Tree h) (r : Option (Leaf h)) (t : List Bool) :
    visited (preRead s r) t ↔ hits r t ∨ visited s t := by
  cases r <;> simp [preRead,hits,visited_read,or_comm]

private theorem visit_step {h : ℕ} (s : Tree h) (u : Slot h) (t : List Bool) :
    visited (step s u) t ↔ hits u.2 t ∨ visited s t := by
  rcases u with ⟨a,r⟩; cases a <;> simpa only [step,preRead,Option.elim,visited_assign] using visit_pre s r t

theorem visits {h n : ℕ} (m : Window n h) (t : List Bool) :
    visited (run (empty h) m) t ↔ ∃ i, hits (m i).2 t := by
  induction n with
  | zero => simp [run,empty_visit]
  | succ n ih => rw [run,visit_step,ih,Fin.exists_fin_succ]

private theorem stop_succ {h n : ℕ} (m : Window (n+1) h) (i : Fin n) (t : List Bool) :
    stops m i.succ t ↔ stops (fun j => m j.succ) i t := by
  have reach (u : List Bool) : reaches m i.succ u ↔ reaches (fun j => m j.succ) i u := by
    unfold reaches; rw [Fin.exists_fin_succ]; simp
  simp only [stops,reach]

private theorem head_tally {h n : ℕ} (m : Window (n+1) h) (t : List Bool) (ht : t.length<h) :
    tally (run (empty h) m) t = tally (run (empty h) (fun i => m i.succ)) t +
      (if stops m 0 t then 1 else 0) := by
  let s := run (empty h) (fun i => m i.succ)
  let p := preRead s (m 0).2
  have pre (u : List Bool) : visited p u ↔ ∃ j : Fin (n+1), hits (m j).2 u := by
    rw [Fin.exists_fin_succ,← visits,← visit_pre]
  have samecount : tally p t = tally s t := by
    dsimp [p,preRead]; cases (m 0).2 <;> simp [Option.elim,tally_read]
  have reach (u) : reaches m 0 u ↔ hits (m 0).1 u ∧ visited p u := by
    simp [reaches,pre]
  change tally ((m 0).1.elim p (assignPath p)) t = tally s t + _
  cases a : (m 0).1 with
  | none =>
    have no : ¬stops m 0 t := fun e => by simpa [a,hits] using ((reach t).mp e.1).1
    simpa [no] using samecount
  | some x =>
    have eq : stops m 0 t ↔ endsAt p x t := by simp [stops,endsAt,reach,a,hits]
    simp [Option.elim,tally_assign p x t ht,samecount,eq]

theorem counts {h n : ℕ} (m : Window n h) (t : List Bool) (ht : t.length<h) :
    tally (run (empty h) m) t = (Finset.univ.filter (fun i => stops m i t)).card := by
  induction n with
  | zero => simp [run,empty_tally]
  | succ n ih =>
    rw [head_tally m t ht,ih]
    simp only [Finset.card_filter,Fin.sum_univ_succ,stop_succ,add_comm]

def full {h : ℕ} (s : Tree h) : Prop := ∀ x : Leaf h, visited s x.toList

private theorem full_seen {h : ℕ} (s : Tree h) (f : full s) : seen s=true := by
  induction s with
  | leaf b => simpa [visited,seen] using f List.Vector.nil
  | @node h a l r il ir =>
    have fl : full l := fun x => by simpa [visited] using f (List.Vector.cons false x)
    simp [seen,il fl]

def packed (Z : ℕ) {h : ℕ} : Tree h → ℕ
  | .leaf _ => 0
  | .node a l r => a + packed Z l + packed Z r - Z

private theorem law_full (Z : ℕ) {h : ℕ} (s : Tree h) (f : full s) :
    law Z s = PMF.pure (packed Z s) := by
  induction s with
  | leaf => rfl
  | node a l r il ir =>
    have fl : full l := fun x => by simpa [visited] using f (List.Vector.cons false x)
    have fr : full r := fun x => by simpa [visited] using f (List.Vector.cons true x)
    simp [law,packed,full_seen l fl,full_seen r fr,loadLaw,pack,il fl,ir fr,PMF.pure_bind]

private theorem pack_eq (Z : ℕ) {h : ℕ} (s : Tree h) (v : List Bool) (A : List Bool → ℝ)
    (eq : ∀ t : List Bool, t.length<h → (tally s t:ℝ)=A (v++t)) :
    (packed Z s : ℝ) = overflowAux Z h A v := by
  induction s generalizing v with
  | leaf => simp [packed,overflowAux]
  | @node h a l r il ir =>
    have root : (a:ℝ)=A v := by simpa [tally] using eq [] (by simp)
    have left := il (v++[false]) (fun t ht => by simpa [tally,List.append_assoc] using eq (false::t) (by simp; omega))
    have right := ir (v++[true]) (fun t ht => by simpa [tally,List.append_assoc] using eq (true::t) (by simp; omega))
    simp only [packed,overflowAux]
    by_cases hz : Z ≤ a+packed Z l+packed Z r
    · rw [Nat.cast_sub hz]; push_cast
      rw [← root,← left,← right,max_eq_left]; exact sub_nonneg.mpr (by exact_mod_cast hz)
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,← root,← left,← right,max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hz))

theorem covered_law {h n : ℕ} (m : Window n h) (f : covers m) (K : ℕ) :
    deficit (law 3 (run (empty h) m)) K = K - score K m := by
  let s := run (empty h) m
  have fullS : full s := by
    intro x; obtain ⟨i,hit⟩ := f x
    exact (visits m x.toList).mpr ⟨i,x,hit,by simp⟩
  have packed_eq := pack_eq 3 s [] (fun t => ((Finset.univ.filter fun i => stops m i t).card:ℝ))
    (fun t ht => by simpa [s] using congrArg (fun z : ℕ => (z:ℝ)) (counts m t ht))
  norm_num only [Nat.cast_ofNat] at packed_eq
  change deficit (law 3 s) K = _
  rw [law_full _ _ fullS,deficit_pure,score,Nat.cast_min,← packed_eq]

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap
open Boundary Exposure OAI.TreeEdit.FiniteProbability
/-- Local comparison by revealing the geometric residuals during the reversed scan. -/
theorem regional_comparison (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  apply lemma_5_4_of_common_deficit L H K d n hH hK hd hn1 hn2 v
  have point (m : Window n H) : (K:ℝ)-envelope K m ≤ deficit (law 3 (run (empty H) m)) K := by
    by_cases c : covers m
    · rw [envelope,if_pos c,covered_law m c]
    · simpa [envelope,c] using deficit_nonneg (law 3 (run (empty H) m)) K
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun m _ => mul_le_mul_of_nonneg_left (point m)
    (Finset.prod_nonneg (s:=Finset.univ) (fun i _ => (commonSlot_le d (m i)).1)))
  have bound := window_bound d 3 K (empty H) n
  rw [empty_law] at bound
  exact le.trans bound
end PathORAMCap
end


section
set_option autoImplicit false
set_option linter.deprecated false
open scoped ENNReal BigOperators
namespace PathORAMCap
namespace FiniteSurplus

private def val (a : Array ℕ) (i : ℕ) := a[i]?.getD 0
private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n
private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) :
    accum f n = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [accum,Finset.sum_range_succ, *]

private abbrev D : ℕ := 1099511627776
private noncomputable def weight (k : ℕ) := ENNReal.ofReal ((k:ℝ)/D)
private def Lower (a : Array ℕ) (p : PMF ℕ) := ∀ i, weight (val a i) ≤ p i

private def allChecks (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
private theorem checked {n : ℕ} {f : ℕ → Bool} (h : allChecks n f=true) {k : ℕ} (hk : k<n) :
    f k=true := by simpa [allChecks,List.all_eq_true] using (show f k = true from
      List.all_eq_true.mp h k (List.mem_range.mpr hk))

private theorem lower_of_entries {a : Array ℕ} {p : PMF ℕ}
    (h : ∀ k<a.size, weight (val a k) ≤ p k) : Lower a p := by
  intro k; by_cases hk : k<a.size
  · exact h k hk
  · simp [val,Array.getElem?_eq_none (by omega : a.size ≤ k),weight]

private noncomputable def addLaw (p q : PMF ℕ) :=
  p.bind fun a => q.bind fun b => PMF.pure (a+b)

private theorem addLaw_lower (p q : PMF ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p i*q (k-i) ≤ addLaw p q k := by
  unfold addLaw
  rw [PMF.bind_apply]
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (k+1)))
  apply Finset.sum_le_sum; intro i hi
  have h : i ≤ k := by simpa using hi
  apply mul_le_mul_of_nonneg_left _ (zero_le); rw [PMF.bind_apply]
  apply le_trans _ (ENNReal.le_tsum (k-i))
  simp [PMF.pure_apply,show i+(k-i)=k by omega]

private def convOK (a b c : Array ℕ) := allChecks c.size fun k =>
  decide (val c k * D ≤ accum (fun i => val a i * val b (k-i)) (k+1))

private theorem conv_lower (a b c : Array ℕ) (p q : PMF ℕ) (ha : Lower a p) (hb : Lower b q)
    (hc : convOK a b c=true) : Lower c (addLaw p q) := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  rw [accum_eq] at h
  apply le_trans _ (addLaw_lower p q k)
  calc
    weight (val c k) ≤ ∑ i ∈ Finset.range (k+1), weight (val a i)*weight (val b (k-i)) := by
      have prod (i : ℕ) : weight (val a i)*weight (val b (k-i)) =
          ENNReal.ofReal (((val a i:ℝ)/D)*((val b (k-i):ℝ)/D)) := by
        unfold weight; rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (val a i:ℝ)/D)]
      simp_rw [prod]
      unfold weight
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have eq (i : ℕ) : ((val a i:ℝ)/D)*((val b (k-i):ℝ)/D) =
          ((val a i:ℝ)*(val b (k-i):ℝ))/(D*D) := by ring
      simp_rw [eq]; rw [← Finset.sum_div]
      have bound : (val c k : ℝ)*D ≤ ∑ i ∈ Finset.range (k+1), (val a i:ℝ)*(val b (k-i):ℝ) := by exact_mod_cast h
      norm_num at bound ⊢; linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hb _) (zero_le) (zero_le)

private theorem next_law (Z h : ℕ) : QLaw Z (h+1) =
    (addLaw geomHalf (addLaw (QLaw Z h) (QLaw Z h))).map (fun n => n-Z) := by
  simp [QLaw,addLaw,PMF.map_bind,PMF.bind_bind,Nat.add_assoc,PMF.pure_map]

private def cutOK (a b : Array ℕ) (Z : ℕ) := allChecks b.size fun k =>
  decide (val b k ≤ if k=0 then accum (val a) (Z+1) else val a (k+Z))

private theorem cut_lower (a b : Array ℕ) (p : PMF ℕ) (Z : ℕ) (ha : Lower a p)
    (hc : cutOK a b Z=true) : Lower b (p.map (fun i => i-Z)) := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  change weight (val b k) ≤ (p.bind fun i => PMF.pure (i-Z)) k
  rw [PMF.bind_apply]
  cases k with
  | zero =>
    simp only [if_pos rfl,accum_eq] at h
    apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (Z+1)))
    calc
      weight (val b 0) ≤ ∑ i ∈ Finset.range (Z+1), weight (val a i) := by
        simp_rw [weight]; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_div]
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast h
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro i hi
        have hh : i-Z=0 := by simp at hi; omega
        simpa [PMF.pure_apply,hh] using ha i
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false] at h
    apply le_trans _ (ENNReal.le_tsum (k+1+Z))
    simp only [Nat.add_sub_cancel,PMF.pure_apply_self,mul_one]
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))).trans (ha _)


private def geomOK (a : Array ℕ) := allChecks a.size fun k => decide (val a k*2^(k+1)≤D)

private theorem geom_lower (a : Array ℕ) (hc : geomOK a=true) : Lower a geomHalf := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ k)
  apply ENNReal.ofReal_le_ofReal
  have hr : (val a k:ℝ)*2^(k+1) ≤ D := by exact_mod_cast h
  have e : ProbabilityTheory.geometricPMFReal (1/2) k = 1/(2:ℝ)^(k+1) := by
    simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]
  rw [e,div_le_div_iff₀ (by norm_num : (0:ℝ)<D) (by positivity)]
  simpa using hr

private theorem capped_lower (a : Array ℕ) (h : ℕ) (ok : Lower a (QLaw 3 h))
    (check : 11*D < 2*accum (fun k => val a k * min 32 k) a.size) :
    ENNReal.ofReal (11/2) < QCapMean 3 h 32 := by
  unfold QCapMean
  apply lt_of_lt_of_le _ (ENNReal.sum_le_tsum (Finset.range a.size))
  calc
    ENNReal.ofReal (11/2) < ∑ i ∈ Finset.range a.size, ENNReal.ofReal ((val a i:ℝ)*(min 32 i:ℕ)/D) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_div]
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0:ℝ)≤11/2)).mpr
      rw [lt_div_iff₀ (by norm_num : (0:ℝ)<D)]
      rw [accum_eq] at check
      have h' : (11:ℝ)*D < 2* ∑ i ∈ Finset.range a.size, (val a i:ℝ)*(min 32 i:ℕ) := by exact_mod_cast check
      rw [mul_comm (11/2:ℝ),← mul_div_assoc]
      apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      simpa only [mul_comm] using h'
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro i _
      rw [mul_div_right_comm,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_right (ok i) (zero_le)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def geom : Array ℕ := #[
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296,
  2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216,
  8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536,
  32768, 16384, 8192, 4096, 2048, 1024, 512, 256,
  128, 64, 32, 16, 8, 4, 2, 1
]

private theorem geomCheck : geomOK geom=true := by decide +kernel

private def p0 : Array ℕ := #[
  1099511627776
]

private theorem p0_ok : Lower p0 (QLaw 3 0) := by
  apply lower_of_entries; intro i hi
  have hi0 : i<1 := hi
  obtain rfl : i=0 := by omega
  norm_num [weight,val,p0,QLaw,PMF.pure_apply]

private def c0 : Array ℕ := #[
  1099511627776, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0
]

private def t0 : Array ℕ := #[
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296,
  2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216,
  8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536,
  32768, 16384, 8192, 4096, 2048, 1024, 512, 256,
  128, 64, 32, 16, 8, 4, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0
]

private def p1 : Array ℕ := #[
  1030792151040, 34359738368, 17179869184, 8589934592, 4294967296, 2147483648, 1073741824, 536870912,
  268435456, 134217728, 67108864, 33554432, 16777216, 8388608, 4194304, 2097152,
  1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192,
  4096, 2048, 1024, 512, 256, 128, 64, 32,
  16, 8, 4, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc0 : convOK p0 p0 c0=true := by decide +kernel

private theorem tc0 : convOK geom c0 t0=true := by decide +kernel

private theorem pc0 : cutOK t0 p1 3=true := by decide +kernel

private theorem p1_ok : Lower p1 (QLaw 3 1) := by
  rw [show 1= 0+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc0
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p0_ok p0_ok cc0) tc0

private def c1 : Array ℕ := #[
  966367641600, 64424509440, 33285996544, 17179869184, 8858370048, 4563402752, 2348810240, 1207959552,
  620756992, 318767104, 163577856, 83886080, 42991616, 22020096, 11272192, 5767168,
  2949120, 1507328, 770048, 393216, 200704, 102400, 52224, 26624,
  13568, 6912, 3520, 1792, 912, 464, 236, 120,
  61, 31, 15, 8, 4, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0
]

private def t1 : Array ℕ := #[
  483183820800, 273804165120, 153545080832, 85362475008, 47110422528, 25836912640, 14092861440, 7650410496,
  4135583744, 2227175424, 1195376640, 639631360, 341311488, 181665792, 96468992, 51118080,
  27033600, 14270464, 7520256, 3956736, 2078720, 1090560, 571392, 299008,
  156288, 81600, 42560, 22176, 11544, 6004, 3120, 1620,
  840, 435, 225, 116, 60, 30, 15, 7,
  3, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0
]

private def p2 : Array ℕ := #[
  995895541760, 47110422528, 25836912640, 14092861440, 7650410496, 4135583744, 2227175424, 1195376640,
  639631360, 341311488, 181665792, 96468992, 51118080, 27033600, 14270464, 7520256,
  3956736, 2078720, 1090560, 571392, 299008, 156288, 81600, 42560,
  22176, 11544, 6004, 3120, 1620, 840, 435, 225,
  116, 60, 30, 15, 7, 3, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc1 : convOK p1 p1 c1=true := by decide +kernel

private theorem tc1 : convOK geom c1 t1=true := by decide +kernel

private theorem pc1 : cutOK t1 p2 3=true := by decide +kernel

private theorem p2_ok : Lower p2 (QLaw 3 2) := by
  rw [show 2= 1+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc1
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p1_ok p1_ok cc1) tc1

private def c2 : Array ℕ := #[
  902044057600, 85341634560, 48822697984, 27743600640, 15673692160, 8809619456, 4929153024, 2746783744,
  1525060096, 843929088, 465592512, 256149824, 140560368, 76947296, 42029728, 22909488,
  12463088, 6767642, 3668558, 1985364, 1072775, 578807, 311851, 167793,
  90166, 48392, 25941, 13890, 7429, 3969, 2117, 1128,
  600, 319, 168, 88, 45, 22, 11, 4,
  2, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0
]

private def t2 : Array ℕ := #[
  451022028800, 268181831680, 158502264832, 93122932736, 54398312448, 31603965952, 18266559488, 10506671616,
  6015865856, 3429897472, 1947744992, 1101947408, 621253888, 349100592, 195565160, 109237324,
  60850206, 33808924, 18738741, 10362052, 5717413, 3148110, 1729980, 948886,
  519526, 283959, 154950, 84420, 45924, 24946, 13531, 7329,
  3964, 2141, 1154, 621, 333, 177, 94, 49,
  25, 13, 6, 3, 1, 0, 0, 0,
  0, 0, 0, 0
]

private def p3 : Array ℕ := #[
  970829058048, 54398312448, 31603965952, 18266559488, 10506671616, 6015865856, 3429897472, 1947744992,
  1101947408, 621253888, 349100592, 195565160, 109237324, 60850206, 33808924, 18738741,
  10362052, 5717413, 3148110, 1729980, 948886, 519526, 283959, 154950,
  84420, 45924, 24946, 13531, 7329, 3964, 2141, 1154,
  621, 333, 177, 94, 49, 25, 13, 6,
  3, 1, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc2 : convOK p2 p2 c2=true := by decide +kernel

private theorem tc2 : convOK geom c2 t2=true := by decide +kernel

private theorem pc2 : cutOK t2 p3 3=true := by decide +kernel

private theorem p3_ok : Lower p3 (QLaw 3 3) := by
  rw [show 3= 2+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc2
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p2_ok p2_ok cc2) tc2

private def c3 : Array ℕ := #[
  857206996397, 96063490551, 58501676347, 35384635622, 21269911395, 12713314048, 7559689351, 4473902721,
  2636150772, 1547034164, 904490293, 526982726, 306040579, 177191431, 102298430, 58902135,
  33829453, 19382981, 11080568, 6320750, 3598200, 2044341, 1159339, 656283,
  370874, 209240, 117862, 66287, 37225, 20873, 11688, 6534,
  3647, 2032, 1128, 625, 345, 189, 104, 55,
  30, 15, 7, 4, 2, 1, 0, 0,
  0, 0, 0, 0
]

private def t3 : Array ℕ := #[
  428603498198, 262333494374, 160417585360, 97901110491, 59585510943, 36149412495, 21854550923, 13164226822,
  7900188797, 4723611480, 2814050886, 1670516806, 988278692, 582735061, 342516745, 200709440,
  117269446, 68326213, 39703390, 23012070, 13305135, 7674738, 4417038, 2536660,
  1453767, 831503, 474682, 270484, 153854, 87363, 49525, 28029,
  15838, 8935, 5031, 2828, 1586, 887, 495, 275,
  152, 83, 45, 24, 13, 7, 3, 1,
  0, 0, 0, 0
]

private def p4 : Array ℕ := #[
  949255688423, 59585510943, 36149412495, 21854550923, 13164226822, 7900188797, 4723611480, 2814050886,
  1670516806, 988278692, 582735061, 342516745, 200709440, 117269446, 68326213, 39703390,
  23012070, 13305135, 7674738, 4417038, 2536660, 1453767, 831503, 474682,
  270484, 153854, 87363, 49525, 28029, 15838, 8935, 5031,
  2828, 1586, 887, 495, 275, 152, 83, 45,
  24, 13, 7, 3, 1, 0, 0, 0,
  0
]

private theorem cc3 : convOK p3 p3 c3=true := by decide +kernel

private theorem tc3 : convOK geom c3 t3=true := by decide +kernel

private theorem pc3 : cutOK t3 p4 3=true := by decide +kernel

private theorem p4_ok : Lower p4 (QLaw 3 4) := by
  rw [show 4= 3+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc3
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p3_ok p3_ok cc3) tc3

private def c4 : Array ℕ := #[
  819533272081, 102885469841, 65647785961, 41654016959, 26287710697, 16505010558, 10312472326, 6413753114,
  3971733408, 2449499040, 1504902440, 921236006, 562024757, 341779125, 207213529, 125269082,
  75524501, 45416084, 27243579, 16304281, 9735731, 5801063, 3449513, 2047179,
  1212647, 717009, 423207, 249372, 146699, 86162, 50527, 29582,
  17293, 10092, 5880, 3420, 1985, 1149, 663, 381,
  218, 125, 72, 39, 21, 11, 6, 3,
  2, 1, 0, 0
]

private def t4 : Array ℕ := #[
  409766636040, 256326052940, 160986919450, 101320468204, 63804089450, 40154550004, 25233511165, 15823632139,
  9897682773, 6173590906, 3839246673, 2380241339, 1471133048, 906456086, 556834807, 341051944,
  208288222, 126852153, 77047866, 46676073, 28205902, 17003482, 10226497, 6136838,
  3674742, 2195875, 1309541, 779456, 463077, 274619, 162573, 96077,
  56685, 33388, 19634, 11527, 6756, 3952, 2307, 1344,
  780, 452, 262, 150, 85, 48, 27, 15,
  8, 4, 2, 1
]

private def p5 : Array ℕ := #[
  928400076634, 63804089450, 40154550004, 25233511165, 15823632139, 9897682773, 6173590906, 3839246673,
  2380241339, 1471133048, 906456086, 556834807, 341051944, 208288222, 126852153, 77047866,
  46676073, 28205902, 17003482, 10226497, 6136838, 3674742, 2195875, 1309541,
  779456, 463077, 274619, 162573, 96077, 56685, 33388, 19634,
  11527, 6756, 3952, 2307, 1344, 780, 452, 262,
  150, 85, 48, 27, 15, 8, 4, 2,
  1
]

private theorem cc4 : convOK p4 p4 c4=true := by decide +kernel

private theorem tc4 : convOK geom c4 t4=true := by decide +kernel

private theorem pc4 : cutOK t4 p5 3=true := by decide +kernel

private theorem p5_ok : Lower p5 (QLaw 3 5) := by
  rw [show 5= 4+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc4
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p4_ok p4_ok cc4) tc4

private def c5 : Array ℕ := #[
  783917769053, 107749149783, 71513510585, 47273384915, 31117190586, 20394258483, 13309237652, 8649258321,
  5598159259, 3609295262, 2318382196, 1483914613, 946604811, 601916892, 381576052, 241194465,
  152039381, 95588191, 59946624, 37504788, 23410781, 14581242, 9062788, 5621524,
  3480206, 2150530, 1326492, 816787, 502089, 308136, 188803, 115506,
  70556, 43034, 26207, 15935, 9675, 5863, 3548, 2145,
  1292, 776, 465, 278, 166, 98, 58, 34,
  20, 10, 6, 3
]

private def t5 : Array ℕ := #[
  391958884526, 249854017154, 160683763869, 103978574392, 67547882489, 43971070486, 28640154069, 18644706195,
  12121432727, 7865363994, 5091873095, 3287893854, 2117249332, 1359583112, 870579582, 555887023,
  353963202, 224775696, 142361160, 89932974, 56671877, 35626559, 22344673, 13983098,
  8731652, 5441091, 3383791, 2100289, 1301189, 804662, 496732, 306119,
  188337, 115685, 70946, 43440, 26557, 16210, 9879, 6012,
  3651, 2213, 1339, 808, 487, 292, 175, 104,
  62, 36, 21, 12
]

private def p6 : Array ℕ := #[
  906475239941, 67547882489, 43971070486, 28640154069, 18644706195, 12121432727, 7865363994, 5091873095,
  3287893854, 2117249332, 1359583112, 870579582, 555887023, 353963202, 224775696, 142361160,
  89932974, 56671877, 35626559, 22344673, 13983098, 8731652, 5441091, 3383791,
  2100289, 1301189, 804662, 496732, 306119, 188337, 115685, 70946,
  43440, 26557, 16210, 9879, 6012, 3651, 2213, 1339,
  808, 487, 292, 175, 104, 62, 36, 21,
  12
]

private theorem cc5 : convOK p5 p5 c5=true := by decide +kernel

private theorem tc5 : convOK geom c5 t5=true := by decide +kernel

private theorem pc5 : cutOK t5 p6 3=true := by decide +kernel

private theorem p6_ok : Lower p6 (QLaw 3 6) := by
  rw [show 6= 5+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc5
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p5_ok p5_ok cc5) tc5

private def c6 : Array ℕ := #[
  747329395950, 111377599726, 76652295108, 52626534368, 36020126213, 24568230030, 16695579197, 11303064091,
  7623676220, 5123156848, 3430541884, 2289262302, 1522637629, 1009549608, 667344901, 439870001,
  289139140, 189562427, 123968572, 80878452, 52645436, 34192986, 22161572, 14334660,
  9254036, 5962973, 3835406, 2462652, 1578568, 1010215, 645471, 411784,
  262306, 166844, 105970, 67212, 42571, 26924, 17004, 10724,
  6754, 4248, 2666, 1672, 1046, 654, 407, 253,
  156, 85, 52, 32
]

private def t6 : Array ℕ := #[
  373664697975, 242521148850, 159586721979, 106106628173, 71063377193, 47815803611, 32255691404, 21779377747,
  14701526983, 9912341915, 6671441899, 4480352100, 3001494864, 2005522236, 1336433568, 888151784,
  588645462, 389103944, 256536258, 168707355, 110676395, 72434690, 47298131, 30816395,
  20035215, 12999094, 8417250, 5439951, 3509259, 2259737, 1452604, 932194,
  597250, 382047, 244008, 155610, 99090, 63007, 40005, 25364,
  16059, 10153, 6409, 4040, 2543, 1598, 1002, 627,
  391, 238, 145, 88
]

private def p7 : Array ℕ := #[
  881879196977, 71063377193, 47815803611, 32255691404, 21779377747, 14701526983, 9912341915, 6671441899,
  4480352100, 3001494864, 2005522236, 1336433568, 888151784, 588645462, 389103944, 256536258,
  168707355, 110676395, 72434690, 47298131, 30816395, 20035215, 12999094, 8417250,
  5439951, 3509259, 2259737, 1452604, 932194, 597250, 382047, 244008,
  155610, 99090, 63007, 40005, 25364, 16059, 10153, 6409,
  4040, 2543, 1598, 1002, 627, 391, 238, 145,
  88
]

private theorem cc6 : convOK p6 p6 c6=true := by decide +kernel

private theorem tc6 : convOK geom c6 t6=true := by decide +kernel

private theorem pc6 : cutOK t6 p7 3=true := by decide +kernel

private theorem p7_ok : Lower p7 (QLaw 3 7) := by
  rw [show 7= 6+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc6
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p6_ok p6_ok cc6) tc6

private def c7 : Array ℕ := #[
  707323959487, 113994818117, 81295664641, 57923126807, 41185838309, 29203908982, 20641603529, 14539699862,
  10205566765, 7138195976, 4975482433, 3456360543, 2393266075, 1651987485, 1136903888, 780187689,
  533934925, 364455651, 248152501, 168561259, 114236938, 77251448, 52131082, 35108556,
  23598739, 15832717, 10603320, 7088838, 4731294, 3152679, 2097471, 1393312,
  924180, 612121, 404860, 267407, 176382, 116189, 76438, 50222,
  32955, 21599, 14138, 9242, 6034, 3933, 2552, 1654,
  1071, 607, 388, 248
]

private def t7 : Array ℕ := #[
  353661979743, 233828398930, 157562031785, 107742579296, 74464208802, 51834058892, 36237831210, 25388765536,
  17797166150, 12467681063, 8721581748, 6088971145, 4241118610, 2946553047, 2041728467, 1410958078,
  972446501, 668451076, 458301788, 313431523, 213834230, 145542839, 98836960, 66972758,
  45285748, 30559232, 20581276, 13835057, 9283175, 6217927, 4157699, 2775505,
  1849842, 1230981, 817920, 542663, 359522, 237855, 157146, 103684,
  68319, 44959, 29548, 19395, 12714, 8323, 5437, 3545,
  2308, 1457, 922, 585
]

private def p8 : Array ℕ := #[
  852794989754, 74464208802, 51834058892, 36237831210, 25388765536, 17797166150, 12467681063, 8721581748,
  6088971145, 4241118610, 2946553047, 2041728467, 1410958078, 972446501, 668451076, 458301788,
  313431523, 213834230, 145542839, 98836960, 66972758, 45285748, 30559232, 20581276,
  13835057, 9283175, 6217927, 4157699, 2775505, 1849842, 1230981, 817920,
  542663, 359522, 237855, 157146, 103684, 68319, 44959, 29548,
  19395, 12714, 8323, 5437, 3545, 2308, 1457, 922,
  585
]

private theorem cc7 : convOK p7 p7 c7=true := by decide +kernel

private theorem tc7 : convOK geom c7 t7=true := by decide +kernel

private theorem pc7 : cutOK t7 p8 3=true := by decide +kernel

private theorem p8_ok : Lower p8 (QLaw 3 8) := by
  rw [show 8= 7+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc7
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p7_ok p7_ok cc7) tc7

private def c8 : Array ℕ := #[
  661438475207, 115510746004, 85449364483, 63233934415, 46735691840, 34463014052, 25338924049, 18569426869,
  13561594996, 9869727187, 7158074561, 5173921880, 3727558314, 2677101734, 1916896989, 1368623438,
  974488998, 692041053, 490230246, 346441572, 244268113, 171851209, 120649823, 84532855,
  59113003, 41260131, 28747332, 19994524, 13883418, 9624480, 6661557, 4603755,
  3176916, 2189144, 1506381, 1035149, 710384, 486876, 333268, 227839,
  155573, 106101, 72274, 49168, 33408, 22672, 15302, 10320,
  6956, 4108, 2735, 1818
]

private def t8 : Array ℕ := #[
  330719237603, 223114991803, 154282178143, 108758056279, 77746874059, 56104944055, 40721934052, 29645680460,
  21603637728, 15736682457, 11447378509, 8310650194, 6019104254, 4348102994, 3132499991, 2250561714,
  1612525356, 1152283204, 821256725, 583849148, 414058630, 292954919, 206802371, 145667613,
  102390308, 71825219, 50286275, 35140399, 24511908, 17068194, 11864875, 8234315,
  5705615, 3947379, 2726880, 1881014, 1295699, 891287, 612277, 420058,
  287815, 196958, 134616, 91891, 62649, 42660, 28981, 19650,
  13303, 8705, 5720, 3769
]

private def p9 : Array ℕ := #[
  816874463828, 77746874059, 56104944055, 40721934052, 29645680460, 21603637728, 15736682457, 11447378509,
  8310650194, 6019104254, 4348102994, 3132499991, 2250561714, 1612525356, 1152283204, 821256725,
  583849148, 414058630, 292954919, 206802371, 145667613, 102390308, 71825219, 50286275,
  35140399, 24511908, 17068194, 11864875, 8234315, 5705615, 3947379, 2726880,
  1881014, 1295699, 891287, 612277, 420058, 287815, 196958, 134616,
  91891, 62649, 42660, 28981, 19650, 13303, 8705, 5720,
  3769
]

private theorem cc8 : convOK p8 p8 c8=true := by decide +kernel

private theorem tc8 : convOK geom c8 t8=true := by decide +kernel

private theorem pc8 : cutOK t8 p9 3=true := by decide +kernel

private theorem p9_ok : Lower p9 (QLaw 3 9) := by
  rw [show 9= 8+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc8
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p8_ok p8_ok cc8) tc8

private def c9 : Array ℕ := #[
  606891162219, 115522991220, 88863060784, 68442554155, 52671902781, 40448905206, 30971780772, 23635674336,
  17973137075, 13617894821, 10281168288, 7735021127, 5799901560, 4334908775, 3229995759, 2399654042,
  1777788386, 1313570593, 968105150, 711766841, 522090694, 382111978, 279069387, 203398614,
  147956037, 107423288, 77852956, 56323605, 40679002, 29331800, 21116319, 15178536,
  10894150, 7807773, 5587900, 3993688, 2850488, 2031880, 1446521, 1028517,
  730409, 518085, 367051, 259699, 183514, 129526, 90888, 63743,
  44675, 27588, 19094, 13198
]

private def t9 : Array ℕ := #[
  303445581109, 209484286164, 149173673474, 108808113814, 80740008297, 60594456751, 45783118761, 34709396548,
  26341266811, 19979580816, 15130374552, 11432697839, 8616299699, 6475604237, 4852799998, 3626227020,
  2702007703, 2007789148, 1487947149, 1099856995, 810973844, 596542911, 437806149, 320602381,
  234279209, 170851248, 124352102, 90337853, 65508427, 47420113, 34268216, 24723376,
  17808763, 12808268, 9198084, 6595886, 4723187, 3377533, 2412027, 1720272,
  1225340, 871712, 619381, 439540, 311527, 220526, 155707, 109725,
  77200, 52394, 35744, 24470
]

private def p10 : Array ℕ := #[
  770911654561, 80740008297, 60594456751, 45783118761, 34709396548, 26341266811, 19979580816, 15130374552,
  11432697839, 8616299699, 6475604237, 4852799998, 3626227020, 2702007703, 2007789148, 1487947149,
  1099856995, 810973844, 596542911, 437806149, 320602381, 234279209, 170851248, 124352102,
  90337853, 65508427, 47420113, 34268216, 24723376, 17808763, 12808268, 9198084,
  6595886, 4723187, 3377533, 2412027, 1720272, 1225340, 871712, 619381,
  439540, 311527, 220526, 155707, 109725, 77200, 52394, 35744,
  24470
]

private theorem cc9 : convOK p9 p9 c9=true := by decide +kernel

private theorem tc9 : convOK geom c9 t9=true := by decide +kernel

private theorem pc9 : cutOK t9 p10 3=true := by decide +kernel

private theorem p10_ok : Lower p10 (QLaw 3 10) := by
  rw [show 10= 9+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc9
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p9_ok p9_ok cc9) tc9

private def c10 : Array ℕ := #[
  540517047864, 113220109388, 90899352255, 73099975954, 58735625870, 47081684452, 37617664593, 29945245437,
  23745514901, 18756174174, 14758703578, 11570407181, 9038830608, 7037367712, 5461528317, 4225650295,
  3259975918, 2508064603, 1924528233, 1473074188, 1124835964, 856966184, 651463749, 494205802,
  374155765, 282720556, 213232588, 160534997, 120651451, 90524671, 67810388, 50715666,
  37872599, 28239977, 21027027, 15634455, 11609004, 8608538, 6375296, 4715429,
  3483379, 2570095, 1893993, 1393818, 1024424, 752023, 548826, 400348,
  291840, 189024, 136045, 97791
]

private def t10 : Array ℕ := #[
  270258523932, 191739316660, 141319334457, 107209655205, 82972640537, 65027162494, 51322413543, 40633829490,
  32189672195, 25472923184, 20115813381, 15843110281, 12440970444, 9739169078, 7600348697, 5912999496,
  4586487707, 3547276155, 2735902194, 2104488191, 1614662077, 1235814130, 943638939, 718922370,
  546539067, 414629811, 313931199, 237233098, 178942274, 134733472, 101271930, 75993798,
  56933198, 42586587, 31806807, 23720631, 17664817, 13136677, 9755986, 7235707,
  5359543, 3964819, 2929405, 2161611, 1593017, 1172520, 860673, 630510,
  461175, 325099, 230572, 164181
]

private def p11 : Array ℕ := #[
  710526830254, 82972640537, 65027162494, 51322413543, 40633829490, 32189672195, 25472923184, 20115813381,
  15843110281, 12440970444, 9739169078, 7600348697, 5912999496, 4586487707, 3547276155, 2735902194,
  2104488191, 1614662077, 1235814130, 943638939, 718922370, 546539067, 414629811, 313931199,
  237233098, 178942274, 134733472, 101271930, 75993798, 56933198, 42586587, 31806807,
  23720631, 17664817, 13136677, 9755986, 7235707, 5359543, 3964819, 2929405,
  2161611, 1593017, 1172520, 860673, 630510, 461175, 325099, 230572,
  164181
]

private theorem cc10 : convOK p10 p10 c10=true := by decide +kernel

private theorem tc10 : convOK geom c10 t10=true := by decide +kernel

private theorem pc10 : cutOK t10 p11 3=true := by decide +kernel

private theorem p11_ok : Lower p11 (QLaw 3 11) := by
  rw [show 11= 10+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc10
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p10_ok p10_ok cc10) tc10

private def c11 : Array ℕ := #[
  459156923635, 107237223853, 90305135356, 76145492484, 64108550159, 53806566583, 44982435003, 37443915177,
  31032058750, 25606975766, 21042025069, 17221812387, 14041687860, 11407653608, 9236219734, 7454057299,
  5997439508, 4811519007, 3849503632, 3071788547, 2445091095, 1941621864, 1538313826, 1216122020,
  959399128, 755347162, 593542150, 465526536, 364462923, 284842326, 222240113, 173113154,
  134632185, 104544006, 81058733, 62757964, 48520266, 37460930, 28883505, 22240851,
  17103766, 13136582, 10077104, 7719156, 5905214, 4511968, 3428148, 2603403,
  1975648, 1346486, 1008701, 754640
]

private def t11 : Array ℕ := #[
  229578461817, 168407842835, 129356489095, 102750990789, 83429770474, 68618168528, 56800301765, 47122108471,
  39077083610, 32342029688, 26692027378, 21956919882, 17999303871, 14703478739, 11969849236, 9711953267,
  7854696387, 6333107697, 5091305664, 4081547105, 3263319100, 2602470482, 2070392154, 1643257087,
  1301328107, 1028337634, 810939892, 638233214, 501348068, 393095197, 307667655, 240390404,
  187511294, 146027650, 113543191, 88150577, 68335421, 52898175, 40890840, 31565845,
  24334805, 18735693, 14406398, 11062777, 8483995, 6497981, 4963064, 3783233,
  2879440, 2112963, 1560832, 1157736
]

private def p12 : Array ℕ := #[
  630093784536, 83429770474, 68618168528, 56800301765, 47122108471, 39077083610, 32342029688, 26692027378,
  21956919882, 17999303871, 14703478739, 11969849236, 9711953267, 7854696387, 6333107697, 5091305664,
  4081547105, 3263319100, 2602470482, 2070392154, 1643257087, 1301328107, 1028337634, 810939892,
  638233214, 501348068, 393095197, 307667655, 240390404, 187511294, 146027650, 113543191,
  88150577, 68335421, 52898175, 40890840, 31565845, 24334805, 18735693, 14406398,
  11062777, 8483995, 6497981, 4963064, 3783233, 2879440, 2112963, 1560832,
  1157736
]

private theorem cc11 : convOK p11 p11 c11=true := by decide +kernel

private theorem tc11 : convOK geom c11 t11=true := by decide +kernel

private theorem pc11 : cutOK t11 p12 3=true := by decide +kernel

private theorem p12_ok : Lower p12 (QLaw 3 12) := by
  rw [show 12= 11+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc11
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p11_ok p11_ok cc11) tc11

private def c12 : Array ℕ := #[
  361085928771, 95621689653, 84976172359, 75514099357, 66910452600, 59028292295, 51814411422, 45246845822,
  39310027206, 33984360802, 29243057827, 25052379371, 21373273239, 18163381267, 15378932490, 12976322725,
  10913327494, 9149965868, 7649062969, 6376567790, 5301681402, 4396844411, 3637624603, 3002537845,
  2472828083, 2032226080, 1666701394, 1364217918, 1114500042, 908813950, 739766650, 601123924,
  487647365, 394949955, 319369178, 257856408, 207881114, 167348275, 134527967, 107995174,
  86577762, 69315647, 55423328, 44250480, 35282376, 28095937, 22258994, 17624195,
  13942852, 10033089, 7834997, 6109394
]

private def t12 : Array ℕ := #[
  180542964385, 138082327019, 111529249689, 93521674523, 80216063561, 69622177928, 60718294675, 52982570248,
  46146298727, 40065329764, 34654193795, 29853286583, 25613279911, 21888330589, 18633631539, 15804977132,
  13359152313, 11254559090, 9451811029, 7914189409, 6607935405, 5502389908, 4570007255, 3786272550,
  3129550316, 2580888198, 2123794796, 1744006357, 1429253199, 1169033574, 954400112, 777762018,
  632704691, 513827323, 416598250, 337227329, 272554221, 219951248, 177239607, 142617390,
  114597576, 91956611, 73689969, 58970224, 47126300, 37611118, 29935056, 23779625,
  18861238, 14447163, 11141080, 8625237
]

private def p13 : Array ℕ := #[
  523676215616, 80216063561, 69622177928, 60718294675, 52982570248, 46146298727, 40065329764, 34654193795,
  29853286583, 25613279911, 21888330589, 18633631539, 15804977132, 13359152313, 11254559090, 9451811029,
  7914189409, 6607935405, 5502389908, 4570007255, 3786272550, 3129550316, 2580888198, 2123794796,
  1744006357, 1429253199, 1169033574, 954400112, 777762018, 632704691, 513827323, 416598250,
  337227329, 272554221, 219951248, 177239607, 142617390, 114597576, 91956611, 73689969,
  58970224, 47126300, 37611118, 29935056, 23779625, 18861238, 14447163, 11141080,
  8625237
]

private theorem cc12 : convOK p12 p12 c12=true := by decide +kernel

private theorem tc12 : convOK geom c12 t12=true := by decide +kernel

private theorem pc12 : cutOK t12 p13 3=true := by decide +kernel

private theorem p13_ok : Lower p13 (QLaw 3 13) := by
  rw [show 13= 12+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc12
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p12_ok p12_ok cc12) tc12

private def c13 : Array ℕ := #[
  249416897351, 76410732794, 72171655277, 67996632104, 63737240081, 59377475226, 54960859937, 50552038800,
  46217274958, 42015248412, 37993401912, 34187202402, 30620862281, 27308719435, 24256840713, 21464618502,
  18926245035, 16632013432, 14569430096, 12724142386, 11080695398, 9623136205, 8335485367, 7202095214,
  6207913181, 5338666786, 4580984926, 3922468267, 3351719701, 2858344091, 2432925058, 2066985132,
  1752934477, 1484012301, 1254224183, 1058277995, 891520204, 749873499, 629778482, 528137988,
  442261058, 369824823, 308826268, 257500356, 214403753, 178281391, 147583238, 122076174,
  100877300, 76892670, 62723268, 51079180
]

private def t13 : Array ℕ := #[
  124708448675, 100559590734, 86365623005, 77181127554, 70459183817, 64918329521, 59939594729, 55245816764,
  50731545861, 46373397136, 42183399524, 38185300963, 34403081622, 30855900528, 27556370620, 24510494561,
  21718369798, 19175191615, 16872310855, 14798226620, 12939461009, 11281298607, 9808391987, 8505243600,
  7356578390, 6347622588, 5464303757, 4693386012, 4022552856, 3440448473, 2936686765, 2501835948,
  2127385212, 1805698756, 1529961469, 1294119732, 1092819968, 921346733, 775562607, 651850297,
  547055677, 458440250, 383633259, 320566807, 267485280, 222883335, 185233286, 153654730,
  127266015, 102079342, 82401305, 66740242
]

private def p14 : Array ℕ := #[
  388814789968, 70459183817, 64918329521, 59939594729, 55245816764, 50731545861, 46373397136, 42183399524,
  38185300963, 34403081622, 30855900528, 27556370620, 24510494561, 21718369798, 19175191615, 16872310855,
  14798226620, 12939461009, 11281298607, 9808391987, 8505243600, 7356578390, 6347622588, 5464303757,
  4693386012, 4022552856, 3440448473, 2936686765, 2501835948, 2127385212, 1805698756, 1529961469,
  1294119732, 1092819968, 921346733, 775562607, 651850297, 547055677, 458440250, 383633259,
  320566807, 267485280, 222883335, 185233286, 153654730, 127266015, 102079342, 82401305,
  66740242
]

private theorem cc13 : convOK p13 p13 c13=true := by decide +kernel

private theorem tc13 : convOK geom c13 t13=true := by decide +kernel

private theorem pc13 : cutOK t13 p14 3=true := by decide +kernel

private theorem p14_ok : Lower p14 (QLaw 3 14) := by
  rw [show 14= 13+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc13
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p13_ok p13_ok cc13) tc13

private theorem final_check : 11*D < 2*accum (fun k => val p14 k * min 32 k) p14.size := by decide +kernel

theorem finite_surplus : ENNReal.ofReal (11 / 2) < QCapMean 3 14 32 := capped_lower p14 14 p14_ok final_check

end FiniteSurplus
end PathORAMCap
end


section
set_option autoImplicit false

open OAI.TreeEdit.FiniteProbability
namespace PathORAMCap

private theorem capped_finite (Z h K : ℕ) : QCapMean Z h K ≠ ⊤ := by
  have bound : QCapMean Z h K ≤ (K : ENNReal) := by
    calc
      _ ≤ ∑' i, QLaw Z h i * (K : ENNReal) := by
        apply ENNReal.tsum_le_tsum; intro i
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (min_le_left K i)) (zero_le)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) bound

private theorem regional_losses (d : ℕ) (hd : 30 ≤ d) :
    (32:ℝ)*2^14*Real.exp (-((2:ℝ)^19/2^14)) + 3*32*2^19*(2:ℝ)⁻¹^d < 1/2 := by
  have exp1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have exp32 : (2:ℝ)^32 ≤ Real.exp 32 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) exp1 32
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
  have inverse := inv_anti₀ (by norm_num : (0:ℝ)<2^32) exp32
  have decay := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num : (2:ℝ)⁻¹≤1) hd
  rw [show -((2:ℝ)^19/2^14) = -32 by norm_num, Real.exp_neg]
  norm_num at inverse decay ⊢
  linarith

/-- The only remaining input for Proposition 5.3 is Lemma 5.4. -/
theorem proposition_5_3_of_lemma_5_4 (comparison : ∀ (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) ,
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList)) (L d : ℕ) (hd : 30 ≤ d) (hdL : d + 19 ≤ L) (v : Leaf d) :
    5 < mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L 14 32 (2 ^ (d + 19)) ω v.toList) := by
  have h := comparison L 14 32 d (2^(d+19)) (by decide) (by decide) (by omega)
    (Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide) hdL) v
  have scale : ((2^(d+19) : ℕ) : ℝ)*(2:ℝ)⁻¹^d = 2^19 := by
    push_cast; rw [pow_add,inv_pow]; field_simp <;> ring
  rw [scale] at h
  have hc := (ENNReal.toReal_lt_toReal (by simp) (capped_finite 3 14 32)).mpr FiniteSurplus.finite_surplus
  rw [ENNReal.toReal_ofReal (by norm_num)] at hc
  have losses := regional_losses d hd
  norm_num only [Nat.cast_ofNat] at h
  linarith

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability
theorem full_scan_surplus (L d : ℕ) (hd : 30 ≤ d) (hdL : d + 19 ≤ L) (v : Leaf d) :
    5 < mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L 14 32 (2 ^ (d + 19)) ω v.toList) :=
  proposition_5_3_of_lemma_5_4 regional_comparison L d hd hdL v
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace FullScan

/-- The final positions in the padded scan are indexed by increasing last-access
time. Earlier positions use independent padding labels. -/
structure Slots (N s M : ℕ) (α : Fin s → Fin N) where
  block : Fin M ↪ Fin N ⊕ Fin M
  path : Fin M ↪ Fin s ⊕ Fin M
  slot : Fin N → Fin M
  slot_block : ∀ b, IsCreated α s b → block (slot b) = Sum.inl b
  suffix_path : ∀ b, IsCreated α s b → ∀ j, slot b ≤ j →
    ∃ t : Fin s, path j = Sum.inl t ∧ lastAccess α s b ≤ t.val

private theorem final_time {N s : ℕ} {α : Fin s → Fin N} {b : Fin N} (hb : IsCreated α s b) :
    ∃ t : Fin s, α t=b ∧ lastAccess α s b=t.val := by
  obtain ⟨j,ht,hj⟩ := hb
  unfold lastAccess
  let S := Finset.univ.filter (fun i : Fin s => i.val < s ∧ α i=b)
  obtain ⟨t,mem,eq⟩ := Finset.exists_mem_eq_sup S ⟨j,by simp [S,ht,hj]⟩ Fin.val
  exact ⟨t,(Finset.mem_filter.mp mem).2.2,eq⟩

private def padded {k M : ℕ} {A : Type} (c : Fin k ↪ A) (j : Fin M) : A ⊕ Fin M :=
  if h : M-k ≤ j.val ∧ j.val-(M-k)<k then Sum.inl (c ⟨j.val-(M-k),h.2⟩) else Sum.inr j

private theorem padded_inj {k M : ℕ} {A : Type} (c : Fin k ↪ A) :
    Function.Injective (padded (M:=M) c) := by
  intro i j h
  unfold padded at h
  split at h <;> split at h <;> simp_all
  rename_i hi hj
  apply Fin.ext
  omega

noncomputable def lastSlots {N s M : ℕ} (α : Fin s → Fin N) (hm : 0<M) (hNM : N≤M) : Slots N s M α := by
  classical
  let J := Finset.univ.filter fun j : Fin s => lastAccess α s (α j)=j.val
  let k := J.card
  let t : Fin k ↪o Fin s := J.orderEmbOfFin rfl
  have time (i : Fin k) : lastAccess α s (α (t i))=(t i).val :=
    (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl i)).2
  let addr : Fin k ↪ Fin N := ⟨fun i => α (t i),by
    intro i j eq; apply t.injective; apply Fin.ext
    rw [← time i,← time j]; exact congrArg (lastAccess α s) eq⟩
  have size : k ≤ M := by
    have h := Fintype.card_le_of_injective addr addr.injective
    simp only [Fintype.card_fin] at h; omega
  have covered (b : Fin N) (hb : IsCreated α s b) : ∃ i : Fin k, addr i=b := by
    obtain ⟨j,aj,hj⟩ := final_time hb
    have mem : j ∈ J := by simp [J,aj,hj]
    let i := (J.orderIsoOfFin rfl).symm ⟨j,mem⟩
    refine ⟨i,?_⟩
    change α (J.orderEmbOfFin rfl i) = b
    rw [← Finset.coe_orderIsoOfFin_apply]
    simpa [i] using aj
  let place (i : Fin k) : Fin M := ⟨M-k+i.val,by have := i.isLt; omega⟩
  let slot (b : Fin N) : Fin M := if hb : IsCreated α s b then place (covered b hb).choose else ⟨0,hm⟩
  have atPlace {A : Type} (c : Fin k ↪ A) (i : Fin k) :
      padded c (place i)=Sum.inl (c i) := by simp [padded,place,i.isLt]
  refine ⟨⟨padded addr,padded_inj addr⟩,⟨padded t.toEmbedding,padded_inj _⟩,slot,?_,?_⟩
  · intro b hb
    change padded addr (slot b)=Sum.inl b
    simp [slot,hb,atPlace,(covered b hb).choose_spec]
  · intro b hb j le
    let i := (covered b hb).choose
    have ei : addr i=b := (covered b hb).choose_spec
    have start : M-k+i.val ≤ j.val := by simpa [slot,hb,place,i,Fin.le_def] using le
    have hj := j.isLt
    let l : Fin k := ⟨j.val-(M-k),by omega⟩
    refine ⟨t l,?_,?_⟩
    · change padded t.toEmbedding j=_
      simp [padded,show M-k ≤ j.val by omega,show j.val-(M-k)<k by omega,l]
    · rw [← ei]; change lastAccess α s (α (t i)) ≤ _
      rw [time]
      exact t.monotone (show i ≤ l by change i.val ≤ j.val-(M-k); omega)

end FullScan
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace Transport

inductive Cut where
  | empty
  | node (left right : Cut)

def Cut.height : Cut → ℕ
  | .empty => 0
  | .node l r => max l.height r.height + 1

def Cut.score (Z : ℝ) (A : List Bool → ℝ) : Cut → List Bool → ℝ
  | .empty, _ => 0
  | .node l r, v => A v - Z + l.score Z A (v++[false]) + r.score Z A (v++[true])

private theorem score_le (Z : ℝ) (A : List Bool → ℝ) (v : List Bool) (h : ℕ)
    (t : Cut) (ht : t.height ≤ h) : t.score Z A v ≤ overflowAux Z h A v := by
  induction h generalizing t v with
  | zero => cases t <;> simp_all [Cut.height,Cut.score,overflowAux]
  | succ h ih =>
    cases t with
    | empty => exact le_max_right _ _
    | node l r =>
      simp [Cut.height] at ht
      apply le_trans _ (le_max_left _ _)
      simp only [Cut.score]
      linarith [ih (v++[false]) l ht.1, ih (v++[true]) r ht.2]

private theorem witness (Z : ℝ) (A : List Bool → ℝ) (v : List Bool) (h : ℕ) :
    ∃ t : Cut, t.height ≤ h ∧ t.score Z A v = overflowAux Z h A v := by
  induction h generalizing v with
  | zero => exact ⟨.empty,le_rfl,rfl⟩
  | succ h ih =>
    obtain ⟨l,hl,el⟩ := ih (v++[false])
    obtain ⟨r,hr,er⟩ := ih (v++[true])
    simp only [overflowAux]
    by_cases pos : 0 ≤ A v + overflowAux Z h A (v++[false]) + overflowAux Z h A (v++[true]) - Z
    · exact ⟨.node l r,by simpa [Cut.height] using And.intro hl hr,
        by simp only [Cut.score,el,er,max_eq_left pos]; ring⟩
    · exact ⟨.empty,Nat.zero_le _,by simp [Cut.score,max_eq_right (le_of_not_ge pos)]⟩

def Cut.hit : Cut → List Bool → ℕ
  | .empty, _ => 0
  | .node _ _, [] => 1
  | .node l _, false::w => l.hit w
  | .node _ r, true::w => r.hit w

private theorem hit_le_one (t : Cut) (w : List Bool) : t.hit w ≤ 1 := by
  induction t generalizing w with
  | empty => exact Nat.zero_le _
  | node l r hl hr => cases w with
    | nil => rfl
    | cons b w => cases b <;> first | exact hl _ | exact hr _

private theorem hit_prefix (t : Cut) (u w : List Bool) (hu : u <+: w) : t.hit w ≤ t.hit u := by
  induction t generalizing u w with
  | empty => rfl
  | node l r hl hr =>
    cases u with
    | nil => exact hit_le_one _ _
    | cons b u =>
      cases w with
      | nil => simp at hu
      | cons c w =>
        obtain ⟨rfl,h⟩ := List.cons_prefix_cons.mp hu
        cases b <;> first | exact hl _ _ h | exact hr _ _ h

def Cut.count : Cut → ℕ
  | .empty => 0
  | .node l r => 1+l.count+r.count

private theorem score_atoms {ι : Type*} (T : Finset ι) (x : ι → List Bool)
    (Z : ℝ) (t : Cut) (v : List Bool) :
    t.score Z (fun w => ((T.filter (fun i => x i=w)).card:ℝ)) v =
    (∑ i ∈ T, (if v <+: x i then (t.hit ((x i).drop v.length):ℝ) else 0)) - Z*t.count := by
  induction t generalizing v with
  | empty => simp [Cut.score,Cut.count,Cut.hit]
  | node l r hl hr =>
    rw [Cut.score,hl,hr,Cut.count,Finset.natCast_card_filter]; push_cast
    have point (i : ι) : (if x i=v then (1:ℝ) else 0) +
        (if v++[false] <+: x i then (l.hit ((x i).drop (v++[false]).length):ℝ) else 0) +
        (if v++[true] <+: x i then (r.hit ((x i).drop (v++[true]).length):ℝ) else 0) =
        (if v <+: x i then ((Cut.node l r).hit ((x i).drop v.length):ℝ) else 0) := by
      by_cases h : v <+: x i
      · obtain ⟨s,hs⟩ := h
        have ne (b : Bool) : ¬ v++[b] <+: v := by intro e; simpa using e.length_le
        cases s with
        | nil => simp [← hs,ne,Cut.hit]
        | cons b s =>
          cases b <;> simp [← hs,Cut.hit,List.drop_length_add_append]
      · have n (b : Bool) : ¬ v++[b] <+: x i := fun hh => h ((List.prefix_append _ _).trans hh)
        have ne : x i ≠ v := by rintro e; exact h (e ▸ List.prefix_rfl)
        simp [ne,h,n]
    have tot := Finset.sum_congr (s₁:=T) rfl (fun i _ => point i)
    simp only [Finset.sum_add_distrib] at tot
    linarith

/-- Injecting the source blocks into a larger target set and moving their targets
toward the root can only increase overflow. -/
theorem overflow_of_prefix_injection {ι κ : Type*} [Fintype κ] (Z L : ℕ)
    (T : Finset ι) (x : ι → List Bool) (y : κ → List Bool) (f : ι → κ)
    (inj : Set.InjOn f (T : Set ι)) (hprefix : ∀ i ∈ T, y (f i) <+: x i) :
    overflowD Z L (fun w => (T.filter (fun i => x i=w)).card) ≤
      overflowD Z L (fun w => (Finset.univ.filter (fun j => y j=w)).card) := by
  classical
  unfold overflowD
  obtain ⟨t,ht,eq⟩ := witness (Z:ℝ) (fun w => ((T.filter (fun i => x i=w)).card:ℝ)) [] (L+1)
  rw [← eq]
  apply le_trans _ (score_le _ _ _ _ t ht)
  rw [score_atoms,score_atoms]
  simp only [List.nil_prefix,if_true,List.length_nil,List.drop_zero,sub_le_sub_iff_right]
  calc
    _ ≤ ∑ i ∈ T, (t.hit (y (f i)):ℝ) := Finset.sum_le_sum (fun i hi => by exact_mod_cast hit_prefix t _ _ (hprefix i hi))
    _ = ∑ j ∈ T.image f, (t.hit (y j):ℝ) := by rw [Finset.sum_image (fun i hi j hj h => inj hi hj h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

end Transport
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace FullScan

private def leafCast {L D : ℕ} (e : L = D) : Leaf L ≃ Leaf D := Equiv.cast (congrArg Leaf e)
private theorem cast_bits {L D : ℕ} (e : L=D) (v : Leaf L) : (leafCast e v).toList = v.toList := by
  subst D; rfl

private def rawTarget {N s : ℕ} (α : Fin s → Fin N) (w : Labels N s) (b : Fin N) : List Bool :=
  let y := (w.1 b).toList
  y.take ((Finset.univ.filter (fun j : Fin s => lastAccess α s b ≤ j.val ∧ j.val < s)).sup
      (fun j => (commonPrefix y (w.2 j).toList).length))

private theorem recover {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (b : Fin N) :
    rawTarget α (labelPermutation α s ω) b = target α ω s b := by
  simp only [rawTarget,target,(labelPermutation_coords α ω s).1,
    (labelPermutation_coords α ω s).2,Fin.is_lt,if_true]

/-- Marginally uniform actual and full scans whose root overflows are ordered,
before using any relation between an operational stash and packing. -/
theorem overflow_coupling (N s M : ℕ) (α : Fin s → Fin N) (hM : 0<M) (large : N≤M)
    (D : treeDepth N = treeDepth M) :
    ∃ (Ω : Type) (_ : Fintype Ω), Nonempty Ω ∧
      ∃ (f : Ω → Labels N s) (g : Ω → Labels M M),
        (∀ y, Fintype.card Ω = Fintype.card (Labels N s) * (Finset.univ.filter (fun z => f z=y)).card) ∧
        (∀ y, Fintype.card Ω = Fintype.card (Labels M M) * (Finset.univ.filter (fun z => g z=y)).card) ∧
        ∀ z (Z : ℕ), overflowD Z (treeDepth N) (targetLoads α (f z) s) ≤
          overflowD Z (treeDepth M) (targetLoads (fun i => i) (g z) M) := by
  classical
  let T := lastSlots α hM large
  let K := (Fin N ⊕ Fin M) ⊕ (Fin s ⊕ Fin M)
  let X := Leaf (treeDepth N)
  let A : Fin N ⊕ Fin s ↪ K := Function.Embedding.inl.sumMap Function.Embedding.inl
  let B := T.block.sumMap T.path
  let da := (Equiv.sumArrowEquivProdArrow (Fin N) (Fin s) X).trans (labelPermutation α s).symm
  let db := (((Equiv.refl (Fin M ⊕ Fin M)).arrowCongr (leafCast D)).trans
    (Equiv.sumArrowEquivProdArrow (Fin M) (Fin M) (Leaf (treeDepth M)))).trans
    (labelPermutation (fun i => i) M).symm
  let f (z : K → X) := da (fun j => z (A j))
  let g (z : K → X) := db (fun j => z (B j))
  refine ⟨K → X,inferInstance,inferInstance,f,g,uniform_coordinate_fibres A da,
    uniform_coordinate_fibres B db,?_⟩
  intro z Z
  let a : Labels N s := (fun i => z (.inl (.inl i)),fun j => z (.inr (.inl j)))
  let c : Labels M M := (fun i => leafCast D (z (.inl (T.block i))), fun j => leafCast D (z (.inr (T.path j))))
  have ea : labelPermutation α s (f z) = a := (labelPermutation α s).apply_symm_apply _
  have ec : labelPermutation (fun i => i) M (g z) = c := (labelPermutation (fun i => i) M).apply_symm_apply _
  let ts := Finset.univ.filter (IsCreated α s)
  have hs (b : Fin N) (hb : b ∈ ts) : IsCreated α s b := (Finset.mem_filter.mp hb).2
  have inj : Set.InjOn T.slot (ts : Set (Fin N)) := by
    intro b hb c hc he
    have t := congrArg T.block he
    rw [T.slot_block b (hs b hb),T.slot_block c (hs c hc)] at t
    exact Sum.inl.inj t
  have pre (b : Fin N) (hb : b ∈ ts) :
      target (fun i => i) (g z) M (T.slot b) <+: target α (f z) s b := by
    rw [← scanTarget_eq,ec,← recover,ea]
    have same : (c.1 (T.slot b)).toList = (a.1 b).toList := by
      change (leafCast D (z (.inl (T.block (T.slot b))))).toList = _
      rw [cast_bits,T.slot_block _ (hs b hb)]
    unfold scanTarget rawTarget
    simp only [same]
    apply List.take_prefix_take_left
    apply Finset.sup_le; intro j hj
    obtain ⟨t,et,order⟩ := T.suffix_path b (hs b hb) j (Finset.mem_filter.mp hj).2
    have bits : (c.2 j).toList = (a.2 t).toList := by
      change (leafCast D (z (.inr (T.path j)))).toList = _
      rw [cast_bits,et]
    rw [bits]
    exact Finset.le_sup (f:=fun j : Fin s => (commonPrefix (a.1 b).toList (a.2 j).toList).length)
      (show t ∈ Finset.univ.filter (fun j : Fin s => lastAccess α s b ≤ j.val ∧ j.val < s) by simp [order])
  have tr := Transport.overflow_of_prefix_injection Z (treeDepth N) ts (target α (f z) s)
    (target (fun i => i) (g z) M) T.slot inj pre
  have allC (b : Fin M) : IsCreated (fun i => i) M b := ⟨b,b.isLt,rfl⟩
  unfold targetLoads
  simpa only [ts,Finset.filter_filter,allC,true_and,D] using tr

end FullScan

/-- The only premise is the upper packing bound at the terminal time of the
given execution. The construction and both finite marginals are proved here. -/
theorem lemma_4_12_of_terminal_upper (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) 
    (pack : ∀ ω : Labels N s, (stashSize 4 α ω s : ℝ) ≤
      overflowD 4 (treeDepth N) (targetLoads α ω s)) :
    ∃ (Ω' : Type) (_ : Fintype Ω'), Nonempty Ω' ∧
      ∃ (f : Ω' → Labels N s) (g : Ω' → Labels (2 ^ treeDepth N) (2 ^ treeDepth N)),
        (∀ ω : Labels N s, Fintype.card Ω' =
          Fintype.card (Labels N s) * (Finset.univ.filter (fun ω' => f ω' = ω)).card) ∧
        (∀ ω : Labels (2 ^ treeDepth N) (2 ^ treeDepth N), Fintype.card Ω' =
          Fintype.card (Labels (2 ^ treeDepth N) (2 ^ treeDepth N)) *
            (Finset.univ.filter (fun ω' => g ω' = ω)).card) ∧
        ∀ ω' : Ω', (stashSize 4 α (f ω') s : ℝ) ≤
          overflowD 4 (treeDepth (2 ^ treeDepth N))
            (targetLoads (fun i => i) (g ω') (2 ^ treeDepth N)) := by
  obtain ⟨Ω,inst,ne,f,g,hf,hg,le⟩ := FullScan.overflow_coupling N s (2^treeDepth N) α
    (by positivity) (Nat.le_pow_clog (by decide) N)
    (by simp [treeDepth,Nat.clog_pow 2 _ (by decide)])
  exact ⟨Ω,inst,ne,f,g,hf,hg,fun z => (pack (f z)).trans (le z 4)⟩

end PathORAMCap
end


section
set_option autoImplicit false
set_option linter.deprecated false
open scoped ENNReal BigOperators
namespace PathORAMCap
namespace MomentAtoms

private def val (a : Array ℕ) (i : ℕ) := a[i]?.getD 0
private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n
private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) :
    accum f n = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [accum,Finset.sum_range_succ, *]

private abbrev D : ℕ := 1099511627776
private noncomputable def weight (k : ℕ) := ENNReal.ofReal ((k:ℝ)/D)
private def Lower (a : Array ℕ) (p : PMF ℕ) := ∀ i, weight (val a i) ≤ p i

private def allChecks (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
private theorem checked {n : ℕ} {f : ℕ → Bool} (h : allChecks n f=true) {k : ℕ} (hk : k<n) :
    f k=true := by simpa [allChecks,List.all_eq_true] using (show f k = true from
      List.all_eq_true.mp h k (List.mem_range.mpr hk))

private theorem lower_of_entries {a : Array ℕ} {p : PMF ℕ}
    (h : ∀ k<a.size, weight (val a k) ≤ p k) : Lower a p := by
  intro k; by_cases hk : k<a.size
  · exact h k hk
  · simp [val,Array.getElem?_eq_none (by omega : a.size ≤ k),weight]

private noncomputable def addLaw (p q : PMF ℕ) :=
  p.bind fun a => q.bind fun b => PMF.pure (a+b)

private theorem addLaw_lower (p q : PMF ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p i*q (k-i) ≤ addLaw p q k := by
  unfold addLaw
  rw [PMF.bind_apply]
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (k+1)))
  apply Finset.sum_le_sum; intro i hi
  have h : i ≤ k := by simpa using hi
  apply mul_le_mul_of_nonneg_left _ (zero_le); rw [PMF.bind_apply]
  apply le_trans _ (ENNReal.le_tsum (k-i))
  simp [PMF.pure_apply,show i+(k-i)=k by omega]

private def convOK (a b c : Array ℕ) := allChecks c.size fun k =>
  decide (val c k * D ≤ accum (fun i => val a i * val b (k-i)) (k+1))

private theorem conv_lower (a b c : Array ℕ) (p q : PMF ℕ) (ha : Lower a p) (hb : Lower b q)
    (hc : convOK a b c=true) : Lower c (addLaw p q) := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  rw [accum_eq] at h
  apply le_trans _ (addLaw_lower p q k)
  calc
    weight (val c k) ≤ ∑ i ∈ Finset.range (k+1), weight (val a i)*weight (val b (k-i)) := by
      have prod (i : ℕ) : weight (val a i)*weight (val b (k-i)) =
          ENNReal.ofReal (((val a i:ℝ)/D)*((val b (k-i):ℝ)/D)) := by
        unfold weight; rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (val a i:ℝ)/D)]
      simp_rw [prod]
      unfold weight
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have eq (i : ℕ) : ((val a i:ℝ)/D)*((val b (k-i):ℝ)/D) =
          ((val a i:ℝ)*(val b (k-i):ℝ))/(D*D) := by ring
      simp_rw [eq]; rw [← Finset.sum_div]
      have bound : (val c k : ℝ)*D ≤ ∑ i ∈ Finset.range (k+1), (val a i:ℝ)*(val b (k-i):ℝ) := by exact_mod_cast h
      norm_num at bound ⊢; linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hb _) (zero_le) (zero_le)

private theorem next_law (Z h : ℕ) : QLaw Z (h+1) =
    (addLaw geomHalf (addLaw (QLaw Z h) (QLaw Z h))).map (fun n => n-Z) := by
  simp [QLaw,addLaw,PMF.map_bind,PMF.bind_bind,Nat.add_assoc,PMF.pure_map]

private def cutOK (a b : Array ℕ) (Z : ℕ) := allChecks b.size fun k =>
  decide (val b k ≤ if k=0 then accum (val a) (Z+1) else val a (k+Z))

private theorem cut_lower (a b : Array ℕ) (p : PMF ℕ) (Z : ℕ) (ha : Lower a p)
    (hc : cutOK a b Z=true) : Lower b (p.map (fun i => i-Z)) := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  change weight (val b k) ≤ (p.bind fun i => PMF.pure (i-Z)) k
  rw [PMF.bind_apply]
  cases k with
  | zero =>
    simp only [if_pos rfl,accum_eq] at h
    apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (Z+1)))
    calc
      weight (val b 0) ≤ ∑ i ∈ Finset.range (Z+1), weight (val a i) := by
        simp_rw [weight]; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_div]
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast h
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro i hi
        have hh : i-Z=0 := by simp at hi; omega
        simpa [PMF.pure_apply,hh] using ha i
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false] at h
    apply le_trans _ (ENNReal.le_tsum (k+1+Z))
    simp only [Nat.add_sub_cancel,PMF.pure_apply_self,mul_one]
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))).trans (ha _)


private def geomOK (a : Array ℕ) := allChecks a.size fun k => decide (val a k*2^(k+1)≤D)

private theorem geom_lower (a : Array ℕ) (hc : geomOK a=true) : Lower a geomHalf := by
  apply lower_of_entries; intro k hk
  have h := of_decide_eq_true (checked hc hk)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ k)
  apply ENNReal.ofReal_le_ofReal
  have hr : (val a k:ℝ)*2^(k+1) ≤ D := by exact_mod_cast h
  have e : ProbabilityTheory.geometricPMFReal (1/2) k = 1/(2:ℝ)^(k+1) := by
    simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]
  rw [e,div_le_div_iff₀ (by norm_num : (0:ℝ)<D) (by positivity)]
  simpa using hr


private theorem atom_upper (a : Array ℕ) (p : PMF ℕ) (ok : Lower a p) (k u : ℕ)
    (hk : k < a.size)
    (cert : D ≤ u + accum (fun j => if j=k then 0 else val a j) a.size) :
    p k ≤ weight u := by
  let s := Finset.range a.size
  have hmem : k ∈ s := Finset.mem_range.mpr hk
  have cap : ∑ j ∈ s, (p j).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun j _ => p.apply_ne_top j)]
    have ht := ENNReal.sum_le_tsum (f:=fun j => p j) s
    rw [p.tsum_coe] at ht
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) ht
  have lower (j) : (val a j:ℝ)/D ≤ (p j).toReal := by
    have t := ENNReal.toReal_mono (p.apply_ne_top j) (ok j)
    change (ENNReal.ofReal ((val a j:ℝ)/D)).toReal ≤ _ at t
    rwa [ENNReal.toReal_ofReal (by positivity)] at t
  have bound : ∑ j ∈ s, (if j=k then (p k).toReal else (val a j:ℝ)/D) ≤ 1 := by
    apply le_trans _ cap
    apply Finset.sum_le_sum; intro j _
    split <;> simp_all
  have eq (j) : (if j=k then (p k).toReal else (val a j:ℝ)/D) =
      (if j=k then (p k).toReal else 0) + ((if j=k then 0 else val a j : ℕ):ℝ)/D := by
    split <;> simp_all
  simp_rw [eq] at bound
  rw [Finset.sum_add_distrib,← Finset.sum_div] at bound
  simp only [Finset.sum_ite_eq',hmem,if_true] at bound
  rw [accum_eq] at cert
  have realcert : (D:ℝ) ≤ u + ∑ j ∈ s, ((if j=k then 0 else val a j : ℕ):ℝ) := by
    exact_mod_cast cert
  apply (ENNReal.toReal_le_toReal (p.apply_ne_top k) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num only [D,Nat.cast_ofNat] at bound realcert ⊢
  linarith only [bound,realcert]

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def geom : Array ℕ := #[
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296,
  2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216,
  8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536,
  32768, 16384, 8192, 4096, 2048, 1024, 512, 256,
  128, 64, 32, 16, 8, 4, 2, 1
]

private theorem geomCheck : geomOK geom=true := by decide +kernel

private def p0 : Array ℕ := #[
  1099511627776
]

private theorem p0_ok : Lower p0 (QLaw 4 0) := by
  apply lower_of_entries; intro i hi
  have hi0 : i<1 := hi
  obtain rfl : i=0 := by omega
  norm_num [weight,val,p0,QLaw,PMF.pure_apply]

private def c0 : Array ℕ := #[
  1099511627776, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t0 : Array ℕ := #[
  549755813888, 274877906944, 137438953472, 68719476736, 34359738368, 17179869184, 8589934592, 4294967296,
  2147483648, 1073741824, 536870912, 268435456, 134217728, 67108864, 33554432, 16777216,
  8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536,
  32768, 16384, 8192, 4096, 2048, 1024, 512, 256,
  128, 64, 32, 16, 8, 4, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p1 : Array ℕ := #[
  1065151889408, 17179869184, 8589934592, 4294967296, 2147483648, 1073741824, 536870912, 268435456,
  134217728, 67108864, 33554432, 16777216, 8388608, 4194304, 2097152, 1048576,
  524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096,
  2048, 1024, 512, 256, 128, 64, 32, 16,
  8, 4, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc0 : convOK p0 p0 c0=true := by decide +kernel

private theorem tc0 : convOK geom c0 t0=true := by decide +kernel

private theorem pc0 : cutOK t0 p1 4=true := by decide +kernel

private theorem p1_ok : Lower p1 (QLaw 4 1) := by
  rw [show 1= 0+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc0
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p0_ok p0_ok cc0) tc0

private def c1 : Array ℕ := #[
  1031865892864, 33285996544, 16911433728, 8589934592, 4362076160, 2214592512, 1124073472, 570425344,
  289406976, 146800640, 74448896, 37748736, 19136512, 9699328, 4915200, 2490368,
  1261568, 638976, 323584, 163840, 82944, 41984, 21248, 10752,
  5440, 2752, 1392, 704, 356, 180, 91, 46,
  23, 11, 5, 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t1 : Array ℕ := #[
  515932946432, 274609471488, 145760452608, 77175193600, 40768634880, 21491613696, 11307843584, 5939134464,
  3114270720, 1630535680, 852492288, 445120512, 232128512, 120913920, 62914560, 32702464,
  16982016, 8810496, 4567040, 2365440, 1224192, 633088, 327168, 168960,
  87200, 44976, 23184, 11944, 6150, 3165, 1628, 837,
  430, 220, 112, 57, 28, 14, 7, 3,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p2 : Array ℕ := #[
  1054246699008, 21491613696, 11307843584, 5939134464, 3114270720, 1630535680, 852492288, 445120512,
  232128512, 120913920, 62914560, 32702464, 16982016, 8810496, 4567040, 2365440,
  1224192, 633088, 327168, 168960, 87200, 44976, 23184, 11944,
  6150, 3165, 1628, 837, 430, 220, 112, 57,
  28, 14, 7, 3, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc1 : convOK p1 p1 c1=true := by decide +kernel

private theorem tc1 : convOK geom c1 t1=true := by decide +kernel

private theorem pc1 : cutOK t1 p2 4=true := by decide +kernel

private theorem p2_ok : Lower p2 (QLaw 4 2) := by
  rw [show 2= 1+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc1
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p1_ok p1_ok cc1) tc1

private def c2 : Array ℕ := #[
  1010845246464, 41213684736, 22104725760, 11831319552, 6320596864, 3370726272, 1794673824, 954100288,
  506516220, 268548804, 142206447, 75216600, 39740703, 20975447, 11060245, 5826639,
  3066841, 1612883, 847558, 445048, 233523, 122448, 64163, 33600,
  17584, 9197, 4807, 2511, 1311, 682, 354, 183,
  93, 47, 24, 11, 5, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t2 : Array ℕ := #[
  505422623232, 273318153984, 147711439872, 79771379712, 43045988288, 23208357280, 12501515552, 6727807920,
  3617162070, 1942855437, 1042530942, 558873771, 299307237, 160141342, 85600793, 45713716,
  24390278, 13001580, 6924569, 3684808, 1959165, 1040806, 552484, 293042,
  155313, 82255, 43531, 23021, 12166, 6424, 3389, 1786,
  939, 493, 258, 134, 69, 35, 17, 8,
  3, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p3 : Array ℕ := #[
  1049269585088, 23208357280, 12501515552, 6727807920, 3617162070, 1942855437, 1042530942, 558873771,
  299307237, 160141342, 85600793, 45713716, 24390278, 13001580, 6924569, 3684808,
  1959165, 1040806, 552484, 293042, 155313, 82255, 43531, 23021,
  12166, 6424, 3389, 1786, 939, 493, 258, 134,
  69, 35, 17, 8, 3, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc2 : convOK p2 p2 c2=true := by decide +kernel

private theorem tc2 : convOK geom c2 t2=true := by decide +kernel

private theorem pc2 : cutOK t2 p3 4=true := by decide +kernel

private theorem p3_ok : Lower p3 (QLaw 4 3) := by
  rw [show 3= 2+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc2
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p2_ok p2_ok cc2) tc2

private def c3 : Array ℕ := #[
  1001323346091, 44295708746, 24350399980, 13368524131, 7329915133, 4013846234, 2195225896, 1199130364,
  654237425, 356533216, 194077188, 105529362, 57320623, 31102951, 16860074, 9130578,
  4940050, 2670372, 1442222, 778260, 419624, 226074, 121704, 65468,
  35192, 18901, 10143, 5438, 2911, 1556, 830, 440,
  232, 121, 62, 31, 14, 6, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t3 : Array ℕ := #[
  500661673045, 272478690895, 148414545437, 80891534784, 44110724958, 24062285596, 13128755746, 7163943055,
  3909090240, 2132811728, 1163444458, 634486910, 345903766, 188503358, 102681716, 55906147,
  30423098, 16546735, 8994478, 4886369, 2652996, 1439535, 780619, 423043,
  229117, 124009, 67076, 36257, 19584, 10570, 5700, 3070,
  1651, 886, 474, 252, 133, 69, 35, 18,
  8, 4, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p4 : Array ℕ := #[
  1046557169119, 24062285596, 13128755746, 7163943055, 3909090240, 2132811728, 1163444458, 634486910,
  345903766, 188503358, 102681716, 55906147, 30423098, 16546735, 8994478, 4886369,
  2652996, 1439535, 780619, 423043, 229117, 124009, 67076, 36257,
  19584, 10570, 5700, 3070, 1651, 886, 474, 252,
  133, 69, 35, 18, 8, 4, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc3 : convOK p3 p3 c3=true := by decide +kernel

private theorem tc3 : convOK geom c3 t3=true := by decide +kernel

private theorem pc3 : cutOK t3 p4 4=true := by decide +kernel

private theorem p4_ok : Lower p4 (QLaw 4 4) := by
  rw [show 4= 3+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc3
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p3_ok p3_ok cc3) tc3

private def c4 : Array ℕ := #[
  996153092486, 45806805239, 25519494086, 14212462399, 7911966118, 4402363099, 2448203293, 1360654316,
  755734953, 419468056, 232661976, 128955907, 71423461, 39529462, 21861477, 12081376,
  6671637, 3681540, 2030065, 1118606, 615935, 338911, 186350, 102392,
  56219, 30844, 16908, 9259, 5065, 2766, 1507, 818,
  442, 236, 125, 66, 33, 17, 9, 4,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t4 : Array ℕ := #[
  498076546243, 271941675741, 148730584913, 81471523656, 44691744887, 24547053993, 13497628643, 7429141479,
  4092438216, 2255953136, 1244307556, 686631731, 379027596, 209278529, 115570003, 63825689,
  35248663, 19465101, 10747583, 5933094, 3274514, 1806712, 996531, 549461,
  302840, 166842, 91875, 50567, 27816, 15291, 8399, 4608,
  2525, 1380, 752, 409, 221, 119, 64, 34,
  17, 8, 4, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p5 : Array ℕ := #[
  1044912075440, 24547053993, 13497628643, 7429141479, 4092438216, 2255953136, 1244307556, 686631731,
  379027596, 209278529, 115570003, 63825689, 35248663, 19465101, 10747583, 5933094,
  3274514, 1806712, 996531, 549461, 302840, 166842, 91875, 50567,
  27816, 15291, 8399, 4608, 2525, 1380, 752, 409,
  221, 119, 64, 34, 17, 8, 4, 2,
  1, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc4 : convOK p4 p4 c4=true := by decide +kernel

private theorem tc4 : convOK geom c4 t4=true := by decide +kernel

private theorem pc4 : cutOK t4 p5 4=true := by decide +kernel

private theorem p5_ok : Lower p5 (QLaw 4 5) := by
  rw [show 5= 4+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc4
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p4_ok p4_ok cc4) tc4

private def c5 : Array ℕ := #[
  993023827868, 46656192596, 26202749884, 14723130626, 8275846332, 4652985386, 2616440319, 1471320851,
  827338808, 465162991, 261482701, 146950419, 82559333, 46367059, 26030607, 14607513,
  8193580, 4593743, 2574227, 1441807, 807125, 451587, 252524, 141127,
  78824, 43996, 24538, 13673, 7611, 4228, 2344, 1298,
  715, 393, 216, 118, 62, 32, 17, 9,
  4, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t5 : Array ℕ := #[
  496511913934, 271584053265, 148893401574, 81808266100, 45042056216, 24847520801, 13731980560, 7601650705,
  4214494756, 2339828873, 1300655787, 723803103, 403181218, 224774138, 125402372, 70004942,
  39099261, 21846502, 12210364, 6826085, 3816605, 2134096, 1193310, 667218,
  373021, 208508, 116523, 65098, 36354, 20291, 11317, 6307,
  3511, 1952, 1084, 601, 331, 181, 99, 54,
  28, 14, 7, 3, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def p6 : Array ℕ := #[
  1043839691089, 24847520801, 13731980560, 7601650705, 4214494756, 2339828873, 1300655787, 723803103,
  403181218, 224774138, 125402372, 70004942, 39099261, 21846502, 12210364, 6826085,
  3816605, 2134096, 1193310, 667218, 373021, 208508, 116523, 65098,
  36354, 20291, 11317, 6307, 3511, 1952, 1084, 601,
  331, 181, 99, 54, 28, 14, 7, 3,
  1, 0, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc5 : convOK p5 p5 c5=true := by decide +kernel

private theorem tc5 : convOK geom c5 t5=true := by decide +kernel

private theorem pc5 : cutOK t5 p6 4=true := by decide +kernel

private theorem p6_ok : Lower p6 (QLaw 4 6) := by
  rw [show 6= 5+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc5
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p5_ok p5_ok cc5) tc5

private def c6 : Array ℕ := #[
  990986610024, 47178816088, 26634890656, 15054157113, 8517277316, 4823071710, 2733178895, 1549815498,
  879243808, 499010271, 283294202, 160862488, 91353504, 51882016, 29464615, 16732126,
  9500464, 5393381, 3061130, 1736958, 985301, 558733, 316724, 179464,
  101642, 57534, 32544, 18396, 10389, 5861, 3303, 1859,
  1042, 581, 324, 180, 97, 52, 27, 13,
  6, 2, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t6 : Array ℕ := #[
  495493305012, 271336060550, 148985475603, 82019816358, 45268546837, 25045809273, 13889494084, 7719654791,
  4299449299, 2399229785, 1341261993, 751062240, 421207872, 236544944, 133004779, 74868452,
  42184458, 23788919, 13425024, 7580991, 4283146, 2420939, 1368831, 774147,
  437894, 247714, 140129, 79262, 44825, 25343, 14323, 8091,
  4566, 2573, 1448, 814, 455, 253, 140, 76,
  40, 21, 11, 5, 2, 1, 0, 0,
  0, 0, 0, 0, 0
]

private def p7 : Array ℕ := #[
  1043103204360, 25045809273, 13889494084, 7719654791, 4299449299, 2399229785, 1341261993, 751062240,
  421207872, 236544944, 133004779, 74868452, 42184458, 23788919, 13425024, 7580991,
  4283146, 2420939, 1368831, 774147, 437894, 247714, 140129, 79262,
  44825, 25343, 14323, 8091, 4566, 2573, 1448, 814,
  455, 253, 140, 76, 40, 21, 11, 5,
  2, 1, 0, 0, 0, 0, 0, 0,
  0
]

private theorem cc6 : convOK p6 p6 c6=true := by decide +kernel

private theorem tc6 : convOK geom c6 t6=true := by decide +kernel

private theorem pc6 : cutOK t6 p7 4=true := by decide +kernel

private theorem p7_ok : Lower p7 (QLaw 4 7) := by
  rw [show 7= 6+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc6
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p6_ok p6_ok cc6) tc6

private def c7 : Array ℕ := #[
  989588711441, 47521760113, 26924357493, 15280002605, 8684898357, 4943193859, 2817030772, 1607154942,
  917803028, 524581268, 300051971, 171732523, 98341339, 56338533, 32286603, 18507646,
  10611080, 6084399, 3488977, 2000669, 1147162, 657693, 377001, 216053,
  123780, 70890, 40583, 23221, 13276, 7582, 4325, 2465,
  1400, 792, 447, 249, 136, 74, 40, 20,
  10, 5, 2, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t7 : Array ℕ := #[
  494794355720, 271158057916, 149041207704, 82160605154, 45422751755, 25182972807, 14000001789, 7803578365,
  4360690696, 2442635982, 1371343976, 771538249, 434939794, 245639163, 138962883, 78735264,
  44673172, 25378785, 14433881, 8217275, 4682218, 2669955, 1523478, 869765,
  496772, 283831, 162207, 92714, 52995, 30288, 17306, 9885,
  5642, 3217, 1832, 1040, 588, 331, 185, 102,
  55, 30, 16, 8, 4, 2, 1, 0,
  0, 0, 0, 0, 0
]

private def p8 : Array ℕ := #[
  1042576978249, 25182972807, 14000001789, 7803578365, 4360690696, 2442635982, 1371343976, 771538249,
  434939794, 245639163, 138962883, 78735264, 44673172, 25378785, 14433881, 8217275,
  4682218, 2669955, 1523478, 869765, 496772, 283831, 162207, 92714,
  52995, 30288, 17306, 9885, 5642, 3217, 1832, 1040,
  588, 331, 185, 102, 55, 30, 16, 8,
  4, 2, 1, 0, 0, 0, 0, 0,
  0
]

private theorem cc7 : convOK p7 p7 c7=true := by decide +kernel

private theorem tc7 : convOK geom c7 t7=true := by decide +kernel

private theorem pc7 : cutOK t7 p8 4=true := by decide +kernel

private theorem p8_ok : Lower p8 (QLaw 4 8) := by
  rw [show 8= 7+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc7
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p7_ok p7_ok cc7) tc7

private def c8 : Array ℕ := #[
  988590505198, 47757908200, 27126899331, 15440296584, 8805496792, 5030781371, 2878991089, 1650093388,
  947067335, 544251307, 313118264, 180324134, 103940457, 59958696, 34610739, 19990234,
  11551360, 6677581, 3861365, 2233391, 1291992, 747475, 432462, 250198,
  144734, 83707, 48397, 27972, 16156, 9324, 5376, 3093,
  1774, 1015, 578, 326, 182, 102, 56, 30,
  16, 8, 4, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t8 : Array ℕ := #[
  494295252599, 271026580399, 149076739865, 82258518224, 45532007508, 25281394439, 14080192764, 7865143076,
  4406105205, 2475178256, 1394148260, 787236197, 445588327, 252773511, 143692125, 81841179,
  46696269, 26686925, 15274145, 8753768, 5022880, 2885177, 1658819, 954508,
  549621, 316664, 182530, 105251, 60703, 35013, 20194, 11643,
  6708, 3861, 2219, 1272, 727, 414, 235, 132,
  73, 40, 22, 11, 5, 2, 1, 0,
  0, 0, 0, 0, 0
]

private def p9 : Array ℕ := #[
  1042189098595, 25281394439, 14080192764, 7865143076, 4406105205, 2475178256, 1394148260, 787236197,
  445588327, 252773511, 143692125, 81841179, 46696269, 26686925, 15274145, 8753768,
  5022880, 2885177, 1658819, 954508, 549621, 316664, 182530, 105251,
  60703, 35013, 20194, 11643, 6708, 3861, 2219, 1272,
  727, 414, 235, 132, 73, 40, 22, 11,
  5, 2, 1, 0, 0, 0, 0, 0,
  0
]

private theorem cc8 : convOK p8 p8 c8=true := by decide +kernel

private theorem tc8 : convOK geom c8 t8=true := by decide +kernel

private theorem pc8 : cutOK t8 p9 4=true := by decide +kernel

private theorem p9_ok : Lower p9 (QLaw 4 9) := by
  rw [show 9= 8+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc8
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p8_ok p8_ok cc8) tc8

private def c9 : Array ℕ := #[
  987855052908, 47926721311, 27273559421, 15557695005, 8894789990, 5096333570, 2925864691, 1682930141,
  969692545, 559627370, 323446412, 187191923, 108467061, 62918932, 36533099, 21230725,
  12347250, 7185538, 4183996, 2437402, 1420465, 828065, 482827, 281567,
  164207, 95758, 55834, 32544, 18958, 11035, 6416, 3723,
  2156, 1246, 718, 411, 233, 131, 74, 39,
  20, 10, 5, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t9 : Array ℕ := #[
  493927526454, 270927123882, 149100341651, 82329018328, 45611904159, 25354118864, 14139991777, 7911460959,
  4440576752, 2500102061, 1411774236, 799483079, 453975070, 258447001, 147490050, 84360387,
  48353818, 27769678, 15976837, 9207119, 5313792, 3070928, 1776877, 1029222,
  596714, 346236, 201035, 116789, 67873, 39454, 22935, 13329,
  7742, 4494, 2606, 1508, 870, 500, 287, 163,
  91, 50, 27, 14, 7, 3, 1, 0,
  0, 0, 0, 0, 0
]

private def p10 : Array ℕ := #[
  1041895914474, 25354118864, 14139991777, 7911460959, 4440576752, 2500102061, 1411774236, 799483079,
  453975070, 258447001, 147490050, 84360387, 48353818, 27769678, 15976837, 9207119,
  5313792, 3070928, 1776877, 1029222, 596714, 346236, 201035, 116789,
  67873, 39454, 22935, 13329, 7742, 4494, 2606, 1508,
  870, 500, 287, 163, 91, 50, 27, 14,
  7, 3, 1, 0, 0, 0, 0, 0,
  0
]

private theorem cc9 : convOK p9 p9 c9=true := by decide +kernel

private theorem tc9 : convOK geom c9 t9=true := by decide +kernel

private theorem pc9 : cutOK t9 p10 4=true := by decide +kernel

private theorem p10_ok : Lower p10 (QLaw 4 10) := by
  rw [show 10= 9+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc9
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p9_ok p9_ok cc9) tc9

private def c10 : Array ℕ := #[
  987299332880, 48051065931, 27382730577, 15645902536, 8962481990, 5146468587, 2962033285, 1708495470,
  987467968, 571818942, 331712010, 192740140, 112158857, 65356519, 38131465, 22272277,
  13022125, 7620560, 4463067, 2615639, 1533830, 899892, 528174, 310094,
  182092, 106935, 62795, 36866, 21633, 12687, 7435, 4351,
  2540, 1479, 860, 497, 284, 161, 90, 49,
  26, 13, 6, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t10 : Array ℕ := #[
  493649666440, 270850366185, 149116548381, 82381225458, 45671853724, 25409161155, 14185597220, 7947046345,
  4467257156, 2519538049, 1425625029, 809182584, 460670720, 263013619, 150572542, 86422409,
  49722267, 28671413, 16567240, 9591439, 5562634, 3231263, 1879718, 1094906,
  638499, 372717, 217756, 127311, 74472, 43579, 25507, 14929,
  8734, 5106, 2983, 1740, 1012, 586, 338, 193,
  109, 61, 33, 17, 9, 4, 2, 1,
  0, 0, 0, 0, 0
]

private def p11 : Array ℕ := #[
  1041669660188, 25409161155, 14185597220, 7947046345, 4467257156, 2519538049, 1425625029, 809182584,
  460670720, 263013619, 150572542, 86422409, 49722267, 28671413, 16567240, 9591439,
  5562634, 3231263, 1879718, 1094906, 638499, 372717, 217756, 127311,
  74472, 43579, 25507, 14929, 8734, 5106, 2983, 1740,
  1012, 586, 338, 193, 109, 61, 33, 17,
  9, 4, 2, 1, 0, 0, 0, 0,
  0
]

private theorem cc10 : convOK p10 p10 c10=true := by decide +kernel

private theorem tc10 : convOK geom c10 t10=true := by decide +kernel

private theorem pc10 : cutOK t10 p11 4=true := by decide +kernel

private theorem p11_ok : Lower p11 (QLaw 4 11) := by
  rw [show 11= 10+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc10
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p10_ok p10_ok cc10) tc10

private def c11 : Array ℕ := #[
  986870582852, 48144924705, 27465865006, 15713596788, 9014819823, 5185518964, 2990415253, 1728708475,
  1001629760, 581607736, 338401104, 197266205, 115195043, 67377769, 39467889, 23150472,
  13595978, 7993622, 4704452, 2771138, 1633591, 963646, 568767, 335850,
  198379, 117202, 69249, 40913, 24163, 14263, 8414, 4958,
  2915, 1709, 999, 580, 334, 192, 107, 59,
  32, 16, 9, 4, 1, 0, 0, 0,
  0, 0, 0, 0, 0
]

private def t11 : Array ℕ := #[
  493435291426, 270790108065, 149127986535, 82420791661, 45717805742, 25451662353, 14221038803, 7974873639,
  4488251699, 2534929717, 1436665410, 816965807, 466080425, 266729097, 153098493, 88124482,
  50860230, 29426926, 17065689, 9918413, 5776002, 3369824, 1969295, 1152572,
  675475, 396338, 232793, 136853, 80508, 47385, 27899, 16428,
  9671, 5690, 3344, 1962, 1148, 670, 388, 223,
  127, 71, 40, 22, 11, 5, 2, 1,
  0, 0, 0, 0, 0
]

private def p12 : Array ℕ := #[
  1041491983429, 25451662353, 14221038803, 7974873639, 4488251699, 2534929717, 1436665410, 816965807,
  466080425, 266729097, 153098493, 88124482, 50860230, 29426926, 17065689, 9918413,
  5776002, 3369824, 1969295, 1152572, 675475, 396338, 232793, 136853,
  80508, 47385, 27899, 16428, 9671, 5690, 3344, 1962,
  1148, 670, 388, 223, 127, 71, 40, 22,
  11, 5, 2, 1, 0, 0, 0, 0,
  0
]

private theorem cc11 : convOK p11 p11 c11=true := by decide +kernel

private theorem tc11 : convOK geom c11 t11=true := by decide +kernel

private theorem pc11 : cutOK t11 p12 4=true := by decide +kernel

private theorem p12_ok : Lower p12 (QLaw 4 12) := by
  rw [show 12= 11+1 by rfl,next_law]
  apply cut_lower _ _ _ _ _ pc11
  exact conv_lower _ _ _ _ _ (geom_lower _ geomCheck) (conv_lower _ _ _ _ _ p11_ok p11_ok cc11) tc11

theorem atom0_0 : QLaw 4 0 0 ≤ ENNReal.ofReal (1099511627776/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom0_1 : QLaw 4 0 1 ≤ ENNReal.ofReal (0/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom0_2 : QLaw 4 0 2 ≤ ENNReal.ofReal (0/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom0_3 : QLaw 4 0 3 ≤ ENNReal.ofReal (0/1099511627776) := by norm_num [QLaw,PMF.pure_apply]
theorem atom1_0 : QLaw 4 1 0 ≤ ENNReal.ofReal (1065151889409/1099511627776) := atom_upper p1 _ p1_ok 0 1065151889409 (by decide) (by decide +kernel)
theorem atom1_1 : QLaw 4 1 1 ≤ ENNReal.ofReal (17179869185/1099511627776) := atom_upper p1 _ p1_ok 1 17179869185 (by decide) (by decide +kernel)
theorem atom1_2 : QLaw 4 1 2 ≤ ENNReal.ofReal (8589934593/1099511627776) := atom_upper p1 _ p1_ok 2 8589934593 (by decide) (by decide +kernel)
theorem atom1_3 : QLaw 4 1 3 ≤ ENNReal.ofReal (4294967297/1099511627776) := atom_upper p1 _ p1_ok 3 4294967297 (by decide) (by decide +kernel)
theorem atom2_0 : QLaw 4 2 0 ≤ ENNReal.ofReal (1054246699020/1099511627776) := atom_upper p2 _ p2_ok 0 1054246699020 (by decide) (by decide +kernel)
theorem atom2_1 : QLaw 4 2 1 ≤ ENNReal.ofReal (21491613708/1099511627776) := atom_upper p2 _ p2_ok 1 21491613708 (by decide) (by decide +kernel)
theorem atom2_2 : QLaw 4 2 2 ≤ ENNReal.ofReal (11307843596/1099511627776) := atom_upper p2 _ p2_ok 2 11307843596 (by decide) (by decide +kernel)
theorem atom2_3 : QLaw 4 2 3 ≤ ENNReal.ofReal (5939134476/1099511627776) := atom_upper p2 _ p2_ok 3 5939134476 (by decide) (by decide +kernel)
theorem atom3_0 : QLaw 4 3 0 ≤ ENNReal.ofReal (1049269585142/1099511627776) := atom_upper p3 _ p3_ok 0 1049269585142 (by decide) (by decide +kernel)
theorem atom3_1 : QLaw 4 3 1 ≤ ENNReal.ofReal (23208357334/1099511627776) := atom_upper p3 _ p3_ok 1 23208357334 (by decide) (by decide +kernel)
theorem atom3_2 : QLaw 4 3 2 ≤ ENNReal.ofReal (12501515606/1099511627776) := atom_upper p3 _ p3_ok 2 12501515606 (by decide) (by decide +kernel)
theorem atom3_3 : QLaw 4 3 3 ≤ ENNReal.ofReal (6727807974/1099511627776) := atom_upper p3 _ p3_ok 3 6727807974 (by decide) (by decide +kernel)
theorem atom4_0 : QLaw 4 4 0 ≤ ENNReal.ofReal (1046557169267/1099511627776) := atom_upper p4 _ p4_ok 0 1046557169267 (by decide) (by decide +kernel)
theorem atom4_1 : QLaw 4 4 1 ≤ ENNReal.ofReal (24062285744/1099511627776) := atom_upper p4 _ p4_ok 1 24062285744 (by decide) (by decide +kernel)
theorem atom4_2 : QLaw 4 4 2 ≤ ENNReal.ofReal (13128755894/1099511627776) := atom_upper p4 _ p4_ok 2 13128755894 (by decide) (by decide +kernel)
theorem atom4_3 : QLaw 4 4 3 ≤ ENNReal.ofReal (7163943203/1099511627776) := atom_upper p4 _ p4_ok 3 7163943203 (by decide) (by decide +kernel)
theorem atom5_0 : QLaw 4 5 0 ≤ ENNReal.ofReal (1044912075772/1099511627776) := atom_upper p5 _ p5_ok 0 1044912075772 (by decide) (by decide +kernel)
theorem atom5_1 : QLaw 4 5 1 ≤ ENNReal.ofReal (24547054325/1099511627776) := atom_upper p5 _ p5_ok 1 24547054325 (by decide) (by decide +kernel)
theorem atom5_2 : QLaw 4 5 2 ≤ ENNReal.ofReal (13497628975/1099511627776) := atom_upper p5 _ p5_ok 2 13497628975 (by decide) (by decide +kernel)
theorem atom5_3 : QLaw 4 5 3 ≤ ENNReal.ofReal (7429141811/1099511627776) := atom_upper p5 _ p5_ok 3 7429141811 (by decide) (by decide +kernel)
theorem atom6_0 : QLaw 4 6 0 ≤ ENNReal.ofReal (1043839691795/1099511627776) := atom_upper p6 _ p6_ok 0 1043839691795 (by decide) (by decide +kernel)
theorem atom6_1 : QLaw 4 6 1 ≤ ENNReal.ofReal (24847521507/1099511627776) := atom_upper p6 _ p6_ok 1 24847521507 (by decide) (by decide +kernel)
theorem atom6_2 : QLaw 4 6 2 ≤ ENNReal.ofReal (13731981266/1099511627776) := atom_upper p6 _ p6_ok 2 13731981266 (by decide) (by decide +kernel)
theorem atom6_3 : QLaw 4 6 3 ≤ ENNReal.ofReal (7601651411/1099511627776) := atom_upper p6 _ p6_ok 3 7601651411 (by decide) (by decide +kernel)
theorem atom7_0 : QLaw 4 7 0 ≤ ENNReal.ofReal (1043103205823/1099511627776) := atom_upper p7 _ p7_ok 0 1043103205823 (by decide) (by decide +kernel)
theorem atom7_1 : QLaw 4 7 1 ≤ ENNReal.ofReal (25045810736/1099511627776) := atom_upper p7 _ p7_ok 1 25045810736 (by decide) (by decide +kernel)
theorem atom7_2 : QLaw 4 7 2 ≤ ENNReal.ofReal (13889495547/1099511627776) := atom_upper p7 _ p7_ok 2 13889495547 (by decide) (by decide +kernel)
theorem atom7_3 : QLaw 4 7 3 ≤ ENNReal.ofReal (7719656254/1099511627776) := atom_upper p7 _ p7_ok 3 7719656254 (by decide) (by decide +kernel)
theorem atom8_0 : QLaw 4 8 0 ≤ ENNReal.ofReal (1042576981228/1099511627776) := atom_upper p8 _ p8_ok 0 1042576981228 (by decide) (by decide +kernel)
theorem atom8_1 : QLaw 4 8 1 ≤ ENNReal.ofReal (25182975786/1099511627776) := atom_upper p8 _ p8_ok 1 25182975786 (by decide) (by decide +kernel)
theorem atom8_2 : QLaw 4 8 2 ≤ ENNReal.ofReal (14000004768/1099511627776) := atom_upper p8 _ p8_ok 2 14000004768 (by decide) (by decide +kernel)
theorem atom8_3 : QLaw 4 8 3 ≤ ENNReal.ofReal (7803581344/1099511627776) := atom_upper p8 _ p8_ok 3 7803581344 (by decide) (by decide +kernel)
theorem atom9_0 : QLaw 4 9 0 ≤ ENNReal.ofReal (1042189104605/1099511627776) := atom_upper p9 _ p9_ok 0 1042189104605 (by decide) (by decide +kernel)
theorem atom9_1 : QLaw 4 9 1 ≤ ENNReal.ofReal (25281400449/1099511627776) := atom_upper p9 _ p9_ok 1 25281400449 (by decide) (by decide +kernel)
theorem atom9_2 : QLaw 4 9 2 ≤ ENNReal.ofReal (14080198774/1099511627776) := atom_upper p9 _ p9_ok 2 14080198774 (by decide) (by decide +kernel)
theorem atom9_3 : QLaw 4 9 3 ≤ ENNReal.ofReal (7865149086/1099511627776) := atom_upper p9 _ p9_ok 3 7865149086 (by decide) (by decide +kernel)
theorem atom10_0 : QLaw 4 10 0 ≤ ENNReal.ofReal (1041895926541/1099511627776) := atom_upper p10 _ p10_ok 0 1041895926541 (by decide) (by decide +kernel)
theorem atom10_1 : QLaw 4 10 1 ≤ ENNReal.ofReal (25354130931/1099511627776) := atom_upper p10 _ p10_ok 1 25354130931 (by decide) (by decide +kernel)
theorem atom10_2 : QLaw 4 10 2 ≤ ENNReal.ofReal (14140003844/1099511627776) := atom_upper p10 _ p10_ok 2 14140003844 (by decide) (by decide +kernel)
theorem atom10_3 : QLaw 4 10 3 ≤ ENNReal.ofReal (7911473026/1099511627776) := atom_upper p10 _ p10_ok 3 7911473026 (by decide) (by decide +kernel)
theorem atom11_0 : QLaw 4 11 0 ≤ ENNReal.ofReal (1041669684370/1099511627776) := atom_upper p11 _ p11_ok 0 1041669684370 (by decide) (by decide +kernel)
theorem atom11_1 : QLaw 4 11 1 ≤ ENNReal.ofReal (25409185337/1099511627776) := atom_upper p11 _ p11_ok 1 25409185337 (by decide) (by decide +kernel)
theorem atom11_2 : QLaw 4 11 2 ≤ ENNReal.ofReal (14185621402/1099511627776) := atom_upper p11 _ p11_ok 2 14185621402 (by decide) (by decide +kernel)
theorem atom11_3 : QLaw 4 11 3 ≤ ENNReal.ofReal (7947070527/1099511627776) := atom_upper p11 _ p11_ok 3 7947070527 (by decide) (by decide +kernel)
theorem atom12_0 : QLaw 4 12 0 ≤ ENNReal.ofReal (1041492031846/1099511627776) := atom_upper p12 _ p12_ok 0 1041492031846 (by decide) (by decide +kernel)
theorem atom12_1 : QLaw 4 12 1 ≤ ENNReal.ofReal (25451710770/1099511627776) := atom_upper p12 _ p12_ok 1 25451710770 (by decide) (by decide +kernel)
theorem atom12_2 : QLaw 4 12 2 ≤ ENNReal.ofReal (14221087220/1099511627776) := atom_upper p12 _ p12_ok 2 14221087220 (by decide) (by decide +kernel)
theorem atom12_3 : QLaw 4 12 3 ≤ ENNReal.ofReal (7974922056/1099511627776) := atom_upper p12 _ p12_ok 3 7974922056 (by decide) (by decide +kernel)
end MomentAtoms
end PathORAMCap
end


section
set_option autoImplicit false
open scoped ENNReal BigOperators
namespace PathORAMCap

private theorem correction_term_zero (k g : ℕ) (h : 4 ≤ g+k) :
    ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹ *
      max (1-(7/5:ℝ)^((g:ℤ)+(k:ℤ)-4)) 0) = 0 := by
  have one := one_le_zpow₀ (by norm_num : (1:ℝ) ≤ 7/5)
    (show (0:ℤ) ≤ (g:ℤ)+(k:ℤ)-4 by omega)
  rw [max_eq_right (by linarith),mul_zero,ENNReal.ofReal_zero]

theorem cFun_eq_zero_of_four_le {k : ℕ} (h : 4 ≤ k) : cFun k = 0 := by
  unfold cFun
  apply ENNReal.tsum_eq_zero.mpr
  intro g
  exact correction_term_zero k g (by omega)

private theorem correction_terms (k : ℕ) : cFun k = ∑ g ∈ Finset.range 4,
    ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹ * max (1-(7/5:ℝ)^((g:ℤ)+(k:ℤ)-4)) 0) := by
  apply tsum_eq_sum
  intro g hg
  simp only [Finset.mem_range] at hg
  exact correction_term_zero k g (by omega)

theorem cFun_values : cFun 0 = ENNReal.ofReal (11675/19208) ∧
    cFun 1 = ENNReal.ofReal (653/1372) ∧ cFun 2 = ENNReal.ofReal (31/98) ∧
    cFun 3 = ENNReal.ofReal (1/7) := by
  simp only [correction_terms,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [← ENNReal.ofReal_add]

/-- The correction depends only on the first four atoms of the child law. -/
theorem BFun_finite (h : ℕ) :
    BFun h = ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
      QLaw 4 h i * QLaw 4 h j * cFun (i+j) := by
  unfold BFun
  rw [tsum_eq_sum (s:=Finset.range 4)]
  · apply Finset.sum_congr rfl
    intro i hi
    apply tsum_eq_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [cFun_eq_zero_of_four_le (by omega),mul_zero]
  · intro i hi
    simp only [Finset.mem_range] at hi
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    rw [cFun_eq_zero_of_four_le (by omega),mul_zero]


noncomputable def correctionPoly (x0 x1 x2 x3 : ℝ) : ℝ :=
  (x0*x0*(11675/19208) + x0*x1*(653/1372) + x0*x2*(31/98) + x0*x3*(1/7)) + (x1*x0*(653/1372) + x1*x1*(31/98) + x1*x2*(1/7)) + (x2*x0*(31/98) + x2*x1*(1/7)) + (x3*x0*(1/7))

theorem BFun_le_poly (h : ℕ) (x0 x1 x2 x3 : ℝ)
    (pos0 : 0 ≤ x0) (ub0 : QLaw 4 h 0 ≤ ENNReal.ofReal x0)
    (pos1 : 0 ≤ x1) (ub1 : QLaw 4 h 1 ≤ ENNReal.ofReal x1)
    (pos2 : 0 ≤ x2) (ub2 : QLaw 4 h 2 ≤ ENNReal.ofReal x2)
    (pos3 : 0 ≤ x3) (ub3 : QLaw 4 h 3 ≤ ENNReal.ofReal x3) :
    BFun h ≤ ENNReal.ofReal (correctionPoly x0 x1 x2 x3) := by
  obtain ⟨c0,c1,c2,c3⟩ := cFun_values
  rw [BFun_finite]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd,zero_add,c0,c1,c2,c3]
  simp (disch := positivity) only [correctionPoly,ENNReal.ofReal_add,ENNReal.ofReal_mul]
  gcongr <;> assumption

end PathORAMCap
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap
open MomentAtoms
private theorem b0 : BFun 0 ≤ ENNReal.ofReal (607819659/1000000000) := by
  apply (BFun_le_poly 0 (1099511627776/1099511627776) (0/1099511627776) (0/1099511627776) (0/1099511627776) (by norm_num) atom0_0 (by norm_num) atom0_1 (by norm_num) atom0_2 (by norm_num) atom0_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b1 : BFun 1 ≤ ENNReal.ofReal (590814517/1000000000) := by
  apply (BFun_le_poly 1 (1065151889409/1099511627776) (17179869185/1099511627776) (8589934593/1099511627776) (4294967297/1099511627776) (by norm_num) atom1_0 (by norm_num) atom1_1 (by norm_num) atom1_2 (by norm_num) atom1_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b2 : BFun 2 ≤ ENNReal.ofReal (292270517/500000000) := by
  apply (BFun_le_poly 2 (1054246699020/1099511627776) (21491613708/1099511627776) (11307843596/1099511627776) (5939134476/1099511627776) (by norm_num) atom2_0 (by norm_num) atom2_1 (by norm_num) atom2_2 (by norm_num) atom2_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b3 : BFun 3 ≤ ENNReal.ofReal (116291433/200000000) := by
  apply (BFun_le_poly 3 (1049269585142/1099511627776) (23208357334/1099511627776) (12501515606/1099511627776) (6727807974/1099511627776) (by norm_num) atom3_0 (by norm_num) atom3_1 (by norm_num) atom3_2 (by norm_num) atom3_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b4 : BFun 4 ≤ ENNReal.ofReal (579699111/1000000000) := by
  apply (BFun_le_poly 4 (1046557169267/1099511627776) (24062285744/1099511627776) (13128755894/1099511627776) (7163943203/1099511627776) (by norm_num) atom4_0 (by norm_num) atom4_1 (by norm_num) atom4_2 (by norm_num) atom4_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b5 : BFun 5 ≤ ENNReal.ofReal (36162489/62500000) := by
  apply (BFun_le_poly 5 (1044912075772/1099511627776) (24547054325/1099511627776) (13497628975/1099511627776) (7429141811/1099511627776) (by norm_num) atom5_0 (by norm_num) atom5_1 (by norm_num) atom5_2 (by norm_num) atom5_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b6 : BFun 6 ≤ ENNReal.ofReal (577867197/1000000000) := by
  apply (BFun_le_poly 6 (1043839691795/1099511627776) (24847521507/1099511627776) (13731981266/1099511627776) (7601651411/1099511627776) (by norm_num) atom6_0 (by norm_num) atom6_1 (by norm_num) atom6_2 (by norm_num) atom6_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b7 : BFun 7 ≤ ENNReal.ofReal (288677751/500000000) := by
  apply (BFun_le_poly 7 (1043103205823/1099511627776) (25045810736/1099511627776) (13889495547/1099511627776) (7719656254/1099511627776) (by norm_num) atom7_0 (by norm_num) atom7_1 (by norm_num) atom7_2 (by norm_num) atom7_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b8 : BFun 8 ≤ ENNReal.ofReal (36061563/62500000) := by
  apply (BFun_le_poly 8 (1042576981228/1099511627776) (25182975786/1099511627776) (14000004768/1099511627776) (7803581344/1099511627776) (by norm_num) atom8_0 (by norm_num) atom8_1 (by norm_num) atom8_2 (by norm_num) atom8_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b9 : BFun 9 ≤ ENNReal.ofReal (576708973/1000000000) := by
  apply (BFun_le_poly 9 (1042189104605/1099511627776) (25281400449/1099511627776) (14080198774/1099511627776) (7865149086/1099511627776) (by norm_num) atom9_0 (by norm_num) atom9_1 (by norm_num) atom9_2 (by norm_num) atom9_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b10 : BFun 10 ≤ ENNReal.ofReal (576498477/1000000000) := by
  apply (BFun_le_poly 10 (1041895926541/1099511627776) (25354130931/1099511627776) (14140003844/1099511627776) (7911473026/1099511627776) (by norm_num) atom10_0 (by norm_num) atom10_1 (by norm_num) atom10_2 (by norm_num) atom10_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b11 : BFun 11 ≤ ENNReal.ofReal (115266967/200000000) := by
  apply (BFun_le_poly 11 (1041669684370/1099511627776) (25409185337/1099511627776) (14185621402/1099511627776) (7947070527/1099511627776) (by norm_num) atom11_0 (by norm_num) atom11_1 (by norm_num) atom11_2 (by norm_num) atom11_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]
private theorem b12 : BFun 12 ≤ ENNReal.ofReal (288102771/500000000) := by
  apply (BFun_le_poly 12 (1041492031846/1099511627776) (25451710770/1099511627776) (14221087220/1099511627776) (7974922056/1099511627776) (by norm_num) atom12_0 (by norm_num) atom12_1 (by norm_num) atom12_2 (by norm_num) atom12_3).trans
  apply ENNReal.ofReal_le_ofReal
  norm_num [correctionPoly]

theorem BFun_twelve_bound : BFun 12 < ENNReal.ofReal (57621/100000) :=
  b12.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num))

theorem lemma_4_21_of_moment_step
    (step : ∀ h < 12, QMoment 4 (h+1) (7/5) ≤
      ENNReal.ofReal aConst * (QMoment 4 h (7/5))^2 + BFun h) :

    QMoment 4 12 (7 / 5) < ENNReal.ofReal (111 / 100) ∧ (111 / 100 : ℝ) < 23 / 20 ∧
      BFun 12 < ENNReal.ofReal (57621 / 100000) ∧
      aConst * (23 / 20) ^ 2 + 57621 / 100000 < (23 / 20 : ℝ) := by
  have m0 : QMoment 4 0 (7/5) ≤ ENNReal.ofReal 1 := by simp [QMoment,QLaw,PMF.pure_apply]
  have m1 : QMoment 4 1 (7/5) ≤ ENNReal.ofReal (260416667/250000000) := by
    apply (step 0 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1/1))^2 + ENNReal.ofReal (607819659/1000000000) := by gcongr <;> first | simpa using m0 | exact b0
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m2 : QMoment 4 2 (7/5) ≤ ENNReal.ofReal (1061568651/1000000000) := by
    apply (step 1 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (260416667/250000000))^2 + ENNReal.ofReal (590814517/1000000000) := by gcongr <;> first | exact m1 | exact b1
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m3 : QMoment 4 3 (7/5) ≤ ENNReal.ofReal (67090961/62500000) := by
    apply (step 2 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1061568651/1000000000))^2 + ENNReal.ofReal (292270517/500000000) := by gcongr <;> first | exact m2 | exact b2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m4 : QMoment 4 4 (7/5) ≤ ENNReal.ofReal (1081381869/1000000000) := by
    apply (step 3 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (67090961/62500000))^2 + ENNReal.ofReal (116291433/200000000) := by gcongr <;> first | exact m3 | exact b3
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m5 : QMoment 4 5 (7/5) ≤ ENNReal.ofReal (1087034053/1000000000) := by
    apply (step 4 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1081381869/1000000000))^2 + ENNReal.ofReal (579699111/1000000000) := by gcongr <;> first | exact m4 | exact b4
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m6 : QMoment 4 6 (7/5) ≤ ENNReal.ofReal (1091252119/1000000000) := by
    apply (step 5 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1087034053/1000000000))^2 + ENNReal.ofReal (36162489/62500000) := by gcongr <;> first | exact m5 | exact b5
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m7 : QMoment 4 7 (7/5) ≤ ENNReal.ofReal (218901149/200000000) := by
    apply (step 6 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1091252119/1000000000))^2 + ENNReal.ofReal (577867197/1000000000) := by gcongr <;> first | exact m6 | exact b6
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m8 : QMoment 4 8 (7/5) ≤ ENNReal.ofReal (1097079413/1000000000) := by
    apply (step 7 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (218901149/200000000))^2 + ENNReal.ofReal (288677751/500000000) := by gcongr <;> first | exact m7 | exact b7
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m9 : QMoment 4 9 (7/5) ≤ ENNReal.ofReal (274788999/250000000) := by
    apply (step 8 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (1097079413/1000000000))^2 + ENNReal.ofReal (36061563/62500000) := by gcongr <;> first | exact m8 | exact b8
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m10 : QMoment 4 10 (7/5) ≤ ENNReal.ofReal (34401831/31250000) := by
    apply (step 9 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (274788999/250000000))^2 + ENNReal.ofReal (576708973/1000000000) := by gcongr <;> first | exact m9 | exact b9
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m11 : QMoment 4 11 (7/5) ≤ ENNReal.ofReal (275568293/250000000) := by
    apply (step 10 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (34401831/31250000))^2 + ENNReal.ofReal (576498477/1000000000) := by gcongr <;> first | exact m10 | exact b10
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  have m12 : QMoment 4 12 (7/5) ≤ ENNReal.ofReal (1103461617/1000000000) := by
    apply (step 11 (by decide)).trans
    calc
      _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal (275568293/250000000))^2 + ENNReal.ofReal (115266967/200000000) := by gcongr <;> first | exact m11 | exact b11
      _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num [aConst]),← ENNReal.ofReal_add (by norm_num [aConst]) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num [aConst]
  exact ⟨m12.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num)), by norm_num, BFun_twelve_bound, by norm_num [aConst]⟩
end PathORAMCap
end


section
set_option autoImplicit false
set_option linter.deprecated false
open scoped ENNReal
namespace PathORAMCap
namespace MomentRecurrence
private noncomputable def E (p : PMF ℕ) (f : ℕ → ℝ≥0∞) := ∑' n, p n * f n

private theorem Ebind (p : PMF ℕ) (q : ℕ → PMF ℕ) (f : ℕ → ℝ≥0∞) :
    E (p.bind q) f = ∑' i, p i * E (q i) f := by
  unfold E
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

private theorem Epure (i : ℕ) (f : ℕ → ℝ≥0∞) : E (PMF.pure i) f = f i := by
  simp [E,PMF.pure_apply]

private noncomputable abbrev u : ℝ := 7/5
private noncomputable def W (n : ℕ) := ENNReal.ofReal (u^n)
private noncomputable def deficit (g k : ℕ) := ENNReal.ofReal
    (max (1-u^((g:ℤ)+k-4)) 0)

private theorem splitTerm (n : ℕ) :
    W (n-4) = ENNReal.ofReal (u^n/u^4) + deficit n 0 := by
  rw [W,deficit,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [Nat.cast_zero,add_zero]
  have E : u^((n:ℤ)-4) = u^n/u^4 := by rw [zpow_sub₀ (by norm_num : u ≠ 0)]; simp
  rw [E]
  by_cases h : 4 ≤ n
  · have hn := Nat.sub_add_cancel h
    have eq : u^n/u^4 = u^(n-4) := by
      conv_lhs => lhs; rw [← hn,pow_add]
      field_simp
    rw [eq,max_eq_right (by linarith [one_le_pow₀ (by norm_num : 1 ≤ u) (n:=n-4)])]; ring
  · interval_cases n <;> norm_num [u]

private theorem geomWeight (g : ℕ) : geomHalf g = ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹) := by
  change ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ g) = _
  congr 1
  simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]

private theorem geomMoment : E geomHalf W = ENNReal.ofReal (5/3) := by
  unfold E
  have term (g : ℕ) : geomHalf g * W g =
      ENNReal.ofReal (1/2) * ENNReal.ofReal ((7/10:ℝ)^g) := by
    rw [geomWeight,W,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_succ,mul_inv_rev, mul_assoc,← inv_pow,← mul_pow]
    norm_num [u]
  simp_rw [term]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)),tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem Eadd (p : PMF ℕ) (f t : ℕ → ℝ≥0∞) :
    E p (fun i => f i+t i) = E p f + E p t := by
  simp only [E,mul_add,ENNReal.tsum_add]

private theorem Escale (p : PMF ℕ) (f : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    E p (fun i => f i*c) = E p f*c := by
  simp only [E,← mul_assoc,ENNReal.tsum_mul_right]

private theorem Eswap (p q : PMF ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    E p (fun i => E q (f i)) = E q (fun j => E p (fun i => f i j)) := by
  unfold E
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro j; apply tsum_congr; intro i; ac_rfl

private theorem inner (k : ℕ) :
    E geomHalf (fun g => W (g+k-4)) = W k * ENNReal.ofReal aConst + cFun k := by
  have point (g) : W (g+k-4) = W g * ENNReal.ofReal (u^k/u^4) + deficit g k := by
    rw [splitTerm,W,← ENNReal.ofReal_mul (by positivity),pow_add,mul_div_assoc]
    simp [deficit,Nat.cast_add]
  simp_rw [point]
  rw [Eadd,Escale,geomMoment]
  congr 1
  · rw [W,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold aConst u; ring
  · unfold E cFun
    apply tsum_congr; intro g
    change geomHalf g * deficit g k = _
    rw [geomWeight]
    exact (ENNReal.ofReal_mul (by positivity : 0 ≤ ((2:ℝ)^(g+1))⁻¹)).symm

theorem moment_step (h : ℕ) : QMoment 4 (h+1) (7/5) =
    ENNReal.ofReal aConst * (QMoment 4 h (7/5))^2 + BFun h := by
  let p := QLaw 4 h
  change E (geomHalf.bind (fun g => p.bind (fun i => p.bind (fun j => PMF.pure (g+i+j-4))))) W = _
  simp_rw [Ebind,Epure,Nat.add_assoc]
  change E geomHalf (fun g => E p (fun i => E p (fun j => W (g+(i+j)-4)))) = _
  rw [Eswap]
  simp_rw [Eswap geomHalf p,inner]
  simp_rw [Eadd]
  have factor (i j : ℕ) : W (i+j)*ENNReal.ofReal aConst = W j*(W i*ENNReal.ofReal aConst) := by
    simp only [W,pow_add,ENNReal.ofReal_mul (pow_nonneg (by norm_num : 0 ≤ u) i)]
    rw [mul_comm (ENNReal.ofReal (u^i)) (ENNReal.ofReal (u^j)),mul_assoc]
  simp_rw [factor,Escale]
  have shuffle (i : ℕ) : E p W * (W i * ENNReal.ofReal aConst) =
      W i * (E p W * ENNReal.ofReal aConst) := by ac_rfl
  simp_rw [shuffle,Escale]
  change E p W * (E p W * ENNReal.ofReal aConst) + _ = ENNReal.ofReal aConst * (E p W)^2 + _
  congr 1
  · rw [pow_two]; ac_rfl
  · unfold BFun E
    apply tsum_congr; intro i
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro j; dsimp [p]; ac_rfl

end MomentRecurrence
end PathORAMCap
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap
namespace AllHeight
private noncomputable def avg (p : PMF ℕ) (f : ℕ → ℝ≥0∞) := ∑' n, p n * f n

private theorem bind_avg (p : PMF ℕ) (q : ℕ → PMF ℕ) (f : ℕ → ℝ≥0∞) :
    avg (p.bind q) f = ∑' i, p i * avg (q i) f := by
  unfold avg
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

private theorem pure_avg (i : ℕ) (f : ℕ → ℝ≥0∞) : avg (PMF.pure i) f = f i := by
  simp [avg,PMF.pure_apply]

private theorem avg_const (p : PMF ℕ) (x : ℝ≥0∞) : avg p (fun _ => x) = x := by
  simp [avg, ENNReal.tsum_mul_right,p.tsum_coe]

private theorem avg_le (p : PMF ℕ) {f g : ℕ → ℝ≥0∞} (h : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g := ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (h i) _)

private def Rel (R : ℕ → ℕ → Prop) (p q : PMF ℕ) := ∀ f g : ℕ → ℝ≥0∞,
    (∀ i j, R i j → f i ≤ g j) → avg p f ≤ avg q g

private theorem grow {R : ℕ → ℕ → Prop} {x y : ℕ}
    (compat : ∀ g i j a b : ℕ, R i j → R a b → R (g+i+a-4) (g+j+b-4))
    (r : Rel R (QLaw 4 x) (QLaw 4 y)) : Rel R (QLaw 4 (x+1)) (QLaw 4 (y+1)) := by
  intro f t hf
  simp only [QLaw, bind_avg,pure_avg]
  apply ENNReal.tsum_le_tsum; intro g
  apply mul_le_mul_right
  apply r; intro i j hij
  apply r; intro a b hab
  exact hf _ _ (compat g i j a b hij hab)

private theorem fwd (h : ℕ) : Rel (· ≤ ·) (QLaw 4 h) (QLaw 4 (h+1)) := by
  induction h with
  | zero =>
    intro f g hf
    rw [show QLaw 4 0 = PMF.pure 0 by rfl,pure_avg,← avg_const (QLaw 4 (0+1)) (f 0)]
    exact avg_le _ (fun j => hf 0 j (Nat.zero_le j))
  | succ h ih => exact grow (fun _ _ _ _ _ _ _ => by omega) ih

private theorem bwd (h : ℕ) : Rel (· ≥ ·) (QLaw 4 (h+1)) (QLaw 4 h) := by
  induction h with
  | zero =>
    intro f g hf
    rw [show QLaw 4 0 = PMF.pure 0 by rfl,pure_avg,← avg_const (QLaw 4 (0+1)) (g 0)]
    exact avg_le _ (fun j => hf j 0 (Nat.zero_le j))
  | succ h ih => exact grow (fun _ _ _ _ _ _ _ => by omega) ih

theorem moments_mono : Monotone (fun h => QMoment 4 h (7/5)) := by
  apply monotone_nat_of_le_succ; intro h
  apply fwd h; intro i j hij
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by norm_num) hij)

private theorem cost_anti : Antitone cFun := by
  intro i j hij
  apply ENNReal.tsum_le_tsum; intro g
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le_max _ le_rfl
  apply sub_le_sub_left
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem correction_avg (h : ℕ) : BFun h =
    avg (QLaw 4 h) (fun i => avg (QLaw 4 h) (fun j => cFun (i+j))) := by
  simp only [BFun,avg,← ENNReal.tsum_mul_left,mul_assoc]

theorem corrections_anti : Antitone BFun := by
  apply antitone_nat_of_succ_le; intro h
  rw [correction_avg,correction_avg]
  apply bwd h; intro i j hij
  apply bwd h; intro a b hab
  exact cost_anti (by omega : j+b ≤ i+a)

/-- Any rational or real invariant interval certified at height twelve propagates. -/
theorem invariant_moment (r : ℝ) (base : 111/100 ≤ r)
    (stable : aConst*r^2 + 57621/100000 ≤ r) (h : ℕ) : QMoment 4 h (7/5) ≤ ENNReal.ofReal r := by
  obtain ⟨m12,_,b12,_⟩ := lemma_4_21_of_moment_step (fun k _ => (MomentRecurrence.moment_step k).le)
  have hr : 0 ≤ r := by linarith
  have early (k : ℕ) (hk : k ≤ 12) : QMoment 4 k (7/5) ≤ ENNReal.ofReal r :=
    (moments_mono hk).trans (m12.le.trans (ENNReal.ofReal_le_ofReal base))
  induction h with
  | zero => exact early 0 (by decide)
  | succ h ih =>
    by_cases hh : h < 12
    · exact early _ (by omega)
    · have corr := (corrections_anti (show 12 ≤ h by omega)).trans b12.le
      rw [MomentRecurrence.moment_step]
      calc
        _ ≤ ENNReal.ofReal aConst * (ENNReal.ofReal r)^2 +
            ENNReal.ofReal (57621/100000) := by gcongr
        _ ≤ _ := by
          rw [← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by norm_num [aConst]),
              ← ENNReal.ofReal_add (mul_nonneg (by norm_num [aConst]) (sq_nonneg r)) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal stable


/-- A slightly smaller invariant interval also closes with the published height-twelve bounds. -/
theorem uniform_moment_sharpened (h : ℕ) : QMoment 4 h (7/5) ≤ ENNReal.ofReal (5721/5000) :=
  invariant_moment _ (by norm_num) (by norm_num [aConst]) h

theorem uniform_moment (h : ℕ) : QMoment 4 h (7/5) ≤ ENNReal.ofReal (23/20) :=
  (uniform_moment_sharpened h).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end AllHeight
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

private theorem root_clears {N L Z : ℕ} (h : N ≤ Z) (st : ORAMState N L) (x : Leaf L) :
    stashCount (refillLevel Z st x 0) = 0 := by
  classical
  unfold stashCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro b _
  have rank (p : Fin N → Prop) [DecidablePred p] :
      (Finset.univ.filter (fun j => p j ∧ j < b)).card < Z := by
    apply lt_of_lt_of_le _ h
    have sub : (Finset.univ.filter (fun j => p j ∧ j < b)) ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr (by
        intro eq
        have mem : b ∈ Finset.univ.filter (fun j => p j ∧ j < b) := eq.symm ▸ Finset.mem_univ b
        exact (lt_irrefl b) (Finset.mem_filter.mp mem).2.2)
    simpa using Finset.card_lt_card sub
  by_cases hb : st.loc b = none <;> cases hc : st.created b <;>
    simp [refillLevel,hb,hc,rank]

/-- If the root can hold the whole database, every root refill clears the stash. -/
theorem stashSize_eq_zero_of_numBlocks_le_capacity {N Z s : ℕ} (h : N ≤ Z)
    (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) : stashSize Z α ω t = 0 := by
  unfold stashSize
  induction t with
  | zero => simp [stateAt,ORAMState.init,stashCount]
  | succ t ih =>
    rw [stateAt]
    split
    · simp only [access,List.range_succ_eq_map,List.reverse_cons,List.foldl_append,
        List.foldl_cons,List.foldl_nil]
      exact root_clears h _ _
    · exact ih

/-- Proposition 4.1 from the geometric comparison (4.3) and the uniform
geometric moment (4.4). The one-block instance is covered by a direct refill proof. -/
theorem proposition_4_1_of_geometric_comparison
    (comparison : ∀ (N : ℕ), 2 ≤ N → ∀ (s : ℕ), 1 ≤ s → ∀ (α : Fin s → Fin N)
      (u : ℝ), 1 < u → u < 2 →
      ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
        QMoment 4 (treeDepth N + 1) u)
    (geometric : ∀ h : ℕ, QMoment 4 h (7/5) ≤ ENNReal.ofReal (23/20))
    (N : ℕ) (_hN : 1 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) :
    mean (fun ω : Labels N s => (7/5:ℝ)^stashSize 4 α ω s) ≤ 23/20 := by
  by_cases h : 2 ≤ N
  · exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((comparison N h s hs α _ (by norm_num) (by norm_num)).trans (geometric _))
  · simp only [stashSize_eq_zero_of_numBlocks_le_capacity (by omega : N ≤ 4),pow_zero]
    have pos : (0:ℝ) < Fintype.card (Labels N s) := by exact_mod_cast Fintype.card_pos
    simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos.ne']
    norm_num

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap

private def splitLeaf (d : ℕ) : (Bool × Leaf d) ≃ Leaf (d+1) where
  toFun x := List.Vector.cons x.1 x.2
  invFun x := (x.head,x.tail)
  left_inv x := by simp
  right_inv x := List.Vector.cons_head_tail x

private theorem overflow_order (Z Z' : ℝ) (hz : Z ≤ Z') (A B : List Bool → ℝ)
    (h : ℕ) (v : List Bool) (load : ∀ w, v <+: w → w.length<v.length+h → A w≤B w) :
    overflowAux Z' h A v ≤ overflowAux Z h B v := by
  induction h generalizing v with
  | zero => rfl
  | succ h ih =>
    have child (b : Bool) : overflowAux Z' h A (v++[b]) ≤ overflowAux Z h B (v++[b]) := by
      apply ih; intro w hp hl
      apply load _ ((List.prefix_append v [b]).trans hp)
      simp at hl ⊢; omega
    apply max_le_max _ le_rfl
    have root := load v (by simp) (by omega)
    linarith [child false,child true]

/-- Removing targets and increasing capacity both decrease root overflow. -/
theorem packing_order (Z Z' L : ℕ) (hz : Z ≤ Z') (A B : List Bool → ℕ)
    (load : ∀ w : List Bool, w.length ≤ L → A w ≤ B w) :
    overflowD Z' L A ≤ overflowD Z L B := by
  apply overflow_order _ _ (by exact_mod_cast hz)
  intro w _ hl; exact_mod_cast load _ (by simpa using hl)

private theorem levels (Z : ℝ) (A : List Bool → ℝ) (h d : ℕ) (v : List Bool)
    (hA : ∀ w, 0≤A w) :
    (∑ x : Leaf d, overflowAux Z h A (v++x.toList)) - Z*((2:ℝ)^d-1) ≤
      overflowAux Z (h+d) A v := by
  induction d generalizing v with
  | zero =>
    have eq (x : Leaf 0) : x.toList=[] := by rw [List.Vector.eq_nil x]; rfl
    simp [eq]
  | succ d ih =>
    have splitSum : (∑ x : Leaf (d+1), overflowAux Z h A (v++x.toList)) =
        (∑ x : Leaf d, overflowAux Z h A ((v++[false])++x.toList)) +
        ∑ x : Leaf d, overflowAux Z h A ((v++[true])++x.toList) := by
      rw [← (splitLeaf d).sum_comp (fun x => overflowAux Z h A (v++x.toList)), Fintype.sum_prod_type]
      simp [splitLeaf,Fintype.sum_bool,List.append_assoc,add_comm]
    rw [splitSum,pow_succ]
    change _ ≤ max (A v + overflowAux Z (h+d) A (v++[false]) + overflowAux Z (h+d) A (v++[true]) - Z) 0
    apply le_trans _ (le_max_left _ _)
    linarith [ih (v++[false]), ih (v++[true]),hA v]

/-- The remaining premise is the packing identity for this execution at its
terminal time. The aggregation, including its loss, is unconditional. -/
theorem lemma_5_2_of_packing (Z N s : ℕ) (hZ : 0 < Z) (hs : 1 ≤ s) (α : Fin s → Fin N)
    (ω : Labels N s) (d : ℕ) (hd : d ≤ treeDepth N) (T : Leaf d → Finset (Fin N))
    (hT : ∀ v b, b ∈ T v → IsCreated α s b ∧ v.toList <+: target α ω s b)
    (F : Leaf d → ℝ) (hF0 : ∀ v, 0 ≤ F v)
    (hFW : ∀ v, F v ≤ overflowAux Z (treeDepth N - d + 1)
      (fun w => (((T v).filter (fun b => target α ω s b = w)).card : ℝ)) v.toList)
    (pack : (stashSize Z α ω s : ℝ) = overflowD Z (treeDepth N) (targetLoads α ω s)) :
    ∑ v, F v - (Z : ℝ) * ((2 : ℝ) ^ d - 1) ≤ stashSize Z α ω s := by
  rw [pack]; unfold overflowD
  let h := treeDepth N-d+1
  let A := fun w => (targetLoads α ω s w : ℝ)
  have bound (v : Leaf d) : F v ≤ overflowAux Z h A v.toList := by
    apply (hFW v).trans; apply overflow_order _ _ le_rfl
    intro w _ _
    change (((T v).filter (fun b => target α ω s b=w)).card : ℝ) ≤ (targetLoads α ω s w : ℝ)
    exact_mod_cast Finset.card_le_card (show (T v).filter (fun b => target α ω s b=w) ⊆
        Finset.univ.filter (fun b => IsCreated α s b ∧ target α ω s b=w) from by
      intro b hb
      obtain ⟨inT,eq⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT v b inT).1,eq⟩)
  have all := levels (Z:ℝ) A h d [] (fun _ => Nat.cast_nonneg _)
  simp only [List.nil_append] at all
  rw [show treeDepth N+1=h+d by dsimp [h]; omega]
  exact (sub_le_sub_right (Finset.sum_le_sum (fun v _ => bound v)) _).trans all

end PathORAMCap

namespace PathORAMCap

private theorem overflow_nonneg (Z : ℝ) (A : List Bool → ℝ) (h : ℕ) (w : List Bool) :
    0 ≤ overflowAux Z h A w := by cases h <;> simp [overflowAux]

private theorem height_mono (Z : ℝ) (A : List Bool → ℝ) (h H : ℕ) (le : h≤H) (w : List Bool) :
    overflowAux Z h A w ≤ overflowAux Z H A w := by
  induction h generalizing H w with
  | zero => exact overflow_nonneg _ _ _ _
  | succ h ih =>
    cases H with
    | zero => omega
    | succ H =>
      simp only [overflowAux]
      exact max_le_max (by linarith [ih H (by omega) (w++[false]),ih H (by omega) (w++[true])]) le_rfl

/-- A depth cut may use shorter local subtrees, larger local bucket capacity,
and pointwise lower local loads. Each ancestor costs at most one bucket. -/
theorem packing_cut_domination (Z Z' L H d : ℕ) (hz : Z≤Z') (hd : d≤L)
    (hh : H≤L-d+1) (A : List Bool → ℕ) (B : Leaf d → List Bool → ℕ)
    (dom : ∀ v w, B v w≤A w) (F : Leaf d → ℝ)
    (localBound : ∀ v, F v ≤ overflowAux Z' H (fun w => (B v w:ℝ)) v.toList) :
    ∑ v, F v - (Z:ℝ)*((2:ℝ)^d-1) ≤ overflowD Z L A := by
  let h := L-d+1
  have hF (v : Leaf d) : F v ≤ overflowAux Z h (fun w => (A w:ℝ)) v.toList := by
    apply (localBound v).trans
    apply le_trans _ (height_mono _ _ H h hh _)
    apply overflow_order _ _ (by exact_mod_cast hz)
    intro w _ _; exact_mod_cast dom v w
  have cut := levels (Z:ℝ) (fun w => (A w:ℝ)) h d [] (fun _ => by positivity)
  simp only [List.nil_append] at cut
  unfold overflowD
  rw [show L+1=h+d by dsimp [h]; omega]
  exact (sub_le_sub_right (Finset.sum_le_sum fun v _ => hF v) _).trans cut

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

private theorem mean_mono' {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x≤g x) : mean f ≤ mean g := by
  unfold mean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem mean_affine {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (a b : ℝ) (f : Ω → ℝ) :
    mean (fun x => a+b*f x) = a+b*mean f := by
  have pos : (0:ℝ)<Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  field_simp

private theorem mean_sum' {Ω V : Type*} [Fintype Ω] [Fintype V] (f : Ω → V → ℝ) :
    mean (fun x => ∑ v, f x v) = ∑ v, mean (fun x => f x v) := by
  unfold mean; rw [Finset.sum_comm,Finset.mul_sum]

/-- The first conjunct of Lemma 5.1 restricted to the terminal time. -/
def TerminalPacking (Z : ℕ) : Prop := ∀ N s : ℕ, 1 ≤ s → ∀ (α : Fin s → Fin N) (ω : Labels N s),
  (stashSize Z α ω s : ℝ) = overflowD Z (treeDepth N) (targetLoads α ω s)

/-- Aggregation works for any retained window on a region of height fourteen. -/
theorem scan_tail_of_region_window (Z L d n : ℕ) (hz : Z≤3) (hL : d+14≤L)
    (pack : TerminalPacking Z)
    (surplus : ∀ v : Leaf d, 5 < mean (fun ω : Labels (2^L) (2^L) =>
      regionF L 14 32 n ω v.toList)) :
    (1/28:ℝ) < probability (fun ω : Labels (2^L) (2^L) =>
      2^d < stashSize Z (fun i => i) ω (2^L)) := by
  classical
  let m := (2:ℝ)^d
  let F := fun (ω : Labels (2^L) (2^L)) (v : Leaf d) => regionF L 14 32 n ω v.toList
  let S := fun (ω : Labels (2^L) (2^L)) => stashSize Z (fun i => i) ω (2^L)
  have card : Fintype.card (Leaf d)=(2:ℕ)^d := by simp [Leaf]
  have mpos : 0 < m := by dsimp [m]; positivity
  have cut (ω) : (∑ v, F ω v) - (Z:ℝ)*(m-1) ≤ (S ω:ℝ) := by
    rw [show (S ω:ℝ) = overflowD Z L (targetLoads (fun i => i) ω (2^L)) by
      simpa [S,treeDepth,Nat.clog_pow 2 L (by decide)] using pack _ _ (Nat.one_le_pow _ _ (by decide)) (fun i => i) ω]
    apply packing_cut_domination Z 3 L 14 d hz (by omega) (by omega) _
      (fun v w => regionLoad L 14 n ω v.toList w)
    · intro v w; unfold regionLoad targetLoads; apply Finset.card_le_card
      intro b hb
      have eq := (Finset.mem_filter.mp hb).2.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,b.isLt,rfl⟩,eq⟩
    · intro v; exact min_le_right _ _
  have avg : 5*m < mean (fun ω => ∑ v, F ω v) := by
    rw [mean_sum']
    have strict := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
        (fun (v : Leaf d) _ => surplus v)
    simpa [F,m,card,mul_comm] using strict
  let I := fun ω => if 2^d < S ω then (1:ℝ) else 0
  have cap (ω) : (∑ v, F ω v) ≤ 4*m + 28*m*I ω := by
    by_cases high : 2^d < S ω
    · have upper := Finset.sum_le_sum (s:=Finset.univ)
          (fun (v : Leaf d) _ => (min_le_left _ _ : F ω v ≤ (32:ℝ)))
      change (∑ v, F ω v) ≤ ∑ _ : Leaf d, (32:ℝ) at upper
      simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at upper
      simp only [I,high,if_true,mul_one,m]
      linarith
    · have small : (S ω:ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.le_of_not_gt high
      have z : (Z:ℝ) ≤ 3 := by exact_mod_cast hz
      have one : 1 ≤ m := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
      have h := mul_le_mul_of_nonneg_right z (sub_nonneg.mpr one)
      simp only [I,if_neg high,mul_zero,add_zero]
      linarith [cut ω]
  have meanBound := mean_mono' cap
  rw [mean_affine] at meanBound
  have probEq : probability (fun ω : Labels (2^L) (2^L) => 2^d < S ω) = mean I := by
    unfold probability; congr 1; funext ω; by_cases h : 2^d < S ω <;> simp [I,h]
  rw [probEq]
  apply (mul_lt_mul_iff_right₀ mpos).mp
  nlinarith [avg.trans_le meanBound]

/-- With the regional mean of Proposition 5.3, a uniform random full scan
exceeds 2^d stash blocks with probability greater than 1/28. -/
theorem scan_tail_of_region (Z L d : ℕ) (hz : Z≤3) (hL : d+19≤L)
    (pack : TerminalPacking Z)
    (surplus : ∀ v : Leaf d, 5 < mean (fun ω : Labels (2^L) (2^L) =>
      regionF L 14 32 (2^(d+19)) ω v.toList)) :
    (1/28:ℝ) < probability (fun ω : Labels (2^L) (2^L) =>
      2^d < stashSize Z (fun i => i) ω (2^L)) :=
  scan_tail_of_region_window Z L d (2^(d+19)) hz (by omega) pack surplus

private theorem tail_from_moment {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X Y : Ω → ℕ) (xy : ∀ w, X w ≤ Y w) (R : ℕ)
    (h : mean (fun w => (7/5:ℝ)^(Y w)) ≤ 23/20) :
    probability (fun w => R < X w) ≤ (23/20)*Real.exp (-(Real.log (7/5) * R)) := by
  classical
  let u := (7/5:ℝ)
  let I := fun w => if R < X w then (1:ℝ) else 0
  have pw (w) : (0:ℝ) + u^R * I w ≤ u^(Y w) := by
    by_cases hh : R < X w
    · simp only [I,if_pos hh,mul_one,zero_add]
      exact pow_le_pow_right₀ (by norm_num [u]) (hh.le.trans (xy w))
    · simp only [I,if_neg hh,mul_zero,add_zero]
      exact pow_nonneg (by norm_num [u]) _
  have e := (mean_mono' pw).trans h
  rw [mean_affine,zero_add] at e
  have expid : Real.exp (-(Real.log u * (R:ℝ))) = (u^R)⁻¹ := by
    rw [Real.exp_neg,mul_comm (Real.log u),Real.exp_nat_mul,Real.exp_log (by norm_num [u])]
  have probEq : probability (fun w => R < X w) = mean I := by
    unfold probability; congr 1; funext w; by_cases hw : R < X w <;> simp [I,hw]
  rw [probEq,expid,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (by norm_num [u]) R)).mpr
  simpa [mul_comm] using e

private theorem no_uniform_tail (Z : ℕ) (hz : Z ≤ 3) (pack : TerminalPacking Z)
    (surplus : ∀ (L d : ℕ), 30 ≤ d → d+19 ≤ L → ∀ v : Leaf d,
      5 < mean (fun ω : Labels (2^L) (2^L) => regionF L 14 32 (2^(d+19)) ω v.toList)) :
    ¬ HasUEST Z := by
  rintro ⟨C,c,hC,hc,bound⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (28*C/c)
  let d := max 30 n
  have hd : 30 ≤ d := le_max_left _ _
  have nd : n ≤ d := le_max_right _ _
  have grow : (n:ℝ) ≤ ((2^d:ℕ):ℝ) := by exact_mod_cast nd.trans d.lt_two_pow_self.le
  have prod := (div_lt_iff₀ hc).mp (hn.trans_le grow)
  let L := d+19
  have lo := scan_tail_of_region Z L d hz le_rfl pack (surplus L d hd le_rfl)
  have powpos : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  have hi := bound (2^L) powpos (2^L) powpos (fun i => i) (2^d)
  have small : C*Real.exp (-(c*((2^d:ℕ):ℝ))) ≤ 1/28 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (c*((2^d:ℕ):ℝ))]
  exact (not_lt_of_ge (hi.trans small)) lo


/-- Reduction of Theorem 1.1 to terminal packing at Z and at four, the
capacity-four stash moment (Proposition 4.1), and local comparison (Lemma 5.4). -/
theorem theorem_1_1_of_packing_moment_comparison (Z : ℕ) (_hZ : 0 < Z)
    (packZ : TerminalPacking Z) (pack4 : TerminalPacking 4)
    (moment : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℕ, 1 ≤ s → ∀ α : Fin s → Fin N,
      mean (fun ω : Labels N s => (7/5:ℝ)^stashSize 4 α ω s) ≤ 23/20)
    (comparison : ∀ (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) ,
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList)) :
    HasUEST Z ↔ 4 ≤ Z := by
  constructor
  · intro h
    by_contra! hsmall
    exact no_uniform_tail Z (by omega) packZ (proposition_5_3_of_lemma_5_4 comparison) h
  · intro hlarge
    refine ⟨23/20,Real.log (7/5),by norm_num,Real.log_pos (by norm_num),?_⟩
    intro N hN s hs α R
    apply tail_from_moment _ (fun ω => stashSize 4 α ω s) _ _ (moment N hN s hs α)
    intro ω
    have le := packing_order 4 Z (treeDepth N) hlarge
      (targetLoads α ω s) (targetLoads α ω s) (fun _ _ => le_rfl)
    rw [← packZ N s hs α ω,← pack4 N s hs α ω] at le
    exact_mod_cast le

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

/-- The comparison at u=7/5 for databases of at least five blocks suffices. -/
theorem stash_moment_sharpened_of_comparison (upper : ∀ (N : ℕ), 5 ≤ N → ∀ (s : ℕ), 1 ≤ s → ∀ (α : Fin s → Fin N),
      ENNReal.ofReal (mean (fun ω : Labels N s => (7/5:ℝ) ^ stashSize 4 α ω s)) ≤
        QMoment 4 (treeDepth N + 1) (7/5))
    (N s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) :
    mean (fun ω : Labels N s => (7/5:ℝ) ^ stashSize 4 α ω s) ≤ 5721/5000 := by
  by_cases large : 5 ≤ N
  · exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((upper N large s hs α).trans (AllHeight.uniform_moment_sharpened _))
  · simp only [stashSize_eq_zero_of_numBlocks_le_capacity (by omega : N ≤ 4),pow_zero]
    have pos : (0:ℝ) < Fintype.card (Labels N s) := by exact_mod_cast Fintype.card_pos
    simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos.ne']
    norm_num

/-- Proposition 4.3 suffices for the actual capacity-four stash moment. -/
theorem stash_moment_of_comparison
    (comparison : ∀ (N : ℕ), 2 ≤ N → ∀ (s : ℕ), 1 ≤ s → ∀ (α : Fin s → Fin N)
      (u : ℝ), 1 < u → u < 2 →
      ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
        QMoment 4 (treeDepth N + 1) u)
    (N : ℕ) (_hN : 1 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) :
    mean (fun ω : Labels N s => (7/5:ℝ)^stashSize 4 α ω s) ≤ 23/20 :=
  proposition_4_1_of_geometric_comparison comparison AllHeight.uniform_moment N _hN s hs α

/-- The threshold follows from terminal packing and the two load comparisons. -/
theorem threshold_of_packing_and_load_comparisons (Z : ℕ) (_hZ : 0 < Z)
    (packZ : TerminalPacking Z) (pack4 : TerminalPacking 4)
    (upper : ∀ (N : ℕ), 5 ≤ N → ∀ (s : ℕ), 1 ≤ s → ∀ (α : Fin s → Fin N),
      ENNReal.ofReal (mean (fun ω : Labels N s => (7/5:ℝ) ^ stashSize 4 α ω s)) ≤
        QMoment 4 (treeDepth N + 1) (7/5))
    (comparison : ∀ (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) ,
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList)) :
    HasUEST Z ↔ 4 ≤ Z :=
  theorem_1_1_of_packing_moment_comparison Z _hZ packZ pack4 
    (fun N _ s hs α => (stash_moment_sharpened_of_comparison upper N s hs α).trans (by norm_num)) comparison

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

/-- Actual-stash comparison reduces to an execution-specific upper packing bound
and a moment estimate for a single power-of-two full scan. -/
theorem comparison_from_packing_and_scan (N s : ℕ) (hN : 2 ≤ N) (hs : 1 ≤ s) (α : Fin s → Fin N)
    (u : ℝ) (hu : 1 < u) (hu' : u < 2)
    (pack : ∀ ω : Labels N s, (stashSize 4 α ω s : ℝ) ≤
      overflowD 4 (treeDepth N) (targetLoads α ω s))
    (scan : ENNReal.ofReal (mean (fun ω => u ^ independentScanOverflow (treeDepth N) ω)) ≤
      QMoment 4 (treeDepth N+1) u) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N+1) u :=
  proposition_4_3_of_scan_comparisons N hN s hs α u hu hu'
    (lemma_4_12_of_terminal_upper N hN s hs α pack) scan

/-- The upper comparison in the threshold theorem only needs depths L≥3 and u=7/5. -/
theorem threshold_of_packing_and_scan (Z : ℕ) (_hZ : 0 < Z)
    (packZ : TerminalPacking Z) (pack4 : TerminalPacking 4)

    (scan : ∀ L : ℕ, 3 ≤ L →
      ENNReal.ofReal (mean (fun ω => (7/5:ℝ) ^ independentScanOverflow L ω)) ≤ QMoment 4 (L+1) (7/5))
    (comparison : ∀ (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) ,
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList)) :
    HasUEST Z ↔ 4 ≤ Z := by
  apply threshold_of_packing_and_load_comparisons Z _hZ packZ pack4 _ comparison
  intro N hN s hs α
  apply comparison_from_packing_and_scan N s (by omega) hs α _ (by norm_num) (by norm_num)
    (fun ω => (pack4 N s hs α ω).le)
  apply scan
  by_contra! small
  have powbound : 2^treeDepth N ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.le_pow_clog (by decide : 1 < 2) N
  change N ≤ 2^treeDepth N at this
  omega

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace Refill

def first {N : ℕ} (E : Finset (Fin N)) (Z : ℕ) :=
  E.filter fun b => (E.filter fun j => j < b).card < Z

theorem first_card {N : ℕ} (E : Finset (Fin N)) (Z : ℕ) : (first E Z).card = min Z E.card := by
  classical
  let F := first E Z
  have sub : F ⊆ E := Finset.filter_subset _ _
  have upper : F.card ≤ Z := by
    by_cases h : F.Nonempty
    · let m := F.max' h
      have hm : m ∈ F := Finset.max'_mem _ _
      have ub := (Finset.mem_filter.mp hm).2
      have subset : F.erase m ⊆ E.filter (fun j => j < m) := by
        intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨sub mem,lt_of_le_of_ne (Finset.le_max' _ _ mem) ne⟩
      have e := Finset.card_erase_add_one hm
      have k := Finset.card_le_card subset
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  apply le_antisymm (le_min upper (Finset.card_le_card sub))
  by_cases hn : (E \ F).Nonempty
  · let b := (E \ F).min' hn
    have mem := Finset.mem_sdiff.mp (Finset.min'_mem _ hn)
    have lb : Z ≤ (E.filter (fun j => j < b)).card := by
      by_contra! sm
      exact mem.2 (Finset.mem_filter.mpr ⟨mem.1,sm⟩)
    have subset : E.filter (fun j => j < b) ⊆ F := by
      intro j hj
      obtain ⟨inE,small⟩ := Finset.mem_filter.mp hj
      by_contra no
      have le := Finset.min'_le _ j (Finset.mem_sdiff.mpr ⟨inE,no⟩)
      exact (not_lt_of_ge le) small
    exact (min_le_left _ _).trans (lb.trans (Finset.card_le_card subset))
  · have eq : E=F := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp hn)) sub
    exact (min_le_right _ _).trans (le_of_eq (congrArg Finset.card eq))

def elig {N L : ℕ} (st : ORAMState N L) (v : List Bool) : Finset (Fin N) :=
  Finset.univ.filter fun b => (st.created b && (st.loc b).isNone && decide (v <+: (st.pos b).toList)) = true

theorem location {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (x : Leaf L) (l : ℕ) (b : Fin N) :
    (refillLevel Z st x l).loc b =
      if b ∈ first (elig st (x.toList.take l)) Z then some (x.toList.take l) else st.loc b := by
  unfold refillLevel first elig
  simp [Finset.filter_filter]

def bucket {N L : ℕ} (st : ORAMState N L) (v : List Bool) :=
  Finset.univ.filter (fun b => st.loc b = some v)

theorem bucket_after {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (x : Leaf L) (l : ℕ) (w : List Bool)
    (empty : bucket st (x.toList.take l) = ∅) :
    bucket (refillLevel Z st x l) w =
      if w=x.toList.take l then first (elig st w) Z else bucket st w := by
  classical
  ext b
  have missing : st.loc b ≠ some (x.toList.take l) := by
    intro eq; have mem : b ∈ bucket st (x.toList.take l) := by simp [bucket,eq]
    simp [empty] at mem
  by_cases sel : b ∈ first (elig st (x.toList.take l)) Z
  · have h := (Finset.mem_filter.mp sel).1
    have none : st.loc b = Option.none := by simpa [elig] using (show (st.loc b).isNone = true from
      ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ((Finset.mem_filter.mp h).2)).1).2))
    by_cases eq : w=x.toList.take l
    · subst w; simp [bucket,location,sel]
    · simp [bucket,location,sel,eq,Ne.symm eq,none]
  · by_cases eq : w=x.toList.take l
    · subst w; simp [bucket,location,sel,missing]
    · simp [bucket,location,sel,eq]
end Refill
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace LocalPacking

abbrev Node := List Bool
def Below (v : Node) (o : Option Node) : Prop := match o with
  | none => False
  | some w => v <+: w
instance (v : Node) (o : Option Node) : Decidable (Below v o) := by
  cases o <;> unfold Below <;> infer_instance

private noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

private theorem split_node (v : Node) (o : Option Node) :
    ind (Below v o) = ind (o = some v) + ind (Below (v++[false]) o) + ind (Below (v++[true]) o) := by
  cases o with
  | none => simp [Below,ind]
  | some w =>
    by_cases h : v <+: w
    · obtain ⟨s,rfl⟩ := h
      cases s with
      | nil =>
        have ne (b : Bool) : ¬ v++[b] <+: v := by intro hh; simpa using hh.length_le
        simp [Below,ind,ne]
      | cons b s => cases b <;> simp [Below,ind]
    · have no (b : Bool) : ¬ v++[b] <+: w := fun hh => h ((List.prefix_append _ _).trans hh)
      have ne : w ≠ v := by rintro rfl; exact h (by simp)
      simp [Below,ind,h,no,ne]

section
variable {ι : Type*} (T : Finset ι) (x : ι → Node) (loc : ι → Option Node)
private noncomputable def mass (g : ι → Option Node) (v : Node) :=
  ∑ b ∈ T, ind (Below v (g b))
private noncomputable def atoms (g : ι → Option Node) (v : Node) :=
  ∑ b ∈ T, ind (g b = some v)
private theorem mass_split (g : ι → Option Node) (v : Node) :
    mass T g v = atoms T g v + mass T g (v++[false]) + mass T g (v++[true]) := by
  unfold mass atoms
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun b _ => split_node v (g b))

/-- A feasible packing puts each stored block on an ancestor of its target. -/
def Feasible : Prop := ∀ b ∈ T, ∀ w, loc b = some w → w <+: x b
/-- Any bucket with an eligible block stranded above it is full. -/
def Saturated (Z : ℕ) : Prop := ∀ v b, b ∈ T → v <+: x b → ¬ Below v (loc b) →
    Z ≤ (T.filter (fun i => loc i = some v)).card
def WithinCapacity (Z : ℕ) : Prop := ∀ v, (T.filter (fun i => loc i = some v)).card ≤ Z

private theorem atoms_card (v : Node) :
    atoms T loc v = ((T.filter (fun b => loc b=some v)).card:ℝ) := by
  classical
  unfold atoms
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl; intro b _
  by_cases h : loc b=some v <;> simp [ind,h]

private noncomputable def gap (v : Node) := mass T (fun b => some (x b)) v - mass T loc v

private theorem gap_nn (feas : Feasible T x loc) (v : Node) : 0 ≤ gap T x loc v := by
  classical
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum; intro b hb
  cases eq : loc b with
  | none => by_cases h : v <+: x b <;> simp [Below,ind,h]
  | some w =>
    have hw := feas b hb w eq
    by_cases h : v <+: w
    · simp [Below,ind,h,h.trans hw]
    · by_cases e : v <+: x b <;> simp [Below,ind,h,e]

private theorem full_of_gap (Z : ℕ) (sat : Saturated T x loc Z) (v : Node) (hg : 0 < gap T x loc v) :
    (Z:ℝ) ≤ atoms T loc v := by
  classical
  by_contra! h
  rw [atoms_card] at h
  have hn : (T.filter (fun b => loc b=some v)).card < Z := by exact_mod_cast h
  have sub : mass T (fun b => some (x b)) v ≤ mass T loc v := by
    apply Finset.sum_le_sum; intro b hb
    by_cases hx : v <+: x b
    · have yes : Below v (loc b) := by
        by_contra no; exact (Nat.not_le_of_lt hn) (sat v b hb hx no)
      change ind (v <+: x b) ≤ ind (Below v (loc b)); simp [ind,hx,yes]
    · change ind (v <+: x b) ≤ ind (Below v (loc b)); by_cases h : Below v (loc b) <;> simp [ind,hx,h]
  exact (not_lt_of_ge sub) (sub_pos.mp hg)

/-- Conservation of subtree load plus capacity and saturation identify root
overflow with the number of unplaced blocks. -/
theorem stash_eq_overflow (Z L : ℕ) (feas : Feasible T x loc) (cap : WithinCapacity T loc Z)
    (sat : Saturated T x loc Z) (depth : ∀ b ∈ T, (x b).length ≤ L) :
    ((T.filter (fun b => loc b=none)).card:ℝ) =
      overflowD Z L (fun v => (T.filter (fun b => x b=v)).card) := by
  classical
  let A := fun v => ((T.filter (fun b => x b=v)).card:ℝ)
  have eqAux (h : ℕ) (v : Node) (len : h+v.length=L+1) :
      gap T x loc v = overflowAux Z h A v := by
    induction h generalizing v with
    | zero =>
      have nod (b) (hb : b ∈ T) : ¬v <+: x b := by
        intro e; have := e.length_le; have := depth b hb; omega
      have flow : mass T (fun b => some (x b)) v = 0 := by
        apply Finset.sum_eq_zero; intro b hb; simp [Below,ind,nod b hb]
      have nn := gap_nn _ _ _ feas v
      have pos : 0 ≤ mass T loc v := Finset.sum_nonneg (fun b _ => by unfold ind; split <;> norm_num)
      simp only [gap,flow,zero_sub] at nn ⊢
      change -mass T loc v = 0
      linarith
    | succ h ih =>
      have step (b : Bool) := ih (v++[b]) (by simp; omega)
      have exactA : atoms T (fun b => some (x b)) v = A v := by
        rw [atoms_card]; simp [A]
      have conserve : gap T x loc v = A v + gap T x loc (v++[false]) + gap T x loc (v++[true]) - atoms T loc v := by
        unfold gap; rw [mass_split T _ v,mass_split T loc v,exactA]; ring
      have cz : atoms T loc v ≤ Z := by rw [atoms_card]; exact_mod_cast cap v
      rw [overflowAux,← step false,← step true]
      by_cases hg : 0 < gap T x loc v
      · have hi := full_of_gap _ _ _ Z sat v hg
        rw [← le_antisymm cz hi,← conserve,max_eq_left hg.le]
      · have zero := le_antisymm (le_of_not_gt hg) (gap_nn _ _ _ feas v)
        rw [max_eq_right (by linarith),zero]
  have root := eqAux (L+1) [] (by simp)
  change _ = overflowAux Z (L+1) A []
  rw [← root]
  unfold gap mass
  rw [Finset.natCast_card_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  cases eq : loc b <;> simp [Below,ind,eq]
end
end LocalPacking
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Refill
open LocalPacking

def put {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v : Node) : ORAMState N L :=
  {st with loc := fun b => if b ∈ first (elig st v) Z then some v else st.loc b}

theorem refill_eq_put {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (x : Leaf L) (l : ℕ) :
    refillLevel Z st x l = put Z st (x.toList.take l) := by
  exact congrArg (fun f => ORAMState.mk st.pos st.created f) (funext (location Z st x l))

private theorem sel_info {N L Z : ℕ} {st : ORAMState N L} {v : Node} {b : Fin N}
    (h : b ∈ first (elig st v) Z) :
    st.created b = true ∧ st.loc b=none ∧ v <+: (st.pos b).toList := by
  have h' := (Finset.mem_filter.mp h).1
  simpa [elig,and_assoc] using h'

private theorem put_bucket {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v w : Node)
    (empty : bucket st v = ∅) : bucket (put Z st v) w =
      if w=v then first (elig st v) Z else bucket st w := by
  ext b
  have missing : st.loc b ≠ some v := by
    intro eq; have mem : b ∈ bucket st v := by simp [bucket,eq]
    simp [empty] at mem
  by_cases sel : b ∈ first (elig st v) Z
  · obtain ⟨_,hn,_⟩ := sel_info sel
    by_cases eq : w=v
    · subst w; simp [bucket,put,sel]
    · rw [if_neg eq]; simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and]; simp [put,sel,Ne.symm eq,hn]
  · by_cases eq : w=v
    · subst w; simp [bucket,put,sel,missing]
    · rw [if_neg eq]; simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and]; simp [put,sel]

def run {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) := vs.foldl (put Z) st

theorem run_fields {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) :
    (run Z st vs).created=st.created ∧ (run Z st vs).pos=st.pos := by
  induction vs generalizing st with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih => exact ih (put Z st v)

theorem run_loc {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) (b : Fin N) :
    (run Z st vs).loc b = st.loc b ∨
    (st.loc b=none ∧ ∃ w∈vs, (run Z st vs).loc b=some w ∧
       st.created b=true ∧ w <+: (st.pos b).toList) := by
  induction vs generalizing st with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    change (run Z (put Z st v) vs).loc b = _ ∨ _
    rcases ih (put Z st v) with eq | ⟨hn,w,hw,placed,c,p⟩
    · by_cases sel : b ∈ first (elig st v) Z
      · obtain ⟨cc,n,pre⟩ := sel_info sel
        exact Or.inr ⟨n,v,List.mem_cons_self,eq.trans (by simp [put,sel]),cc,pre⟩
      · exact Or.inl (eq.trans (by simp [put,sel]))
    · have n : st.loc b=none := by by_cases h : b ∈ first (elig st v) Z <;> simp_all [put]
      exact Or.inr ⟨n,w,List.mem_cons_of_mem _ hw,placed,c,p⟩

def Ready {N L : ℕ} (st : ORAMState N L) (v : Node) : Prop :=
  bucket st v = ∅ ∧ ∀ b, st.created b=true → v <+: (st.pos b).toList →
      st.loc b=none ∨ Below v (st.loc b)

def NoVacancy {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v : Node) : Prop :=
  ∀ b, st.created b=true → v <+: (st.pos b).toList → ¬ Below v (st.loc b) →
    Z ≤ (bucket st v).card

theorem run_other {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) (v : Node)
    (no : v ∉ vs) : bucket (run Z st vs) v = bucket st v := by
  ext b; simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases run_loc Z st vs b with eq | ⟨n,w,hw,eq,_,_⟩
  · rw [eq]
  · have ne : w ≠ v := by rintro rfl; exact no hw
    simp [n,eq,ne]

private theorem put_full {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v : Node) (ready : Ready st v) :
    NoVacancy Z (put Z st v) v := by
  intro b c p outside
  change st.created b=true at c
  change v <+: (st.pos b).toList at p
  have ns : b ∉ first (elig st v) Z := by
    intro inF; apply outside; simp [put,inF,Below]
  have none : st.loc b=none := (ready.2 b c p).resolve_right (by simpa [put,ns] using outside)
  have e : b ∈ elig st v := by simp [elig,c,p,none]
  have rank : Z ≤ ((elig st v).filter (fun j => j < b)).card := by
    by_contra! small; exact ns (Finset.mem_filter.mpr ⟨e,small⟩)
  rw [put_bucket _ _ _ _ ready.1,if_pos rfl,first_card]
  exact le_min le_rfl (rank.trans (Finset.card_le_card (Finset.filter_subset _ _)))

theorem run_packed {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node)
    (ord : vs.Pairwise fun u v => v <+: u ∧ u ≠ v)
    (ready : ∀ v ∈ vs, Ready st v) (cap : ∀ v, (bucket st v).card ≤ Z) :
    (∀ v, (bucket (run Z st vs) v).card ≤ Z) ∧ ∀ v ∈ vs, NoVacancy Z (run Z st vs) v := by
  induction vs generalizing st with
  | nil => exact ⟨cap,by simp⟩
  | cons v vs ih =>
    obtain ⟨ord1,ord2⟩ := List.pairwise_cons.mp ord
    have rv := ready v List.mem_cons_self
    let st' := put Z st v
    have r' (w) (hw : w ∈ vs) : Ready st' w := by
      have rw' := ready w (List.mem_cons_of_mem v hw)
      have o := ord1 w hw
      refine ⟨?_,?_⟩
      · simpa [st',put_bucket _ _ _ _ rv.1,Ne.symm o.2] using rw'.1
      · intro b c p
        by_cases sel : b ∈ first (elig st v) Z
        · exact Or.inr (by simpa [st',put,sel,Below] using o.1)
        · simpa [st',put,sel] using rw'.2 b c p
    have c' (w) : (bucket st' w).card ≤ Z := by
      rw [show st'=put Z st v from rfl,put_bucket _ _ _ _ rv.1]; split
      · rw [first_card]; exact min_le_left _ _
      · exact cap w
    obtain ⟨cAll,sat⟩ := ih st' ord2 r' c'
    refine ⟨cAll,?_⟩
    intro w hw; rcases List.mem_cons.mp hw with eq | hh
    · subst w
      have no : v ∉ vs := fun h => (ord1 v h).2 rfl
      intro b c p outside
      change Z ≤ (bucket (run Z st' vs) v).card
      rw [run_other _ _ _ _ no]
      apply put_full Z st v rv b
      · change (run Z st' vs).created b=true at c; rwa [(run_fields Z st' vs).1] at c
      · change v <+: ((run Z st' vs).pos b).toList at p; rwa [(run_fields Z st' vs).2] at p
      · intro pre; apply outside
        rcases run_loc Z st' vs b with eq | ⟨n,_⟩
        · change Below v ((run Z st' vs).loc b); rwa [eq]
        · change Below v (st'.loc b) at pre; rw [n] at pre; exact False.elim pre
    · exact sat w hh
end PathORAMCap.Refill
end


section
set_option autoImplicit false
namespace PathORAMCap.Refill
open LocalPacking

def pathNodes {L : ℕ} (x : Leaf L) : List Node :=
  (List.range (L+1)).reverse.map (fun l => x.toList.take l)

theorem in_path {L : ℕ} (x : Leaf L) (w : Node) : w ∈ pathNodes x ↔ w <+: x.toList := by
  simp only [pathNodes,List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨l,_,rfl⟩; apply List.take_prefix
  · intro pre
    refine ⟨w.length,?_,(List.prefix_iff_eq_take.mp pre).symm⟩
    have h := pre.length_le
    simpa using Nat.lt_succ_of_le (show w.length ≤ L by simpa using h)

theorem path_order {L : ℕ} (x : Leaf L) : (pathNodes x).Pairwise fun u v => v <+: u ∧ u ≠ v := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  apply List.pairwise_lt_range.imp_of_mem
  intro i j hi hj lt
  obtain hi' : i ≤ L := by simpa [Nat.lt_succ_iff] using hi
  obtain hj' : j ≤ L := by simpa [Nat.lt_succ_iff] using hj
  refine ⟨List.take_prefix_take_left lt.le,?_⟩
  intro eq
  have := congrArg List.length eq
  simp [hi',hj',Nat.min_eq_left] at this
  omega

def prep {N L : ℕ} (st : ORAMState N L) (a : Fin N) (U : Leaf L) : ORAMState N L :=
  { pos := Function.update st.pos a U
    created := Function.update st.created a true
    loc := fun b => match st.loc b with
      | some w => if w <+: (st.pos a).toList then none else some w
      | none => none }

theorem access_run {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (a : Fin N) (U : Leaf L) :
    access Z st a U = run Z (prep st a U) (pathNodes (st.pos a)) := by
  unfold access run pathNodes
  rw [List.foldl_map]
  simp only [refill_eq_put]
  first | rfl | (congr 1; unfold prep; congr 1; funext b; cases eq : st.loc b <;> simp [eq])

theorem prep_loc {N L : ℕ} (st : ORAMState N L) (a b : Fin N) (U : Leaf L) (w : Node) :
    (prep st a U).loc b=some w ↔ st.loc b=some w ∧ ¬w <+: (st.pos a).toList := by
  unfold prep
  cases eq : st.loc b with
  | none => simp [eq]
  | some u => by_cases h : u <+: (st.pos a).toList <;> by_cases e : u=w <;> simp_all

def PathLegal {N L : ℕ} (st : ORAMState N L) := ∀ b w, st.loc b=some w → w <+: (st.pos b).toList

theorem prep_ready {N L : ℕ} (st : ORAMState N L) (legal : PathLegal st) (a : Fin N)
    (U : Leaf L) (v : Node) (hv : v <+: (st.pos a).toList) : Ready (prep st a U) v := by
  constructor
  · ext b; simp [bucket,prep_loc,hv]
  · intro b _ p
    cases e : (prep st a U).loc b with
    | none => exact Or.inl rfl
    | some w =>
      obtain ⟨old,off⟩ := (prep_loc _ _ _ _ _).mp e
      have pre := legal b w old
      have ne : b ≠ a := by rintro rfl; exact off pre
      have y : v <+: (st.pos b).toList := by simpa [prep,Function.update_of_ne ne] using p
      exact Or.inr ((List.prefix_or_prefix_of_prefix pre y).resolve_left (fun h => off (h.trans hv)))

theorem prep_off {N L : ℕ} (st : ORAMState N L) (a : Fin N) (U : Leaf L) (v : Node)
    (h : ¬ v <+: (st.pos a).toList) : bucket (prep st a U) v = bucket st v := by
  ext b; simp [bucket,prep_loc,h]

theorem access_capacity {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (a : Fin N) (U : Leaf L)
    (legal : PathLegal st) (cap : ∀ v, (bucket st v).card ≤ Z) :
    (∀ v, (bucket (access Z st a U) v).card ≤ Z) ∧
    ∀ v, v <+: (st.pos a).toList → NoVacancy Z (access Z st a U) v := by
  let x := st.pos a
  have ready (v) (hv : v ∈ pathNodes x) := prep_ready st legal a U v ((in_path _ _).mp hv)
  have preCap (v) : (bucket (prep st a U) v).card ≤ Z := by
    by_cases hv : v <+: x.toList
    · simp [(prep_ready st legal a U v hv).1]
    · simpa [prep_off _ _ _ _ hv] using cap v
  obtain ⟨c,n⟩ := run_packed Z _ _ (path_order x) ready preCap
  rw [access_run]
  exact ⟨c,fun v hv => n v ((in_path _ _).mpr hv)⟩
end PathORAMCap.Refill
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace History
private theorem lcp (x y : List Bool) :
    (commonPrefix x y <+: x) ∧ (commonPrefix x y <+: y) ∧
      ∀ v : List Bool, v <+: x → v <+: y → v <+: commonPrefix x y := by
  induction x generalizing y with
  | nil => simp [commonPrefix]
  | cons a x ih =>
    cases y with
    | nil => simp [commonPrefix]
    | cons b y =>
      by_cases h : a=b
      · subst b; obtain ⟨hx,hy,hxy⟩ := ih y
        simp only [commonPrefix,if_true,List.cons_prefix_cons,true_and]
        refine ⟨hx,hy,?_⟩
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]
      · simp only [commonPrefix,if_neg h,List.nil_prefix,true_and]
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]


theorem created_step {N s t : ℕ} (α : Fin s → Fin N) (ht : t<s) (b : Fin N) :
    IsCreated α (t+1) b ↔ b=α ⟨t,ht⟩ ∨ IsCreated α t b := by
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases eq : j.val=t
    · left; simpa [show j=⟨t,ht⟩ from Fin.ext eq] using e.symm
    · exact Or.inr ⟨j,by omega,e⟩
  · rintro (rfl|⟨j,hj,h⟩)
    · exact ⟨⟨t,ht⟩,by simp,rfl⟩
    · exact ⟨j,by omega,h⟩

theorem last_le {N s : ℕ} (α : Fin s → Fin N) (t : ℕ) (b : Fin N) :
    lastAccess α t b ≤ t := by
  apply Finset.sup_le; intro j hj
  exact (Finset.mem_filter.mp hj).2.1.le

theorem last_step {N s t : ℕ} (α : Fin s → Fin N) (ht : t<s) (b : Fin N) :
    lastAccess α (t+1) b = if b=α ⟨t,ht⟩ then t else lastAccess α t b := by
  let k : Fin s := ⟨t,ht⟩
  let S := Finset.univ.filter (fun j : Fin s => j.val<t ∧ α j=b)
  by_cases hb : b=α k
  · rw [if_pos hb]
    have le : lastAccess α (t+1) b ≤ t := by
      apply Finset.sup_le; intro j hj
      have := (Finset.mem_filter.mp hj).2.1; omega
    exact le_antisymm le (Finset.le_sup (f:=Fin.val) (show k ∈ Finset.univ.filter
      (fun j : Fin s => j.val<t+1 ∧ α j=b) by simp [k,hb]))
  · rw [if_neg hb]; unfold lastAccess
    congr 1; ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hj,e⟩; refine ⟨?_,e⟩
      by_contra! bad
      exact hb (e.symm.trans (congrArg α (Fin.ext (by change j.val=t; omega) : j=k)))
    · rintro ⟨hj,e⟩; exact ⟨by omega,e⟩

theorem pre_iff {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (b : Fin N)
    (hb : IsCreated α t b) (v : List Bool) :
    v <+: target α ω t b ↔ v <+: (posAfter α ω t b).toList ∧
      ∃ j : Fin s, lastAccess α t b ≤ j.val ∧ j.val<t ∧ v <+: (oldLabel α ω j).toList := by
  let S := Finset.univ.filter (fun j : Fin s => j.val<t ∧ α j=b)
  obtain ⟨j,hj,e⟩ := hb
  obtain ⟨last,hl,eq⟩ := Finset.exists_mem_eq_sup S ⟨j,by simp [S,hj,e]⟩ Fin.val
  let T := Finset.univ.filter (fun j : Fin s => lastAccess α t b ≤ j.val ∧ j.val<t)
  have nonempty : T.Nonempty := ⟨last,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,eq.le,(Finset.mem_filter.mp hl).2.1⟩⟩
  let y := (posAfter α ω t b).toList
  let f := fun j : Fin s => (commonPrefix y (oldLabel α ω j).toList).length
  change v <+: y.take (T.sup f) ↔ _
  rw [List.prefix_take_iff]
  constructor
  · rintro ⟨hv,hlen⟩
    obtain ⟨i,hi,ee⟩ := Finset.exists_mem_eq_sup T nonempty f
    obtain ⟨hx,hy,_⟩ := lcp y (oldLabel α ω i).toList
    exact ⟨hv,i,(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hi).2.2,
      (List.prefix_of_prefix_length_le hv hx (show v.length ≤ f i by rwa [← ee])).trans hy⟩
  · rintro ⟨hv,i,h1,h2,h3⟩
    have pre := (lcp y (oldLabel α ω i).toList).2.2 v hv h3
    exact ⟨hv,pre.length_le.trans (Finset.le_sup (f:=f) (show i ∈ T by simp [T,h1,h2]))⟩

def Active {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (b : Fin N) (v : List Bool) :=
  IsCreated α t b ∧ v <+: target α ω t b

/-- Reading a path refreshes exactly its prefixes. At all other nodes the active
target set is unchanged. -/
theorem active_step {N s t : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (ht : t<s) (b : Fin N)
    (v : List Bool) : Active α ω (t+1) b v ↔
    if v <+: (oldLabel α ω ⟨t,ht⟩).toList then
      IsCreated α (t+1) b ∧ v <+: (posAfter α ω (t+1) b).toList
    else Active α ω t b v := by
  let k : Fin s := ⟨t,ht⟩
  by_cases hp : v <+: (oldLabel α ω k).toList
  · rw [if_pos hp]
    constructor
    · rintro ⟨c,p⟩; exact ⟨c,((pre_iff α ω _ b c v).mp p).1⟩
    · rintro ⟨c,p⟩; refine ⟨c,(pre_iff α ω _ b c v).mpr ⟨p,k,?_,by simp [k],hp⟩⟩
      rw [last_step α ht]; split <;> first | exact le_rfl | exact last_le _ _ _
  · rw [if_neg hp]
    by_cases eq : b=α k
    · subst b
      have noOld : ¬ Active α ω t (α k) v := by
        rintro ⟨c,e⟩; exact hp ((pre_iff _ _ _ _ c _).mp e).1
      have noNew : ¬ Active α ω (t+1) (α k) v := by
        rintro ⟨c,e⟩
        obtain ⟨_,j,hj,lt,p⟩ := (pre_iff _ _ _ _ c _).mp e
        rw [last_step α ht,if_pos rfl] at hj
        exact hp ((show j=k from Fin.ext (by change j.val=t; omega)) ▸ p)
      exact iff_of_false noNew noOld
    · have created : IsCreated α (t+1) b ↔ IsCreated α t b := by rw [created_step α ht]; simp [eq,k] at *
      have pos : posAfter α ω (t+1) b = posAfter α ω t b := by simp [posAfter,ht,Function.update_of_ne eq,k] at *
      unfold Active
      constructor
      · rintro ⟨c,e⟩
        obtain ⟨p,j,hj,lt,pj⟩ := (pre_iff _ _ _ _ c _).mp e
        rw [last_step α ht,if_neg eq] at hj
        have ne : j.val ≠ t := by intro e; exact hp ((show j=k from Fin.ext e) ▸ pj)
        exact ⟨created.mp c,(pre_iff _ _ _ _ (created.mp c) _).mpr ⟨pos ▸ p,j,hj,by omega,pj⟩⟩
      · rintro ⟨c,e⟩
        obtain ⟨p,j,hj,lt,pj⟩ := (pre_iff _ _ _ _ c _).mp e
        exact ⟨created.mpr c,(pre_iff _ _ _ _ (created.mpr c) _).mpr
          ⟨pos.symm ▸ p,j,by rwa [last_step α ht,if_neg eq],by omega,pj⟩⟩

end History
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open LocalPacking Refill History

private structure Valid {N s : ℕ} (Z : ℕ) (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ)
    (st : ORAMState N (treeDepth N)) : Prop where
  pos : st.pos = posAfter α ω t
  created : ∀ b, st.created b=true ↔ IsCreated α t b
  stored : ∀ b w, st.loc b=some w → Active α ω t b w
  cap : ∀ v, (bucket st v).card ≤ Z
  full : ∀ v b, Active α ω t b v → ¬ Below v (st.loc b) → Z ≤ (bucket st v).card

private theorem valid_step {N s t Z : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (ht : t<s)
    (st : ORAMState N (treeDepth N)) (old : Valid Z α ω t st) :
    Valid Z α ω (t+1) (access Z st (α ⟨t,ht⟩) (ω.2 ⟨t,ht⟩)) := by
  let k : Fin s := ⟨t,ht⟩
  let a := α k
  let U := ω.2 k
  let x := st.pos a
  let readySt := prep st a U
  let vs := pathNodes x
  let next := access Z st a U
  change Valid Z α ω (t+1) next
  have readEq : x = oldLabel α ω k := congrFun old.pos a
  have runEq : next = run Z readySt vs := access_run _ _ _ _
  have fields := run_fields Z readySt vs
  have pos : next.pos = posAfter α ω (t+1) := by
    rw [runEq,fields.2]
    change Function.update st.pos a U = _
    simp only [posAfter,dif_pos ht,old.pos]; rfl
  have cr (b) : next.created b=true ↔ IsCreated α (t+1) b := by
    rw [runEq,fields.1,created_step α ht]
    change Function.update st.created a true b = true ↔ b=a ∨ _
    by_cases h : b=a <;> simp [h,old.created]
  have legal : PathLegal st := by
    intro b w e
    obtain ⟨c,h⟩ := old.stored b w e
    rw [old.pos]; exact ((pre_iff α ω t b c w).mp h).1
  obtain ⟨cap,packed⟩ := access_capacity Z st a U legal old.cap
  refine ⟨pos,cr,?_,cap,?_⟩
  · intro b w placed
    have ee : (run Z readySt vs).loc b=some w := runEq ▸ placed
    rcases run_loc Z readySt vs b with unchanged | ⟨_,u,hu,eu,cc,pu⟩
    · obtain ⟨orig,off⟩ := (prep_loc st a b U w).mp (unchanged.symm.trans ee)
      exact (active_step α ω ht b w).mpr (by
        rw [if_neg (show ¬w <+: (oldLabel α ω k).toList by rwa [← readEq])]
        exact old.stored b w orig)
    · have uw := Option.some.inj (eu.symm.trans ee)
      subst w
      have on := (in_path x u).mp hu
      have c : next.created b = true := by rwa [runEq,fields.1]
      have p : u <+: (posAfter α ω (t+1) b).toList := by rw [← pos,runEq,fields.2]; exact pu
      apply (active_step α ω ht b u).mpr
      rw [if_pos (show u <+: (oldLabel α ω k).toList by rwa [← readEq])]
      exact ⟨(cr b).mp c,p⟩
  · intro v b active outside
    by_cases on : v <+: x.toList
    · have cc := (cr b).mpr active.1
      have pre := ((pre_iff α ω _ b active.1 v).mp active.2).1
      exact packed v on b cc (pos ▸ pre) outside
    · have activeOld : Active α ω t b v := by
        have hh := (active_step α ω ht b v).mp active
        rwa [if_neg (show ¬v <+: (oldLabel α ω k).toList by rwa [← readEq])] at hh
      have no : v ∉ vs := by simpa [vs,in_path] using on
      rw [runEq,run_other _ _ _ _ no,show bucket readySt v=bucket st v from prep_off st a U v on]
      apply old.full v b activeOld
      intro prev
      cases e : st.loc b with
      | none => simp [e,Below] at prev
      | some w =>
        have vw : v <+: w := by simpa [e,Below] using prev
        have oldloc : readySt.loc b=some w := (prep_loc _ _ _ _ _).mpr ⟨e,fun h => on (vw.trans h)⟩
        apply outside
        rw [runEq]
        rcases run_loc Z readySt vs b with keep | ⟨hn,_⟩
        · rw [keep,oldloc]; exact vw
        · simp [hn] at oldloc

private theorem valid_at {N s : ℕ} (Z : ℕ) (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (ht : t ≤ s) :
    Valid Z α ω t (stateAt Z (treeDepth N) α ω.1 ω.2 t) := by
  induction t with
  | zero =>
    refine ⟨rfl,?_,?_,?_,?_⟩
    · intro b; simp [stateAt,ORAMState.init,IsCreated]
    · intro b w; simp [stateAt,ORAMState.init]
    · intro v; simp [stateAt,ORAMState.init,bucket]
    · intro v b h; obtain ⟨⟨j,hj,_⟩,_⟩ := h; omega
  | succ t ih =>
    have lt : t<s := by omega
    rw [stateAt,dif_pos lt]
    exact valid_step α ω lt _ (ih (by omega))

/-- At each time the operational stash equals root overflow of the target loads. -/
theorem packing_at {N s : ℕ} (Z : ℕ) (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (ht : t ≤ s) :
    (stashSize Z α ω t : ℝ) = overflowD Z (treeDepth N) (targetLoads α ω t) := by
  classical
  let st := stateAt Z (treeDepth N) α ω.1 ω.2 t
  let T := Finset.univ.filter (IsCreated α t)
  have val : Valid Z α ω t st := valid_at Z α ω t ht
  have mem (b : Fin N) : b ∈ T ↔ IsCreated α t b := by simp [T]
  have bucketEq (v : Node) : T.filter (fun b => st.loc b=some v) = bucket st v := by
    ext b; simp only [Finset.mem_filter,mem,bucket,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨(val.stored b v h).1,h⟩⟩
  have feas : Feasible T (target α ω t) st.loc := fun b _ w e => (val.stored b w e).2
  have cap : WithinCapacity T st.loc Z := fun v => by rw [bucketEq]; exact val.cap v
  have sat : Saturated T (target α ω t) st.loc Z := by
    intro v b hb pre outside; rw [bucketEq]; exact val.full v b ⟨(mem b).mp hb,pre⟩ outside
  have depth (b : Fin N) (_ : b ∈ T) : (target α ω t b).length ≤ treeDepth N := by
    simp [target,List.length_take]
  have eq := stash_eq_overflow T (target α ω t) st.loc Z (treeDepth N) feas cap sat depth
  have stash : stashSize Z α ω t = (T.filter (fun b => st.loc b=none)).card := by
    change (Finset.univ.filter (fun b => st.created b=true ∧ st.loc b=none)).card = _
    congr 1; ext b; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem,val.created]
  rw [stash]
  unfold targetLoads
  simpa only [T,Finset.filter_filter,targetLoads] using eq

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

theorem terminal_packing_all (Z : ℕ) : TerminalPacking Z :=
  fun _ _ _ α ω => packing_at Z α ω _ le_rfl

/-- Two probabilistic comparisons suffice for the capacity threshold. -/
theorem threshold_of_two_comparisons (Z : ℕ) (_hZ : 0 < Z)


    (scan : ∀ L : ℕ, 3 ≤ L →
      ENNReal.ofReal (mean (fun ω => (7/5:ℝ) ^ independentScanOverflow L ω)) ≤ QMoment 4 (L+1) (7/5))
    (comparison : ∀ (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) ,
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList)) :
    HasUEST Z ↔ 4 ≤ Z :=
  threshold_of_packing_and_scan Z _hZ (terminal_packing_all Z) (terminal_packing_all 4) scan comparison

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

theorem small_capacity_tail (Z L d : ℕ) (hz : Z ≤ 3) (hd : 30 ≤ d) (hL : d+19 ≤ L) :
    (1/28:ℝ) < probability (fun ω : Labels (2^L) (2^L) =>
      2^d < stashSize Z (fun i => i) ω (2^L)) :=
  scan_tail_of_region Z L d hz hL (terminal_packing_all Z) (full_scan_surplus L d hd hL)

theorem no_uniform_small (Z : ℕ) (hz : Z ≤ 3) : ¬ HasUEST Z := by
  rintro ⟨C,c,hC,hc,bound⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (28*C/c)
  let d := max 30 n
  have hd : 30 ≤ d := le_max_left _ _
  have nd : n ≤ d := le_max_right _ _
  have grow : (n:ℝ) ≤ ((2^d:ℕ):ℝ) := by exact_mod_cast nd.trans d.lt_two_pow_self.le
  have prod := (div_lt_iff₀ hc).mp (hn.trans_le grow)
  let L := d+19
  have lo := scan_tail_of_region Z L d hz le_rfl (terminal_packing_all Z) (full_scan_surplus L d hd le_rfl)
  have powpos : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  have hi := bound (2^L) powpos (2^L) powpos (fun i => i) (2^d)
  have small : C*Real.exp (-(c*((2^d:ℕ):ℝ))) ≤ 1/28 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (c*((2^d:ℕ):ℝ))]
  exact (not_lt_of_ge (hi.trans small)) lo



theorem threshold_of_scan (Z : ℕ) (hZ : 0 < Z)
    (scan : ∀ L : ℕ, 3 ≤ L →
      ENNReal.ofReal (mean (fun ω => (7/5:ℝ) ^ independentScanOverflow L ω)) ≤
        QMoment 4 (L+1) (7/5)) : HasUEST Z ↔ 4 ≤ Z :=
  threshold_of_two_comparisons Z hZ scan regional_comparison

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Upper
noncomputable section
abbrev Field := List Bool → ℝ

/-- Nonnegative mixed increments, including a repeated increment. -/
structure IncreasingDifferences (F : Field → ℝ) : Prop where
  mono : ∀ {a b : Field}, a ≤ b → F a ≤ F b
  diff : ∀ {a b c : Field}, a ≤ b → 0 ≤ c → F (a+c)-F a ≤ F (b+c)-F b

private theorem addID {F G : Field → ℝ} (hf : IncreasingDifferences F) (hg : IncreasingDifferences G) :
    IncreasingDifferences (fun a => F a+G a) :=
  ⟨fun h => add_le_add (hf.mono h) (hg.mono h), by
    intro a b c ab hc
    have := hf.diff ab hc; have := hg.diff ab hc; linarith⟩

private theorem cutID {F : Field → ℝ} (hf : IncreasingDifferences F) (z : ℝ) :
    IncreasingDifferences (fun a => max (F a-z) 0) := by
  constructor
  · intro a b h; exact max_le_max (sub_le_sub_right (hf.mono h) _) le_rfl
  · intro a b c ab hc
    have m := hf.mono ab
    have mc := hf.mono (add_le_add ab (le_refl c))
    have inc := hf.diff ab hc
    have pos := hf.mono (show a ≤ a+c from le_add_of_nonneg_right hc)
    have pos' := hf.mono (show b ≤ b+c from le_add_of_nonneg_right hc)
    simp only [max_def]; split_ifs <;> linarith

theorem overflow_id (z : ℝ) (h : ℕ) (v : List Bool) :
    IncreasingDifferences (fun a => overflowAux z h a v) := by
  induction h generalizing v with
  | zero => exact ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
  | succ h ih =>
    have coord : IncreasingDifferences (fun a : Field => a v) :=
      ⟨fun h => h v, by intro a b c _ _; simp⟩
    exact cutID (addID (addID coord (ih (v++[false]))) (ih (v++[true]))) z

theorem exponential_id {F : Field → ℝ} (hf : IncreasingDifferences F) (u : ℝ) (hu : 1 ≤ u) :
    IncreasingDifferences (fun a => u ^ F a) := by
  have up : 0 < u := by linarith
  constructor
  · intro a b h; exact Real.rpow_le_rpow_of_exponent_le hu (hf.mono h)
  · intro a b c ab hc
    have non : F a ≤ F (a+c) := hf.mono (le_add_of_nonneg_right hc)
    have e (p q : ℝ) : u^p-u^q = u^q*(u^(p-q)-1) := by rw [Real.rpow_sub up]; field_simp
    rw [e (F (a+c)) (F a),e (F (b+c)) (F b)]
    apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu (hf.mono ab))
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hu (hf.diff ab hc)) _)
      _ (Real.rpow_nonneg up.le _)
    exact sub_nonneg.mpr (Real.one_le_rpow hu (sub_nonneg.mpr non))

theorem moment_id (z : ℝ) (h : ℕ) (v : List Bool) (u : ℝ) (hu : 1 ≤ u) :
    IncreasingDifferences (fun a => u ^ overflowAux z h a v) :=
  exponential_id (overflow_id z h v) u hu

/-- Splitting a simultaneous batch into independent draws dominates a single
categorical placement whenever the expected number of hits in each bin agrees. -/
theorem batch_tangent {F : Field → ℝ} (hf : IncreasingDifferences F)
    (a : Field) (xs : List Field) (hx : ∀ x ∈ xs, 0 ≤ x) :
    F a + (xs.map (fun x => F (a+x)-F a)).sum ≤ F (a+xs.sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, 0 ≤ y := fun y h => hx y (by simp [h])
    have pos : 0 ≤ xs.sum := List.sum_nonneg tail
    have step := hf.diff (show a ≤ a+xs.sum from le_add_of_nonneg_right pos)
      (hx x (by simp))
    have last : a+xs.sum+x = a+(x+xs.sum) := by abel
    rw [last] at step; simp only [List.map_cons,List.sum_cons]; linarith [ih tail]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
open Classical Upper
noncomputable section
abbrev Noise := List Bool → ℕ
def branchNoise (g : ℕ) (l r : Noise) : Noise
  | [] => g
  | b::t => if b then r t else l t
def noiseLaw : ℕ → PMF Noise
  | 0 => PMF.pure 0
  | h+1 => geomHalf.bind fun g => (noiseLaw h).bind fun l => (noiseLaw h).bind fun r =>
      PMF.pure (branchNoise g l r)

def sample (Z : ℕ) {h : ℕ} : Tree h → Noise → ℕ
  | .leaf _,_ => 0
  | .node a l r,g => a+(if seen l && seen r then 0 else g [])+
      sample Z l (fun t => g (false::t)) + sample Z r (fun t => g (true::t)) - Z

theorem sampled_law (Z : ℕ) {h : ℕ} (s : Tree h) :
    law Z s = (noiseLaw h).bind (fun g => PMF.pure (sample Z s g)) := by
  induction s with
  | leaf => simp [noiseLaw,law,sample,PMF.pure_bind]
  | @node h a l r il ir =>
    have load : loadLaw a (seen l && seen r) = geomHalf.bind (fun g =>
        PMF.pure (a+if seen l && seen r then 0 else g)) := by
      cases (seen l && seen r) <;> simp [loadLaw,PMF.bind_const]
    simp only [law,pack,load,il,ir,noiseLaw,PMF.bind_bind,PMF.pure_bind,sample,branchNoise,
      Bool.false_eq_true,if_false,if_true]

def completedField {h : ℕ} (s : Tree h) (g : Noise) (t : List Bool) : ℝ :=
  if t.length < h then ((tally s t + if visited s (t++[false]) && visited s (t++[true]) then 0 else g t : ℕ):ℝ) else 0

private theorem sample_at (Z : ℕ) {h : ℕ} (s : Tree h) (g : Noise) (v : List Bool) (B : Field)
    (e : ∀ t, t.length<h → B (v++t) = completedField s g t) :
    (sample Z s g : ℝ) = overflowAux Z h B v := by
  induction s generalizing g v with
  | leaf => simp [sample,overflowAux]
  | @node h a l r il ir =>
    let c := if seen l && seen r then 0 else g []
    have root : B v = ((a+c:ℕ):ℝ) := by
      simpa [c,completedField,tally,visited] using e [] (by simp)
    have left := il (fun t => g (false::t)) (v++[false]) (fun t ht => by
      simpa [completedField,tally,visited,ht,List.append_assoc] using e (false::t) (by simp; omega))
    have right := ir (fun t => g (true::t)) (v++[true]) (fun t ht => by
      simpa [completedField,tally,visited,ht,List.append_assoc] using e (true::t) (by simp; omega))
    simp only [sample,overflowAux,← left,← right,root]
    change ((a+c+_+_-Z:ℕ):ℝ) = _
    generalize sample Z l (fun t => g (false::t)) = ll
    generalize sample Z r (fun t => g (true::t)) = rr
    by_cases hz : Z ≤ a+c+ll+rr
    · rw [Nat.cast_sub hz]; push_cast
      exact (max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast hz))).symm
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hz)

theorem sample_overflow (Z : ℕ) {h : ℕ} (s : Tree h) (g : Noise) :
    (sample Z s g : ℝ) = overflowAux Z h (completedField s g) [] :=
  sample_at Z s g [] _ (fun _ _ => rfl)

def direction {h : ℕ} (s : Tree h) (x : Leaf h) : Field :=
  fun t => if t.length<h ∧ endsAt s x t then 1 else 0

private theorem field_assign {h : ℕ} (s : Tree h) (x : Leaf h) (g : Noise) :
    completedField (assignPath s x) g = completedField s g + direction s x := by
  funext t; by_cases len : t.length<h
  · simp only [completedField,len,if_true,Pi.add_apply,visited_assign,tally_assign s x t len,
      direction,true_and]
    split_ifs <;> push_cast <;> ring
  · simp [completedField,len,direction]

theorem assignment_mixed {h : ℕ} (Z : ℕ) (s : Tree h) (x y : Leaf h) (g : Noise) (u : ℝ) (hu : 1 ≤ u) :
    u ^ sample Z (assignPath s x) g + u ^ sample Z (assignPath s y) g ≤
      u ^ sample Z s g + u ^ sample Z (assignPath (assignPath s x) y) g := by
  let F := fun a : Field => u ^ overflowAux Z h a []
  have idf : IncreasingDifferences F := moment_id Z h [] u hu
  have v (t : Tree h) : u ^ sample Z t g = F (completedField t g) := by
    rw [← Real.rpow_natCast, sample_at Z t g [] (completedField t g) (fun _ _ => rfl)]
  have pos (z : Leaf h) : 0 ≤ direction s z := by intro t; unfold direction; split <;> norm_num
  have same : direction (assignPath s x) y = direction s y := by
    funext t
    have e : endsAt (assignPath s x) y t ↔ endsAt s y t := by simp only [endsAt,visited_assign]
    by_cases c : t.length<h ∧ endsAt s y t
    · rw [direction,direction,if_pos c,if_pos ⟨c.1,e.mpr c.2⟩]
    · rw [direction,direction,if_neg c,if_neg (fun d => c ⟨d.1,e.mp d.2⟩)]
  have d := idf.diff (show completedField s g ≤ completedField s g+direction s x from
    le_add_of_nonneg_right (pos x)) (pos y)
  simp only [v,field_assign,same]; linarith

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
noncomputable section

def moment (p : PMF ℕ) (u : ℝ) : ℝ≥0∞ := ∑' k, p k * ENNReal.ofReal (u^k)

theorem two_moment {p a b : PMF ℕ} (h : Split p a b) (u : ℝ) :
    moment a u + moment b u = 2*moment p u := by
  have eq : moment p u = half*moment a u + half*moment b u := by
    unfold Split at h
    simp only [moment,h,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  rw [eq,mul_add,← mul_assoc,← mul_assoc,show (2:ℝ≥0∞)*half=1 by norm_num [half,ENNReal.ofReal_div_of_pos]; exact ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul,one_mul]

/-- The same-location fair mixture and the mixed assignment inequality imply
a two-location contraction after averaging the two possible orders. -/
theorem pair_of_assignment_increment {S X : Type} (A R : S → X → S) (V : S → ℝ≥0∞)
    (fair : ∀ s x, V (A s x)+V (R s x)=2*V s)
    (cross : ∀ s x y, V (A s x)+V (A s y) ≤ V s+V (A (A s x) y))
    (s : S) (x y : X) :
    V (R (A s x) y) + V (R (A s y) x) ≤ 2*V s := by
  by_cases hs : V s=⊤
  · simp [hs]
  have finite (t : S) (h : V t ≠ ⊤) (z : X) : V (A t z) ≠ ⊤ ∧ V (R t z) ≠ ⊤ := by
    have h' : V (A t z)+V (R t z) ≠ ⊤ := by rw [fair]; exact ENNReal.mul_ne_top (by simp) h
    exact ENNReal.add_ne_top.mp h'
  have ax := (finite s hs x).1
  have ay := (finite s hs y).1
  have fx := finite (A s x) ax y
  have fy := finite (A s y) ay x
  have rx := congrArg ENNReal.toReal (fair (A s x) y)
  have ry := congrArg ENNReal.toReal (fair (A s y) x)
  have bx := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,fx.1⟩) (cross s x y)
  have by' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,fy.1⟩) (cross s y x)
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨fx.2,fy.2⟩) (ENNReal.mul_ne_top (by simp) hs)).mp
  simp only [ENNReal.toReal_add ax ay,ENNReal.toReal_add ay ax,ENNReal.toReal_add fx.1 fx.2,
    ENNReal.toReal_add fy.1 fy.2,ENNReal.toReal_add hs fx.1,ENNReal.toReal_add hs fy.1,
    ENNReal.toReal_add fx.2 fy.2,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at *
  linarith

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
noncomputable section
private def expect {A : Type} (p : PMF A) (f : A → ℝ≥0∞) := ∑' x, p x*f x

private theorem expect_bind {A B : Type} (p : PMF A) (q : A → PMF B) (f : B → ℝ≥0∞) :
    expect (p.bind q) f = expect p (fun a => expect (q a) f) := by
  unfold expect
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

theorem moment_as_sample (Z : ℕ) {h : ℕ} (s : Tree h) (u : ℝ) :
    moment (law Z s) u = ∑' g, noiseLaw h g * ENNReal.ofReal (u^sample Z s g) := by
  change expect (law Z s) _ = _
  rw [sampled_law,expect_bind]; simp [expect,PMF.pure_apply]

theorem pair_contraction (Z : ℕ) {h : ℕ} (s : Tree h) (x y : Leaf h) (u : ℝ) (hu : 1 ≤ u) :
    moment (law Z (readPath (assignPath s x) y)) u +
    moment (law Z (readPath (assignPath s y) x)) u ≤ 2*moment (law Z s) u := by
  apply pair_of_assignment_increment assignPath readPath (fun t => moment (law Z t) u)
    (fun t z => two_moment (fair_step Z t z) u)
  intro t i j
  simp only [moment_as_sample,← ENNReal.tsum_add,← mul_add]
  apply ENNReal.tsum_le_tsum; intro g
  apply mul_le_mul_of_nonneg_left _ zero_le
  have non (w : Tree h) : 0 ≤ u^sample Z w g := pow_nonneg (zero_le_one.trans hu) _
  simpa only [ENNReal.ofReal_add (non _) (non _)] using
    ENNReal.ofReal_le_ofReal (assignment_mixed Z t i j g u hu)

private theorem expect_add {A : Type} (p : PMF A) (f g : A → ℝ≥0∞) :
    expect p (fun x => f x+g x) = expect p f+expect p g := by
  simp only [expect,mul_add,ENNReal.tsum_add]

private theorem expect_const {A : Type} (p : PMF A) (c : ℝ≥0∞) :
    expect p (fun _ => c)=c := by simp [expect,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem expect_mono {A : Type} (p : PMF A) {f g : A → ℝ≥0∞}
    (h : ∀ a, f a ≤ g a) : expect p f ≤ expect p g :=
  ENNReal.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (h x) zero_le)

private theorem expect_swap {A : Type} (p : PMF A) (f : A → A → ℝ≥0∞) :
    expect p (fun x => expect p (fun y => f y x)) = expect p (fun x => expect p (f x)) := by
  simp only [expect,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; congr 1; funext x; congr 1; funext y; rw [mul_left_comm]

/-- Each cycle draws an assignment and then a read independently from the same
location distribution. It also allows distributions supported on padded leaves. -/
def cycleMoment {h : ℕ} (p : PMF (Leaf h)) (Z : ℕ) (u : ℝ) : ℕ → Tree h → ℝ≥0∞
  | 0,s => moment (law Z s) u
  | n+1,s => expect p (fun x => expect p (fun y => cycleMoment p Z u n (readPath (assignPath s x) y)))

theorem cycles_contract {h : ℕ} (p : PMF (Leaf h)) (Z : ℕ) (u : ℝ) (hu : 1 ≤ u)
    (n : ℕ) (s : Tree h) : cycleMoment p Z u n s ≤ moment (law Z s) u := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let F := fun x y => moment (law Z (readPath (assignPath s x) y)) u
    let E := expect p (fun x => expect p (F x))
    have hle : cycleMoment p Z u (n+1) s ≤ E :=
      expect_mono p (fun x => expect_mono p (fun y => ih _))
    have bound := expect_mono p (fun x => expect_mono p (fun y => pair_contraction Z s x y u hu))
    change expect p (fun x => expect p (fun y => F x y + F y x)) ≤
      expect p (fun _ => expect p (fun _ => 2*moment (law Z s) u)) at bound
    simp only [expect_add,expect_swap p F,expect_const] at bound
    change E+E ≤ 2*moment (law Z s) u at bound
    rw [← two_mul] at bound
    exact hle.trans ((ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp bound)

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
/-- The extra bit fixes one child of every terminal bucket for all reads. -/
def pad : {h : ℕ} → Leaf h → Leaf (h+1)
  | 0,_ => List.Vector.cons false List.Vector.nil
  | _+1,x => List.Vector.cons x.head (pad x.tail)

def lift : {h : ℕ} → Tree h → Tree (h+1)
  | 0,.leaf b => .node 0 (.leaf b) (.leaf false)
  | _+1,.node a l r => .node a (lift l) (lift r)

@[simp] theorem seen_lift {h : ℕ} (s : Tree h) : seen (lift s) = seen s := by
  induction s with
  | leaf b => simp [lift,seen]
  | node a l r il ir => simp [lift,seen,il,ir]

@[simp] theorem lift_empty (h : ℕ) : lift (empty h) = empty (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,lift,ih]

@[simp] theorem read_lift {h : ℕ} (s : Tree h) (x : Leaf h) :
    readPath (lift s) (pad x) = lift (readPath s x) := by
  induction s with
  | leaf b => rfl
  | node a l r il ir => cases dir : x.head <;> simp [lift,pad,readPath,dir,il,ir]

@[simp] theorem assign_lift {h : ℕ} (s : Tree h) (x : Leaf h) :
    assignPath (lift s) (pad x) = lift (assignPath s x) := by
  induction s with
  | leaf b => cases b <;> rfl
  | node a l r il ir => cases dir : x.head <;> cases hl : seen l <;> cases hr : seen r <;>
      simp [lift,pad,assignPath,dir,hl,hr,il,ir]

theorem leaf_is_open {h : ℕ} (s : Tree h) (x : Leaf h) :
    visited (lift s) (x.toList++[true])=false := by
  induction s with
  | leaf b =>
    have e : x.toList=[] := List.eq_nil_of_length_eq_zero x.2
    simp [e,lift,visited,seen]
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases b <;> simp [lift,visited,il,ir]

end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Upper
open OAI.TreeEdit.FiniteProbability Classical
noncomputable section
theorem avg_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (a : ℝ) : mean (fun _ : A => a) = a := by
  have nz : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,nz,← mul_assoc]

theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun x => f x+g x) = mean f + mean g := by simp [mean,Finset.sum_add_distrib,mul_add]

theorem avg_sum {I A : Type*} [Fintype I] [Fintype A] (f : I → A → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by unfold mean; rw [Finset.sum_comm,Finset.mul_sum]

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun x => f (e x)) = mean f := by simp only [mean,Equiv.sum_comp,Fintype.card_congr e]

theorem avg_pair {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun z : A × B => f z.1 z.2) = mean (fun a => mean (f a)) := by
  unfold mean; rw [Fintype.sum_prod_type,← Finset.mul_sum]; simp [Fintype.card_prod,mul_inv_rev,mul_assoc,mul_left_comm]

private theorem avg_coord {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (j : I) (g : A → ℝ) :
    mean (fun z : I → A => g (z j)) = mean g := by
  let f := fun i (a : A) => if i=j then g a else 1
  have fact : mean (fun z : I → A => ∏ i, f i (z i)) = ∏ i, mean (f i) := by
    unfold mean; rw [← Fintype.prod_sum]; simp [Finset.prod_mul_distrib]
  have eq (i) : mean (f i) = if i=j then mean g else 1 := by
    by_cases h : i=j <;> simp [f,h,avg_const]
  simpa [eq,f] using fact

theorem finite_tangent {I : Type*} [Fintype I] {F : Field → ℝ} (hf : IncreasingDifferences F)
    (a : Field) (t : I → Field) (ht : ∀ i, 0 ≤ t i) :
    F a + ∑ i, (F (a+t i)-F a) ≤ F (a+∑ i, t i) := by
  have H (s : Finset I) : F a + ∑ i ∈ s, (F (a+t i)-F a) ≤ F (a+∑ i ∈ s, t i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have pos : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg (fun i _ => ht i)
      have step := hf.diff (show a ≤ a+∑ i ∈ s, t i from le_add_of_nonneg_right pos) (ht j)
      have eq : (a+∑ i ∈ s, t i)+t j = a+(t j+∑ i ∈ s, t i) := by abel
      rw [eq] at step; simp only [Finset.sum_insert hj]; linarith
  exact H _

/-- The components can depend arbitrarily on the outcome. Each shared draw
activates only one component. Independent draws for the components dominate. -/
theorem split_row {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (owner : A → I)
    (load : A → Field) (pos : ∀ y, 0 ≤ load y) (a : Field) {F : Field → ℝ}
    (hf : IncreasingDifferences F) :
    mean (fun y => F (a + load y)) ≤
      mean (fun z : I → A => F (a+∑ i, if owner (z i)=i then load (z i) else 0)) := by
  let t := fun i (y : A) => if owner y=i then load y else 0
  let g := fun i y => F (a+t i y)-F a
  have marginal (i : I) : mean (fun z : I → A => g i (z i)) = mean (g i) := avg_coord i _
  have one (y : A) : F a + ∑ i, g i y = F (a+load y) := by
    have pt (i : I) : g i y = if owner y=i then F (a+load y)-F a else 0 := by
      by_cases h : owner y=i <;> simp [g,t,h]
    simp [pt]
  have lower (z : I → A) : F a + ∑ i, g i (z i) ≤ F (a+∑ i, t i (z i)) :=
    finite_tangent hf a _ (fun i => by dsimp [t]; split <;> simp [pos])
  have h := avg_mono lower
  rw [avg_add,avg_const,avg_sum] at h
  simp_rw [marginal] at h
  rw [← avg_sum,← avg_const (A:=A) (F a),← avg_add] at h
  simpa only [one] using h

theorem translate_avg_id {A : Type} [Fintype A] (t : A → Field) {F : Field → ℝ}
    (hf : IncreasingDifferences F) : IncreasingDifferences (fun a => mean (fun y => F (a+t y))) := by
  constructor
  · intro a b h; exact avg_mono (fun y => hf.mono (add_le_add h (le_refl (t y))))
  · intro a b c ab pos
    have h := avg_mono (fun y => hf.diff (add_le_add ab (le_refl (t y))) pos)
    simpa [mean,Finset.sum_sub_distrib,mul_sub,add_right_comm] using h

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical OAI.TreeEdit.FiniteProbability
noncomputable section

private theorem leaf_avg_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    mean f = mean (fun a => mean (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

/-- Occupancy of a single bin after independent uniform draws. -/
def occupancy {A : Type} [Fintype A] (x : A) {n : ℕ} (y : Fin n → A) : ℕ :=
  ∑ i, if y i=x then 1 else 0

theorem choose_moment {A : Type} [Fintype A] [Nonempty A] (x : A) (n k : ℕ) :
    mean (fun y : Fin n → A => ((occupancy x y).choose k : ℝ)) =
      (n.choose k:ℝ) * ((Fintype.card A:ℝ)⁻¹)^k := by
  let p := (Fintype.card A:ℝ)⁻¹
  have indicator : mean (fun a : A => if a=x then (1:ℝ) else 0)=p := by simp [mean,p]
  induction n generalizing k with
  | zero => cases k <;> simp [occupancy,avg_const]
  | succ n ih =>
    cases k with
    | zero => simp [avg_const]
    | succ k =>
      have pt (a : A) (z : Fin n → A) :
          ((occupancy x (Fin.cons a z)).choose (k+1):ℝ) =
          ((occupancy x z).choose (k+1):ℝ)+(if a=x then (1:ℝ) else 0)*((occupancy x z).choose k:ℝ) := by
        have e : occupancy x (Fin.cons a z) = (if a=x then 1 else 0) + occupancy x z := by
          unfold occupancy
          rw [Fin.sum_univ_succ]; rfl
        rw [e]; by_cases h : a=x
        · simp only [if_pos h,one_mul,Nat.one_add,Nat.choose_succ_succ,Nat.cast_add]; ring
        · simp [h]
      rw [leaf_avg_head n]; simp_rw [pt,avg_add]
      have scale {B : Type} [Fintype B] (c : ℝ) (g : B → ℝ) : mean (fun b => c*g b)=c*mean g := by
        unfold mean; rw [← Finset.mul_sum]; ring
      simp_rw [scale,ih]
      rw [avg_const]
      have mulR (c : ℝ) : mean (fun a : A => (if a=x then (1:ℝ) else 0)*c)=p*c := by
        simp_rw [mul_comm _ c,scale,indicator]
      rw [mulR,Nat.choose_succ_succ,Nat.cast_add,pow_succ]; dsimp [p]; ring

private theorem hinge_choose (m k : ℕ) : m-k ≤ m.choose (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    by_cases h : k ≤ m
    · have pos := Nat.choose_pos h; change m-k ≤ m.choose k.succ at ih; omega
    · omega

private theorem factorial_two (k : ℕ) : 2^k ≤ (k+1).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.factorial_succ]; exact le_trans (Nat.mul_le_mul_right 2 ih) (by nlinarith)

theorem occupancy_call {A : Type} [Fintype A] [Nonempty A] (x : A) (n k : ℕ) (hn : n ≤ Fintype.card A) :
    mean (fun y : Fin n → A => ((occupancy x y-k:ℕ):ℝ)) ≤ ((2:ℝ)⁻¹)^k := by
  have h := avg_mono (fun (y : Fin n → A) => (show ((occupancy x y-k:ℕ):ℝ) ≤ ((occupancy x y).choose (k+1):ℝ) by exact_mod_cast hinge_choose (occupancy x y) k))
  rw [choose_moment] at h
  let p := (Fintype.card A:ℝ)⁻¹
  have np : (n:ℝ)*p ≤ 1 := by
    dsimp [p]; rw [← div_eq_mul_inv,div_le_one (by exact_mod_cast Fintype.card_pos)]; exact_mod_cast hn
  have fac : (0:ℝ)<(k+1).factorial := by positivity
  apply h.trans
  calc
    _ ≤ ((n:ℝ)^(k+1)/(k+1).factorial)*p^(k+1) := mul_le_mul_of_nonneg_right
      (Nat.choose_le_pow_div _ _) (by positivity)
    _ = ((n:ℝ)*p)^(k+1)/(k+1).factorial := by rw [mul_pow]; ring
    _ ≤ 1/(k+1).factorial := div_le_div_of_nonneg_right (pow_le_one₀ (by dsimp [p]; positivity) np) fac.le
    _ ≤ _ := by rw [one_div,inv_pow]; exact inv_anti₀ (by positivity) (by exact_mod_cast factorial_two k)

private theorem geom_atom (g : ℕ) : geomHalf g = ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹) := by
  change ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ g) = _
  congr 1
  simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]

set_option maxHeartbeats 800000 in
theorem geom_call (k : ℕ) :
    ∑' g : ℕ, geomHalf g * ((g-k:ℕ):ℝ≥0∞) = ENNReal.ofReal ((2:ℝ)⁻¹^k) := by
  let f := fun g : ℕ => geomHalf g * ((g-k:ℕ):ℝ≥0∞)
  have init : ∑ g ∈ Finset.range k, f g = 0 := Finset.sum_eq_zero (fun i hi => by
    simp only [f,Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le,Nat.cast_zero,mul_zero])
  have shift := (ENNReal.summable (f:=fun j : ℕ => f (j+k))).sum_add_tsum_nat_add' (f:=f) (k:=k)
  rw [init,zero_add] at shift
  change ∑' g, f g = _
  rw [← shift]
  let a := (2:ℝ)⁻¹
  have term (j : ℕ) : f (j+k) = ENNReal.ofReal (a^(k+1)) * ENNReal.ofReal (j * a^j) := by
    dsimp only [f]
    rw [geom_atom,Nat.add_sub_cancel,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by dsimp [a]; positivity)]
    congr 1; dsimp [a]; rw [inv_pow,inv_pow,show j+k+1=(k+1)+j by omega,pow_add]; ring
  simp_rw [term]; rw [ENNReal.tsum_mul_left]
  have series := hasSum_coe_mul_geometric_of_norm_lt_one (r:=a) (by norm_num [a])
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp [a]; positivity) series.summable,
    series.tsum_eq,← ENNReal.ofReal_mul (by dsimp [a]; positivity)]
  congr 1; dsimp [a]; rw [pow_succ]; ring

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical OAI.TreeEdit.FiniteProbability
noncomputable section
private def slope (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f (j+1)-f j

private def line (f : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then f k else f n+(k-n:ℕ)*slope f n

private theorem line_step (f : ℕ → ℝ) (n k : ℕ) :
    line f (n+1) k = line f n k + (slope f (n+1)-slope f n)*((k-n:ℕ):ℝ) := by
  by_cases h : k ≤ n
  · simp [line,h,h.trans (Nat.le_succ _),Nat.sub_eq_zero_of_le h]
  · have kn : n ≤ k := by omega
    have kn' : n+1 ≤ k := by omega
    by_cases e : k=n+1
    · subst k; simp [line,slope]
    · have lt : ¬k ≤ n+1 := by omega
      simp only [line,if_neg h,if_neg lt,Nat.cast_sub kn,Nat.cast_sub kn',Nat.cast_add_one,slope]
      ring

private theorem line_le (f : ℕ → ℝ) (h : Monotone (slope f)) (n k : ℕ) : line f n k ≤ f k := by
  induction k with
  | zero => simp [line]
  | succ k ih =>
    by_cases le : k+1 ≤ n
    · simp [line,le]
    · have nk : n ≤ k := by omega
      have eq : line f n k = f n+((k-n:ℕ):ℝ)*slope f n := by
        unfold line; split <;> rename_i e
        · have := le_antisymm e nk; subst k; simp
        · rfl
      rw [eq,Nat.cast_sub nk] at ih
      have sl := h (nk.trans (Nat.le_succ _))
      change slope f n ≤ f (k+1)-f k at sl
      simp only [line,if_neg le,Nat.cast_sub (nk.trans (Nat.le_succ _)),Nat.cast_succ]; linarith

/-- A single leaf's full-horizon occupancy is dominated in increasing convex
order by the mission's mean-one geometric load. The right side may be infinite. -/
theorem occupancy_convex {A : Type} [Fintype A] [Nonempty A] (x : A) (n : ℕ)
    (hn : n ≤ Fintype.card A) (f : ℕ → ℝ) (f0 : 0 ≤ f 0) (inc : f 0 ≤ f 1)
    (cv : ∀ k, f (k+1)-f k ≤ f (k+2)-f (k+1)) :
    ENNReal.ofReal (mean (fun y : Fin n → A => f (occupancy x y))) ≤
      ∑' k, geomHalf k * ENNReal.ofReal (f k) := by
  have slopes : Monotone (slope f) := monotone_nat_of_le_succ (fun k => by
    cases k with
    | zero => exact sub_nonneg.mpr inc
    | succ k => exact cv k)
  let X := fun y : Fin n → A => occupancy x y
  let E := fun (g : ℕ → ℝ) => ∑' k, geomHalf k * ENNReal.ofReal (g k)
  have nn (j k : ℕ) : 0 ≤ line f j k := by
    induction j with
    | zero => by_cases h : k=0 <;> simp [line,slope,h,f0]
    | succ j ih =>
      rw [line_step]; exact add_nonneg ih (mul_nonneg (sub_nonneg.mpr (slopes (Nat.le_succ _))) (by positivity))
  have lower (j : ℕ) : ENNReal.ofReal (mean (fun y => line f j (X y))) ≤ E (line f j) := by
    induction j with
    | zero =>
      have c (k : ℕ) : line f 0 k = f 0 := by by_cases h : k=0 <;> simp [line,slope,h]
      simp [c,avg_const,E,ENNReal.tsum_mul_right]
    | succ j ih =>
      let b := slope f (j+1)-slope f j
      have b0 : 0 ≤ b := sub_nonneg.mpr (slopes (Nat.le_succ _))
      have s (k : ℕ) : line f (j+1) k = line f j k + b*((k-j:ℕ):ℝ) := line_step f j k
      have call := ENNReal.ofReal_le_ofReal (occupancy_call x n j hn)
      have non : 0 ≤ mean (fun y => line f j (X y)) := by
        unfold mean; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun y _ => nn j (X y)))
      have call0 : 0 ≤ mean (fun y => ((X y-j:ℕ):ℝ)) := by unfold mean; positivity
      have scale : mean (fun y => b*((X y-j:ℕ):ℝ)) = b*mean (fun y => ((X y-j:ℕ):ℝ)) := by
        unfold mean; rw [← Finset.mul_sum]; ring
      have et : E (line f (j+1)) = E (line f j) + ENNReal.ofReal b * ENNReal.ofReal ((2:ℝ)⁻¹^j) := by
        unfold E
        simp_rw [s,ENNReal.ofReal_add (nn _ _) (mul_nonneg b0 (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul b0,ENNReal.ofReal_natCast,mul_add,mul_left_comm _ (ENNReal.ofReal b)]
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,geom_call]
      simp_rw [s]; rw [avg_add,scale,ENNReal.ofReal_add non (mul_nonneg b0 call0),ENNReal.ofReal_mul b0,et]
      exact add_le_add ih (mul_le_mul_of_nonneg_left call zero_le)
  have lim (y : Fin n → A) : X y ≤ n := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun i => fun _ => show (if y i=x then 1 else 0) ≤ (1:ℕ) by split <;> decide)
    simpa [X,occupancy] using t
  have eq (y : Fin n → A) : line f n (X y) = f (X y) := by simp [line,lim]
  apply le_trans _ (ENNReal.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (line_le f slopes n k)) zero_le))
  simpa only [eq] using lower n

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open OAI.TreeEdit.FiniteProbability
noncomputable section

private theorem coord_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    mean f = mean (fun a => mean (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

/-- Expectation after adding independent geometric counts in the given directions. -/
def geometricLoads (F : Field → ℝ) : (m : ℕ) → (Fin m → Field) → Field → ℝ≥0∞
  | 0,_,a => ENNReal.ofReal (F a)
  | m+1,t,a => ∑' k : ℕ, geomHalf k * geometricLoads F m (fun j => t j.succ) (a+k • t 0)

theorem independent_leaves {A : Type} [Fintype A] [Nonempty A] (n : ℕ) (hn : n ≤ Fintype.card A)
    (F : Field → ℝ) (hf : IncreasingDifferences F) (h0 : ∀ a, 0 ≤ F a)
    (m : ℕ) (label : Fin m → A) (t : Fin m → Field) (ht : ∀ i, 0 ≤ t i) (a : Field) :
    ENNReal.ofReal (mean (fun z : Fin m → Fin n → A =>
      F (a+∑ j, (occupancy (label j) (z j)) • t j))) ≤ geometricLoads F m t a := by
  induction m generalizing a with
  | zero => simp [geometricLoads,avg_const]
  | succ m ih =>
    let B := fun (z : Fin m → Fin n → A) => ∑ j, occupancy (label j.succ) (z j) • t j.succ
    let G := fun b : Field => mean (fun z => F (b+B z))
    have gi : IncreasingDifferences G := translate_avg_id B hf
    let v := t 0
    have vn : 0 ≤ v := ht 0
    let f := fun k : ℕ => G (a+k • v)
    have f0 : 0 ≤ f 0 := by
      unfold f G mean
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => h0 _))
    have grow (k : ℕ) : a+k • v ≤ a+(k+1) • v := by
      rw [succ_nsmul,← add_assoc]; exact le_add_of_nonneg_right vn
    have cv (k : ℕ) : f (k+1)-f k ≤ f (k+2)-f (k+1) := by
      have d := gi.diff (grow k) vn
      simpa only [f,succ_nsmul,← add_assoc] using d
    have c := occupancy_convex (label 0) n hn f f0 (gi.mono (grow 0)) cv
    rw [coord_head m]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc]
    apply c.trans
    unfold geometricLoads
    exact ENNReal.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
      (ih (fun i => label i.succ) (fun i => t i.succ) (fun i => ht i.succ) (a+k • v)) zero_le)

end
end PathORAMCap.Upper
end


section
open OAI.TreeEdit.FiniteProbability
set_option autoImplicit false
namespace PathORAMCap.Upper
noncomputable section
open Classical

theorem avg_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    mean f = mean (fun a => mean (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

def pieces {I A : Type} [Fintype I] (owner : A → I) (load : A → Field) (z : I → A) : Field :=
  ∑ i, if owner (z i)=i then load (z i) else 0

theorem split_array {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (n : ℕ)
    (owner : Fin n → A → I) (load : Fin n → A → Field) (pos : ∀ j y, 0 ≤ load j y)
    (a : Field) {F : Field → ℝ} (hf : IncreasingDifferences F) :
    mean (fun z : Fin n → A => F (a+∑ j, load j (z j))) ≤
      mean (fun z : Fin n → I → A => F (a+∑ j, pieces (owner j) (load j) (z j))) := by
  induction n generalizing a with
  | zero => simp [avg_const]
  | succ n ih =>
    rw [avg_head n,avg_head n (fun z : Fin (n+1) → I → A => _)]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc]
    let G := fun b : Field => mean (fun z : Fin n → I → A => F
      (b + ∑ j, pieces (owner j.succ) (load j.succ) (z j)))
    have GI : IncreasingDifferences G := translate_avg_id _ hf
    apply le_trans _ (split_row (owner 0) (load 0) (pos 0) a GI)
    apply avg_mono; intro y
    exact ih (fun i => owner i.succ) (fun i => load i.succ) (fun i => pos i.succ) (a+load 0 y)

abbrev ScanLeaf (L : ℕ) := Leaf (treeDepth (2^L))

/-- Conditional target for one assigned leaf with all read paths fixed. -/
def fixedTarget {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L)) (y : ScanLeaf L) :=
  scanTarget (fun _ => y,r) i

def unit (v : List Bool) : Field := fun w => if v=w then 1 else 0

def owner {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L)) (y : ScanLeaf L) : Option (ScanLeaf L) :=
  if fixedTarget r i y = y.toList then some y else none

/-- The internal nodes still receive at most one assignment per slot. Each leaf
is given a separate fresh uniform draw in every slot, even before its first read. -/
def splitLoad {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L))
    (z : Option (ScanLeaf L) → ScanLeaf L) : Field :=
  (if owner r i (z none)=none then unit (fixedTarget r i (z none)) else 0) +
  ∑ x : ScanLeaf L, if z (some x)=x then unit x.toList else 0

private theorem pieces_le {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L))
    (z : Option (ScanLeaf L) → ScanLeaf L) :
    pieces (owner r i) (fun y => unit (fixedTarget r i y)) z ≤ splitLoad r i z := by
  unfold pieces splitLoad; rw [Fintype.sum_option]
  apply add_le_add
  · split_ifs <;> exact le_rfl
  apply Finset.sum_le_sum; intro x _
  by_cases h : fixedTarget r i (z (some x))=(z (some x)).toList
  · by_cases y : z (some x)=x <;> simp [owner,h,y] at * <;> simp_all
  · simp only [owner,if_neg h,reduceCtorEq,if_false]
    split
    · intro w; dsimp [unit]; split <;> norm_num
    · exact le_rfl

private theorem dependent_load {L : ℕ} (a r : Fin (2^L) → ScanLeaf L) :
    (fun v => (((Finset.univ.filter fun i => scanTarget (a,r) i=v).card):ℝ)) =
      ∑ i, unit (fixedTarget r i (a i)) := by
  funext v
  rw [Finset.sum_apply,Finset.natCast_card_filter]
  rfl

def splitMoment (L : ℕ) (u : ℝ) : ℝ :=
  mean (fun r : Fin (2^L) → ScanLeaf L => mean (fun z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L =>
    u ^ overflowAux 4 (L+1) (∑ i, splitLoad r i (z i)) []))


private def scanFunction (L : ℕ) (u : ℝ) (a : Field) := u ^ overflowAux 4 (L+1) a []

private theorem scan_point (L : ℕ) (u : ℝ) (ω : Labels (2^L) (2^L)) :
    u ^ independentScanOverflow L ω =
      scanFunction L u (∑ i, unit (fixedTarget ω.2 i (ω.1 i))) := by
  unfold independentScanOverflow overflowD scanFunction
  apply congrArg (fun a : Field => u ^ overflowAux 4 (L+1) a [])
  exact dependent_load (L:=L) ω.1 ω.2

private theorem avg_swap {A : Type} [Fintype A] (f : A → A → ℝ) :
    mean (fun ω : A × A => f ω.2 ω.1) = mean (fun r => mean (f r)) :=
  (avg_equiv (Equiv.prodComm A A) (fun z => f z.1 z.2)).trans (avg_pair f)

private theorem transfer_mean {A B : Type} {ia ja : Fintype A} {ib jb : Fintype B}
    {f : A → ℝ} {g : B → ℝ} (h : @mean A ia f ≤ @mean B ib g) :
    @mean A ja f ≤ @mean B jb g := by
  obtain rfl := Subsingleton.elim ia ja; obtain rfl := Subsingleton.elim ib jb; exact h

private theorem conditioned_le (L : ℕ) (r : Fin (2^L) → ScanLeaf L) (F : Field → ℝ)
    (hf : IncreasingDifferences F) :
    mean (fun a : Fin (2^L) → ScanLeaf L => F (∑ i, unit (fixedTarget r i (a i)))) ≤
    mean (fun z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L => F (∑ i, splitLoad r i (z i))) := by
  have pos (i : Fin (2^L)) (y : ScanLeaf L) : 0 ≤ unit (fixedTarget r i y) := by
    intro w; dsimp [unit]; split <;> norm_num
  have sp := split_array (2^L) (owner r) (fun i y => unit (fixedTarget r i y)) pos 0 hf
  simp only [zero_add] at sp
  let H := fun z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L =>
    F (∑ i, pieces (owner r i) (fun y => unit (fixedTarget r i y)) (z i))
  have sp' : mean (fun a : Fin (2^L) → ScanLeaf L => F (∑ i, unit (fixedTarget r i (a i)))) ≤
      mean H := transfer_mean sp
  apply sp'.trans
  exact avg_mono (fun z => hf.mono (Finset.sum_le_sum (fun i _ => pieces_le r i (z i))))

theorem scan_le_split (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    mean (fun ω => u ^ independentScanOverflow L ω) ≤ splitMoment L u := by
  let X := fun (r a : Fin (2^L) → ScanLeaf L) => scanFunction L u (∑ i, unit (fixedTarget r i (a i)))
  have point := congrArg mean (funext (scan_point L u))
  exact point.le.trans ((avg_swap X).le.trans (avg_mono
    (fun r => conditioned_le L r (scanFunction L u) (moment_id 4 (L+1) [] u hu))))

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical OAI.TreeEdit.FiniteProbability
noncomputable section

abbrev Draws (L : ℕ) := Fin (2^L) → ScanLeaf L
def internalField {L : ℕ} (r b : Draws L) : Field :=
  ∑ i, if owner r i (b i)=none then unit (fixedTarget r i (b i)) else 0

private def leafIndex (L : ℕ) := (Fintype.equivFin (ScanLeaf L)).symm

private def rearrange (L : ℕ) : (Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L) ≃
    Draws L × (Fin (Fintype.card (ScanLeaf L)) → Draws L) :=
  (Equiv.piComm (fun (_ : Fin (2^L)) (_ : Option (ScanLeaf L)) => ScanLeaf L)).trans
    (Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) ((leafIndex L).symm.arrowCongr (Equiv.refl _))))

private theorem all_loads {L : ℕ} (r : Draws L) (z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L) :
    ∑ i, splitLoad r i (z i) = internalField r ((rearrange L z).1) +
      ∑ j, occupancy (leafIndex L j) ((rearrange L z).2 j) • unit (leafIndex L j).toList := by
  unfold splitLoad; rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  rw [← Equiv.sum_comp (leafIndex L) (fun x => ∑ i, if z i (some x)=x then unit x.toList else 0)]
  apply Finset.sum_congr rfl; intro j _
  have coord (i : Fin (2^L)) : (rearrange L z).2 j i = z i (some (leafIndex L j)) := rfl
  unfold occupancy; rw [← Finset.sum_nsmul_assoc]; apply Finset.sum_congr rfl; intro i _
  rw [coord]; by_cases hit : z i (some (leafIndex L j))=leafIndex L j <;> simp [hit]

private theorem split_average (L : ℕ) (u : ℝ) :
    splitMoment L u = mean (fun r : Draws L => mean (fun b : Draws L =>
      mean (fun z : Fin (Fintype.card (ScanLeaf L)) → Draws L =>
      u ^ overflowAux 4 (L+1) (internalField r b +
        ∑ j, occupancy (leafIndex L j) (z j) • unit (leafIndex L j).toList) []))) := by
  unfold splitMoment; congr 1; funext r
  let H := fun (b : Draws L) (z : Fin (Fintype.card (ScanLeaf L)) → Draws L) =>
    u ^ overflowAux 4 (L+1) (internalField r b +
        ∑ j, occupancy (leafIndex L j) (z j) • unit (leafIndex L j).toList) []
  rw [← avg_pair H,← avg_equiv (rearrange L) (fun p => H p.1 p.2)]
  congr 1; funext z
  exact congrArg (fun a => u ^ overflowAux 4 (L+1) a []) (all_loads r z)

def eAvg {A : Type} [Fintype A] (f : A → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card A:ℝ≥0∞)⁻¹ * ∑ x, f x

private theorem avg_le_eAvg {A : Type} [Fintype A] [Nonempty A] {f : A → ℝ} {g : A → ℝ≥0∞}
    (h0 : ∀ x, 0 ≤ f x) (hg : ∀ x, ENNReal.ofReal (f x) ≤ g x) : ENNReal.ofReal (mean f) ≤ eAvg g := by
  unfold mean eAvg
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hg i)) zero_le

private theorem avg_nonneg {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => h i))

/-- Internal assignments use the original categorical routing after fixing all the reads.
All terminal leaf loads are independent mean-one geometric variables. -/
def geometricLeafMoment (L : ℕ) (u : ℝ) : ℝ≥0∞ :=
  eAvg (fun r : Draws L => eAvg (fun b : Draws L =>
    geometricLoads (fun a => u ^ overflowAux 4 (L+1) a []) _
      (fun j => unit (leafIndex L j).toList) (internalField r b)))

theorem split_le_geometric (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ENNReal.ofReal (splitMoment L u) ≤ geometricLeafMoment L u := by
  rw [split_average]
  have pos := zero_le_one.trans hu
  apply avg_le_eAvg (fun _ => avg_nonneg (fun _ => avg_nonneg (fun _ => Real.rpow_nonneg pos _)))
  intro r; apply avg_le_eAvg (fun _ => avg_nonneg (fun _ => Real.rpow_nonneg pos _))
  intro b
  apply independent_leaves _ _ _ (moment_id 4 (L+1) [] u hu) (fun _ => Real.rpow_nonneg pos _)
  · intro j w; dsimp [unit]; split <;> norm_num
  · simp [ScanLeaf,Leaf,treeDepth,Nat.clog_pow 2 L (by decide)]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Exposure Classical
noncomputable section

theorem ea_mono {A : Type} [Fintype A] {f g : A → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : eAvg f ≤ eAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) zero_le

theorem ea_const {A : Type} [Fintype A] [Nonempty A] (z : ℝ≥0∞) : eAvg (fun _ : A => z)=z := by
  simp only [eAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp),one_mul]

theorem ea_add {A : Type} [Fintype A] (f g : A → ℝ≥0∞) :
    eAvg (fun x => f x+g x) = eAvg f+eAvg g := by simp [eAvg,Finset.sum_add_distrib,mul_add]

theorem ea_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ≥0∞) :
    eAvg (fun x => f (e x))=eAvg f := by simp only [eAvg,Equiv.sum_comp,Fintype.card_congr e]

theorem ea_pair {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ≥0∞) :
    eAvg (fun z : A × B => f z.1 z.2)=eAvg (fun a => eAvg (f a)) := by
  unfold eAvg; rw [Fintype.sum_prod_type,← Finset.mul_sum,Fintype.card_prod,Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),mul_assoc]

theorem ea_swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ≥0∞) :
    eAvg (fun a => eAvg (f a)) = eAvg (fun b => eAvg (fun a => f a b)) := by
  rw [← ea_pair f,← ea_pair (fun b a => f a b)]
  exact (ea_equiv (Equiv.prodComm B A) (fun p => f p.1 p.2)).symm

theorem ea_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ≥0∞) :
    eAvg f=eAvg (fun a => eAvg (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← ea_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact ea_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

def value {h : ℕ} (s : Tree h) (u : ℝ) := moment (law 4 (lift s)) u
def post {h : ℕ} (s : Tree h) (u : ℝ) := eAvg (fun y : Leaf h => value (readPath s y) u)

private theorem one_pair {h : ℕ} (s : Tree h) (u : ℝ) (hu : 1 ≤ u) :
    eAvg (fun x : Leaf h => post (assignPath s x) u) ≤ value s u := by
  let F := fun x y => value (readPath (assignPath s x) y) u
  have bound (x y : Leaf h) : F x y+F y x ≤ 2*value s u := by
    simpa only [F,value,assign_lift,read_lift] using pair_contraction 4 (lift s) (pad x) (pad y) u hu
  have a := ea_mono (fun x => ea_mono (fun y => bound x y))
  simp only [ea_const,ea_add] at a
  rw [← ea_swap F,← two_mul] at a
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp a

def fixedRun {h : ℕ} (s : Tree h) {n : ℕ} (z : Fin n → Leaf h × Leaf h) :=
  run s (fun i => (some (z i).2, some (z i).1))

theorem finite_cycles {h : ℕ} (n : ℕ) (s : Tree h) (u : ℝ) (hu : 1 ≤ u) :
    eAvg (fun z : Fin n → Leaf h × Leaf h => post (fixedRun s z) u) ≤ post s u := by
  induction n with
  | zero => simp [fixedRun,run,ea_const]
  | succ n ih =>
    rw [ea_head n,ea_swap]
    refine (ea_mono (fun t => ?_)).trans ih
    let v := fixedRun s t
    change eAvg (fun p : Leaf h × Leaf h => post (assignPath (readPath v p.1) p.2) u) ≤ post v u
    rw [ea_pair (fun a b => post (assignPath (readPath v a) b) u)]
    exact ea_mono (fun a => one_pair (readPath v a) u hu)

theorem empty_post (h : ℕ) (u : ℝ) : post (empty h) u = QMoment 4 (h+1) u := by
  unfold post value
  have e (x : Leaf h) : law 4 (lift (readPath (empty h) x)) = QLaw 4 (h+1) := by
    rw [← read_lift,lift_empty,first_read_law _ _ _ (seen_empty _),empty_law]
  simp only [e,ea_const]; rfl

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
open Classical
noncomputable section

def profile {h : ℕ} (g : Noise) (x : Leaf h) := g x.toList
def combine {h : ℕ} (l r : Leaf h → ℕ) (x : Leaf (h+1)) :=
  if x.head then r x.tail else l x.tail

def profileLaw : (h : ℕ) → PMF (Leaf h → ℕ)
  | 0 => geomHalf.bind fun g => PMF.pure (fun _ => g)
  | h+1 => (profileLaw h).bind fun l => (profileLaw h).bind fun r => PMF.pure (combine l r)

theorem leaf_marginal (h : ℕ) :
    (noiseLaw (h+1)).bind (fun g => PMF.pure (profile (h:=h) g)) = profileLaw h := by
  induction h with
  | zero =>
    simp only [noiseLaw,profileLaw,PMF.bind_bind,PMF.pure_bind]
    congr 1; funext g; congr 1; funext x
    simp [profile,List.eq_nil_of_length_eq_zero x.2,branchNoise]
  | succ h ih =>
    have e (g : ℕ) (l r : Noise) : profile (h:=h+1) (branchNoise g l r) = combine (profile l) (profile r) := by
      funext x; obtain ⟨b,t,rfl⟩ : ∃ b t, List.Vector.cons b t=x := ⟨_,_,x.cons_head_tail⟩
      cases b <;> rfl
    conv_lhs => rw [noiseLaw]
    rw [profileLaw,← ih]; simp only [PMF.bind_bind,PMF.pure_bind,e,PMF.bind_const]

private def leafConsEquiv (h : ℕ) : Bool × Leaf h ≃ Leaf (h+1) where
  toFun p := List.Vector.cons p.1 p.2
  invFun x := (x.head,x.tail)
  left_inv := by rintro ⟨b,t⟩; rfl
  right_inv x := x.cons_head_tail

theorem profile_atom (h : ℕ) (k : Leaf h → ℕ) : profileLaw h k = ∏ x, geomHalf (k x) := by
  induction h with
  | zero =>
    have e (j : ℕ) : k=(fun _ => j) ↔ k List.Vector.nil=j := by
      constructor
      · intro he; exact congrFun he List.Vector.nil
      · intro he; funext x
        have nil : x = List.Vector.nil := Subtype.ext (List.eq_nil_of_length_eq_zero x.2)
        rwa [nil]
    have all : (Finset.univ : Finset (Leaf 0)) = {List.Vector.nil} := by
      ext x; simp [show x=List.Vector.nil from Subtype.ext (List.eq_nil_of_length_eq_zero x.2)]
    simp [profileLaw,PMF.bind_apply,PMF.pure_apply,e,all]
  | succ h ih =>
    let l := fun x : Leaf h => k (List.Vector.cons false x)
    let r := fun x : Leaf h => k (List.Vector.cons true x)
    have e (a b : Leaf h → ℕ) : k=combine a b ↔ a=l ∧ b=r := by
      constructor
      · intro he
        exact ⟨funext (fun x => (congrFun he (List.Vector.cons false x)).symm),
          funext (fun x => (congrFun he (List.Vector.cons true x)).symm)⟩
      · rintro ⟨rfl,rfl⟩; funext x
        obtain ⟨z,t,rfl⟩ : ∃ z t, List.Vector.cons z t=x := ⟨_,_,x.cons_head_tail⟩
        cases z <;> rfl
    rw [← Equiv.prod_comp (leafConsEquiv h) (fun x => geomHalf (k x)),Fintype.prod_prod_type,Fintype.prod_bool]
    simp only [profileLaw,PMF.bind_apply,PMF.pure_apply,e,ite_and]
    rw [tsum_eq_single l (fun a ha => by simp [ha])]
    simp [mul_ite,l,r,ih,leafConsEquiv,mul_comm]

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical Exposure
noncomputable section

private theorem loads_sum (F : Field → ℝ) (m : ℕ) (t : Fin m → Field) (a : Field) :
    geometricLoads F m t a = ∑' k : Fin m → ℕ, (∏ i, geomHalf (k i)) *
      ENNReal.ofReal (F (a+∑ i, k i • t i)) := by
  induction m generalizing a with
  | zero => simp [geometricLoads]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).tsum_eq (fun k =>
      (∏ i, geomHalf (k i)) * ENNReal.ofReal (F (a+∑ i, k i • t i))),ENNReal.tsum_prod']
    simp only [geometricLoads,ih,← ENNReal.tsum_mul_left,Fin.consEquiv_apply,Fin.prod_univ_succ,
      Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc,mul_assoc]

theorem geometric_as_profile {h m : ℕ} (e : Fin m ≃ Leaf h) (F : Field → ℝ) (a : Field)
    (t : Leaf h → Field) :
    geometricLoads F m (fun j => t (e j)) a =
      ∑' k : Leaf h → ℕ, profileLaw h k * ENNReal.ofReal (F (a+∑ x, k x • t x)) := by
  rw [loads_sum,← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq]
  apply tsum_congr; intro k
  rw [profile_atom,← Equiv.prod_comp e,← Equiv.sum_comp e]
  simp

theorem geometric_as_noise {h m : ℕ} (e : Fin m ≃ Leaf h) (F : Field → ℝ) (a : Field) (t : Leaf h → Field) :
    geometricLoads F m (fun j => t (e j)) a =
      ∑' g, noiseLaw (h+1) g * ENNReal.ofReal (F (a+∑ x, (g x.toList) • t x)) := by
  rw [geometric_as_profile e,← leaf_marginal]
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro g
  simp [PMF.pure_apply,profile]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap.Upper
open Classical Exposure Boundary
noncomputable section
def scanWindow {L : ℕ} (r b : Draws L) : Window (2^L) (treeDepth (2^L)) :=
  fun i => (some (b i),some (r i))

private theorem full_stop {L : ℕ} (r b : Draws L) (i : Fin (2^L)) (v : List Bool) :
    stops (scanWindow r b) i v ↔ scanTarget (b,r) i = v := by
  have e (t : List Bool) : reaches (scanWindow r b) i t ↔ t <+: scanTarget (b,r) i := by
    simp [prefix_scanTarget_iff,reaches,scanWindow,hits]
  simp only [stops,e]; constructor
  · rintro ⟨⟨w,eq⟩,h⟩; cases w with
    | nil => simpa using eq.symm
    | cons c tail => exact False.elim (h c ⟨tail,by simpa [List.append_assoc] using eq⟩)
  · rintro eq; rw [eq]; exact ⟨by simp,fun c h => by have := h.length_le; simp at this⟩

theorem full_scan_internal {L : ℕ} (r b : Draws L) (t : List Bool) (ht : t.length<treeDepth (2^L)) :
    internalField r b t = tally (run (empty _) (scanWindow r b)) t := by
  rw [counts _ _ ht,Finset.natCast_card_filter]
  unfold internalField; rw [Finset.sum_apply]; apply Finset.sum_congr rfl; intro i _
  have same : scanTarget (b,r) i = fixedTarget r i (b i) := rfl
  have neq : t ≠ (b i).toList := fun e => by rw [e] at ht; simpa using ht
  by_cases h : fixedTarget r i (b i) = (b i).toList
  · simp [owner,h,full_stop,same,unit,Ne.symm neq]
  · simp [owner,h,full_stop,same,unit]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical Exposure
noncomputable section

private theorem lift_count {h : ℕ} (s : Tree h) (t : List Bool) (ht : t.length<h) :
    tally (lift s) t = tally s t := by
  induction s generalizing t with
  | leaf => omega
  | node a l r il ir =>
    cases t with
    | nil => rfl
    | cons b t => cases b <;> simp [lift,tally,il,ir,show t.length<_ by simp at ht; omega]

private theorem internal_short {L : ℕ} (r b : Draws L) (t : List Bool) (ht : treeDepth (2^L) ≤ t.length) :
    internalField r b t = 0 := by
  unfold internalField; rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro i _
  have pre : fixedTarget r i (b i) <+: (b i).toList := List.take_prefix _ _
  by_cases e : fixedTarget r i (b i)=t
  · have full : fixedTarget r i (b i)=(b i).toList := pre.eq_of_length_le (by simpa [e] using ht)
    simp [owner,full]
  · unfold owner; split_ifs <;> simp [unit,e]

private def leaves {h : ℕ} (g : Noise) : Field := ∑ x : Leaf h, g x.toList • unit x.toList

private theorem leaf_off {h : ℕ} (g : Noise) (t : List Bool) (ht : t.length ≠ h) : leaves (h:=h) g t=0 := by
  unfold leaves; rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro x _
  have e : x.toList ≠ t := fun he => ht (by rw [← he]; exact x.2)
  simp [Pi.smul_apply,unit,e]

private theorem leaf_on {h : ℕ} (g : Noise) (x : Leaf h) : leaves (h:=h) g x.toList=g x.toList := by
  unfold leaves; rw [Finset.sum_apply,Finset.sum_eq_single x]
  · simp [Pi.smul_apply,unit]
  · intro y _ neq
    have e : y.toList ≠ x.toList := fun he => neq (Subtype.ext he)
    simp [Pi.smul_apply,unit,e]
  · simp

def endTree {L : ℕ} (r b : Draws L) := run (empty _) (scanWindow r b)

private theorem terminal_field {L : ℕ} (r b : Draws L) (y : ScanLeaf L) (g : Noise) :
    internalField r b + leaves (h:=treeDepth (2^L)) g ≤ completedField (lift (readPath (endTree r b) y)) g := by
  let D := treeDepth (2^L)
  let s := readPath (endTree r b) y
  intro t; change internalField r b t + leaves (h:=D) g t ≤ completedField (lift s) g t
  rcases lt_trichotomy t.length D with lt | eq | gt
  · rw [leaf_off g t lt.ne,add_zero,full_scan_internal r b t lt]
    unfold completedField; rw [if_pos (show t.length<D+1 by omega),lift_count s t lt]
    dsimp only [s]; rw [tally_read]; exact_mod_cast Nat.le_add_right _ _
  · let x : Leaf D := ⟨t,eq⟩
    have on := leaf_on g x
    change leaves (h:=D) g t = g t at on
    have open' := leaf_is_open s x
    change visited (lift s) (t++[true])=false at open'
    rw [on,internal_short r b t eq.ge,zero_add]
    unfold completedField; rw [if_pos (show t.length<treeDepth (2^L)+1 by change t.length<D+1; omega)]
    simp only [open',Bool.and_false,
      Bool.false_eq_true,if_false]
    exact_mod_cast Nat.le_add_left _ _
  · rw [leaf_off g t gt.ne',internal_short r b t gt.le,zero_add]
    unfold completedField; split <;> positivity

def completedValue {h : ℕ} (s : Tree h) (u : ℝ) := moment (law 4 (lift s)) u

theorem geometric_below_terminal (L : ℕ) (u : ℝ) (hu : 1 ≤ u) (r b : Draws L) (y : ScanLeaf L) :
    geometricLoads (fun a => u ^ overflowAux 4 (L+1) a []) _
      (fun j => unit (((Fintype.equivFin (ScanLeaf L)).symm j).toList)) (internalField r b) ≤
    completedValue (readPath (endTree r b) y) u := by
  let D := treeDepth (2^L)
  have depth : D=L := by simp [D,treeDepth,Nat.clog_pow 2 L (by decide)]
  rw [geometric_as_noise (h:=D) (Fintype.equivFin (ScanLeaf L)).symm _ _ (fun x => unit x.toList),
    completedValue,moment_as_sample]
  apply ENNReal.tsum_le_tsum; intro g
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast,sample_overflow]
  apply Real.rpow_le_rpow_of_exponent_le hu
  change overflowAux 4 (L+1) (internalField r b+leaves (h:=D) g) [] ≤ overflowAux 4 (D+1) _ []
  conv_lhs => arg 2; rw [← depth]
  exact (overflow_id 4 (D+1) []).mono (terminal_field r b y g)

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
open OAI.TreeEdit.FiniteProbability
namespace PathORAMCap
/-- The internal-node comparison is the remaining premise for Proposition 4.3. -/
theorem proposition_4_3_of_internal_bound (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N)
    (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2)
    (internal : Upper.geometricLeafMoment (treeDepth N) u ≤ QMoment 4 (treeDepth N + 1) u) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u := by
  apply proposition_4_3_of_scan_comparisons N hN s hs α u hu1 hu2
    (lemma_4_12_of_terminal_upper N hN s hs α (fun ω => (packing_at 4 α ω s le_rfl).le))
  exact (ENNReal.ofReal_le_ofReal (Upper.scan_le_split _ u hu1.le)).trans
    ((Upper.split_le_geometric _ u hu1.le).trans internal)

end PathORAMCap
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap
open Upper Exposure
open OAI.TreeEdit.FiniteProbability
noncomputable section

/-- The extra read after the scan preserves its observed internal counts.
Averaging over this read pairs every assignment with an independent read. -/
theorem geometric_scan_comparison (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    geometricLeafMoment L u ≤ QMoment 4 (L+1) u := by
  let D := treeDepth (2^L)
  let P := fun (r b : Draws L) => post (endTree r b) u
  have local_le (r b : Draws L) : geometricLoads (fun a => u ^ overflowAux 4 (L+1) a []) _
      (fun j => unit (((Fintype.equivFin (ScanLeaf L)).symm j).toList)) (internalField r b) ≤ P r b := by
    rw [← ea_const (A:=ScanLeaf L) (geometricLoads _ _ _ _)]
    exact ea_mono (fun y => geometric_below_terminal L u hu r b y)
  have first : geometricLeafMoment L u ≤ eAvg (fun r => eAvg (P r)) :=
    ea_mono (fun r => ea_mono (local_le r))
  let e := Equiv.arrowProdEquivProdArrow (Fin (2^L)) (fun _ => ScanLeaf L) (fun _ => ScanLeaf L)
  have rel : eAvg (fun r => eAvg (P r)) =
      eAvg (fun z : Fin (2^L) → ScanLeaf L × ScanLeaf L => post (fixedRun (empty D) z) u) := by
    exact (ea_pair P).symm.trans (ea_equiv e (fun z => P z.1 z.2)).symm
  have depth : D = L := by simp [D,treeDepth,Nat.clog_pow 2 L (by decide)]
  exact first.trans (rel.le.trans ((finite_cycles (2^L) (empty D) u hu).trans
    (by rw [empty_post,depth])))

theorem capacity_four_scan (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ENNReal.ofReal (mean (fun ω => u ^ independentScanOverflow L ω)) ≤ QMoment 4 (L+1) u :=
  (ENNReal.ofReal_le_ofReal (scan_le_split L u hu)).trans
    ((split_le_geometric L u hu).trans (geometric_scan_comparison L u hu))

theorem actual_capacity_four_moment (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s)
    (α : Fin s → Fin N) (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u :=
  proposition_4_3_of_internal_bound N hN s hs α u hu1 hu2 (geometric_scan_comparison _ _ hu1.le)

end
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap

theorem capacity_threshold (Z : ℕ) (hZ : 0 < Z) : HasUEST Z ↔ 4 ≤ Z :=
  threshold_of_scan Z hZ (fun L _ => capacity_four_scan L (7/5) (by norm_num))

end PathORAMCap
end

open PathORAMCap OAI.TreeEdit.FiniteProbability
theorem solution (Z : ℕ) (hZ : 0 < Z) : HasUEST Z ↔ 4 ≤ Z :=
  capacity_threshold Z hZ
#print axioms solution
