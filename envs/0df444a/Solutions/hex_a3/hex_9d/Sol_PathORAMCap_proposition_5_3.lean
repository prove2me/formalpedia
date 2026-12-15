-- Prove2me | solution 1 for PathORAMCap.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:47.465944+00:00
-- url     : https://prove2.me/submissions/c119b83a-e031-494c-ae1f-24d48ff833ec

import Definitions.hex_9e.hex_c4.Def_PathORAMCap_QLaw
import Definitions.hex_2f.hex_b5.Def_PathORAMCap_Leaf
import Definitions.hex_88.hex_b0.Def_PathORAMCap_targetLoads
import Definitions.hex_41.hex_a1.Def_OAI_Combinatorics_TreeEdit_FiniteProbability
import Definitions.hex_57.hex_86.Def_PathORAMCap_regionF
import Definitions.hex_be.hex_48.Def_PathORAMCap_overflowAux
import Mathlib
import Definitions.hex_ce.hex_8c.Def_PathORAMCap_HasUEST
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

open PathORAMCap
theorem finite_certificate_solution : ENNReal.ofReal (11 / 2) < QCapMean 3 14 32 := FiniteSurplus.finite_surplus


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

set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability
theorem full_scan_surplus (L d : ℕ) (hd : 30 ≤ d) (hdL : d + 19 ≤ L) (v : Leaf d) :
    5 < mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L 14 32 (2 ^ (d + 19)) ω v.toList) :=
  proposition_5_3_of_lemma_5_4 regional_comparison L d hd hdL v
end PathORAMCap

open PathORAMCap OAI.TreeEdit.FiniteProbability
theorem solution (L d : ℕ) (hd : 30 ≤ d) (hdL : d + 19 ≤ L) (v : Leaf d) :
    5 < mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L 14 32 (2 ^ (d + 19)) ω v.toList) :=
  full_scan_surplus L d hd hdL v
#print axioms solution
