-- Prove2me | solution 1 for PathORAMCap.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:52.446906+00:00
-- url     : https://prove2.me/submissions/43c50167-7405-4c0d-8c02-e4d0bc921e7f

import Definitions.hex_9e.hex_c4.Def_PathORAMCap_QLaw
import Definitions.hex_2f.hex_b5.Def_PathORAMCap_Leaf
import Definitions.hex_88.hex_b0.Def_PathORAMCap_targetLoads
import Definitions.hex_41.hex_a1.Def_OAI_Combinatorics_TreeEdit_FiniteProbability
import Definitions.hex_57.hex_86.Def_PathORAMCap_regionF
import Definitions.hex_be.hex_48.Def_PathORAMCap_overflowAux
import Mathlib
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

open PathORAMCap OAI.TreeEdit.FiniteProbability
theorem solution (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) :=
  regional_comparison L H K d n hH hK hd hn1 hn2 v
#print axioms solution
