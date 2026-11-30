-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:21.774916+00:00
-- url     : https://prove2.me/submissions/0e79ba38-9b73-4364-969a-c5f55ab8973c

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Definitions.hex_42.hex_9a.Def_CommThresholdPR_StrongConverse_Simulation

-- ===== inlined module B1_Tree =====

/-! # CT.B1_Tree — path factorization of private-coin trees, grafting, padding (fork B1) -/

noncomputable section
open scoped BigOperators ENNReal

namespace CommThresholdPR.StrongConverse
namespace B1

variable {X Y A B : Type}

/-! ## Padding -/

def pad (M : ℕ) (l : List Bool) : Fin M → Option Bool := fun i => l[i.val]?

def unpad {M : ℕ} (v : Fin M → Option Bool) : List Bool := (List.ofFn v).filterMap id

theorem ofFn_pad (M : ℕ) (l : List Bool) (hl : l.length ≤ M) :
    List.ofFn (pad M l) = l.map some ++ List.replicate (M - l.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, pad]
    by_cases hi : i < l.length
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [hi]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp only [List.getElem_replicate]
      simp [List.getElem?_eq_none (by omega : l.length ≤ i)]

theorem unpad_pad (M : ℕ) (l : List Bool) (hl : l.length ≤ M) : unpad (pad M l) = l := by
  unfold unpad
  rw [ofFn_pad M l hl, List.filterMap_append]
  simp [List.filterMap_map]

/-! ## Path factorization -/

def qA : BinaryTree X Y A B → List Bool → X → ℝ≥0∞
  | .leaf _ _, [], _ => 1
  | .leaf _ _, _ :: _, _ => 0
  | .alice _ _ _, [], _ => 0
  | .alice bit l _, false :: h, x => bit x false * qA l h x
  | .alice bit _ r, true :: h, x => bit x true * qA r h x
  | .bob _ _ _, [], _ => 0
  | .bob _ l _, false :: h, x => qA l h x
  | .bob _ _ r, true :: h, x => qA r h x

def qB : BinaryTree X Y A B → List Bool → Y → ℝ≥0∞
  | .leaf _ _, [], _ => 1
  | .leaf _ _, _ :: _, _ => 0
  | .alice _ _ _, [], _ => 0
  | .alice _ l _, false :: h, y => qB l h y
  | .alice _ _ r, true :: h, y => qB r h y
  | .bob _ _ _, [], _ => 0
  | .bob bit l _, false :: h, y => bit y false * qB l h y
  | .bob bit _ r, true :: h, y => bit y true * qB r h y

def lA : BinaryTree X Y A B → List Bool → X → PMF A
  | .leaf a _, _, x => a x
  | .alice _ l _, [], x => lA l [] x
  | .alice _ l _, false :: h, x => lA l h x
  | .alice _ _ r, true :: h, x => lA r h x
  | .bob _ l _, [], x => lA l [] x
  | .bob _ l _, false :: h, x => lA l h x
  | .bob _ _ r, true :: h, x => lA r h x

def lB : BinaryTree X Y A B → List Bool → Y → PMF B
  | .leaf _ b, _, y => b y
  | .alice _ l _, [], y => lB l [] y
  | .alice _ l _, false :: h, y => lB l h y
  | .alice _ _ r, true :: h, y => lB r h y
  | .bob _ l _, [], y => lB l [] y
  | .bob _ l _, false :: h, y => lB l h y
  | .bob _ _ r, true :: h, y => lB r h y

def leaves : BinaryTree X Y A B → Finset (List Bool)
  | .leaf _ _ => {[]}
  | .alice _ l r => (leaves l).image (List.cons false) ∪ (leaves r).image (List.cons true)
  | .bob _ l r => (leaves l).image (List.cons false) ∪ (leaves r).image (List.cons true)

/-- Map of an injective function evaluated. -/
theorem map_apply_inj {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hf.ne hb.symm]

theorem map_apply_not_range {α β : Type} (p : PMF α) (f : α → β) (c : β)
    (hc : ∀ a, f a ≠ c) : (p.map f) c = 0 := by
  rw [PMF.map_apply]; simp [fun a => (hc a).symm]

theorem cons_map_apply {α : Type} (p : PMF (List Bool × α)) (v : Bool) (h : List Bool) (z : α) :
    (p.map fun w => (v :: w.1, w.2)) (h, z) =
      match h with
      | [] => 0
      | u :: h' => if u = v then p (h', z) else 0 := by
  cases h with
  | nil => exact map_apply_not_range _ _ _ (fun w => by simp)
  | cons u h' =>
    by_cases huv : u = v
    · subst huv
      simp only [if_true]
      exact map_apply_inj p (fun w => (u :: w.1, w.2))
        (fun w1 w2 hw => by
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hw
          exact Prod.ext hw.1 hw.2) (h', z)
    · simp only [huv, if_false]
      exact map_apply_not_range _ _ _ (fun w => by simp [Ne.symm huv])

theorem run_apply (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) (a : A) (b : B) :
    t.run x y (h, a, b) = qA t h x * qB t h y * lA t h x a * lB t h y b := by
  induction t generalizing h with
  | leaf pa pb =>
    simp only [BinaryTree.run]
    rw [PMF.bind_apply]
    cases h with
    | nil =>
      simp only [qA, qB, lA, lB, one_mul]
      rw [tsum_eq_single a]
      · congr 1
        exact map_apply_inj (pb y) (fun bv => (([] : List Bool), a, bv))
          (fun b1 b2 hb => by simpa using hb) b
      · intro a' ha'
        rw [map_apply_not_range]; · simp
        intro bv; simp only [ne_eq, Prod.mk.injEq, true_and, not_and]; intro h; exact absurd h ha'
    | cons u h' =>
      simp only [qA, zero_mul]
      refine ENNReal.tsum_eq_zero.2 (fun a' => ?_)
      rw [map_apply_not_range]; · simp
      intro bv; simp
  | alice bit l r ihl ihr =>
    simp only [BinaryTree.run]
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [cons_map_apply, cons_map_apply]
    cases h with
    | nil => simp [qA]
    | cons u h' =>
      cases u <;> simp [qA, qB, lA, lB, ihl, ihr, mul_assoc]
  | bob bit l r ihl ihr =>
    simp only [BinaryTree.run]
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [cons_map_apply, cons_map_apply]
    cases h with
    | nil => simp [qA]
    | cons u h' =>
      cases u <;> simp [qA, qB, lA, lB, ihl, ihr] <;> ring


theorem mem_leaves_of_qA_ne_zero (t : BinaryTree X Y A B) (h : List Bool) (x : X)
    (hq : qA t h x ≠ 0) : h ∈ leaves t := by
  induction t generalizing h with
  | leaf pa pb => cases h with
    | nil => simp [leaves]
    | cons u h' => simp [qA] at hq
  | alice bit l r ihl ihr => cases h with
    | nil => simp [qA] at hq
    | cons u h' =>
      cases u
      · simp only [qA, ne_eq, mul_eq_zero, not_or] at hq
        simp [leaves, ihl h' hq.2]
      · simp only [qA, ne_eq, mul_eq_zero, not_or] at hq
        simp [leaves, ihr h' hq.2]
  | bob bit l r ihl ihr => cases h with
    | nil => simp [qA] at hq
    | cons u h' =>
      cases u
      · simp only [qA] at hq; simp [leaves, ihl h' hq]
      · simp only [qA] at hq; simp [leaves, ihr h' hq]

theorem length_le_height_of_mem_leaves (t : BinaryTree X Y A B) (h : List Bool)
    (hh : h ∈ leaves t) : h.length ≤ t.height := by
  induction t generalizing h with
  | leaf pa pb => simp [leaves] at hh; subst hh; simp
  | alice bit l r ihl ihr =>
    simp only [leaves, Finset.mem_union, Finset.mem_image] at hh
    rcases hh with ⟨h', hm, rfl⟩ | ⟨h', hm, rfl⟩
    · have := ihl h' hm; simp [BinaryTree.height]; omega
    · have := ihr h' hm; simp [BinaryTree.height]; omega
  | bob bit l r ihl ihr =>
    simp only [leaves, Finset.mem_union, Finset.mem_image] at hh
    rcases hh with ⟨h', hm, rfl⟩ | ⟨h', hm, rfl⟩
    · have := ihl h' hm; simp [BinaryTree.height]; omega
    · have := ihr h' hm; simp [BinaryTree.height]; omega

theorem mem_leaves_of_run_ne_zero (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool)
    (a : A) (b : B) (hr : t.run x y (h, a, b) ≠ 0) : h ∈ leaves t := by
  rw [run_apply] at hr
  apply mem_leaves_of_qA_ne_zero t h x
  intro h0; apply hr; simp [h0]

theorem length_le_of_mem_support_run (t : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ (t.run x y).support) : z.1.length ≤ t.height :=
  length_le_height_of_mem_leaves t _ (mem_leaves_of_run_ne_zero t x y z.1 z.2.1 z.2.2 hz)

theorem sum_leaves_qA_qB (t : BinaryTree X Y A B) (x : X) (y : Y) :
    ∑ h ∈ leaves t, qA t h x * qB t h y = 1 := by
  induction t with
  | leaf pa pb => simp [leaves, qA, qB]
  | alice bit l r ihl ihr =>
    simp only [leaves]
    rw [Finset.sum_union, Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h)]
    · simp only [qA, qB, mul_assoc, ← Finset.mul_sum, ihl, ihr, mul_one]
      have := (bit x).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at this
      rw [add_comm]; exact this
    · rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_image] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := hb; simp at h
  | bob bit l r ihl ihr =>
    simp only [leaves]
    rw [Finset.sum_union, Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h)]
    · simp only [qA, qB, mul_left_comm _ (bit y _), ← Finset.mul_sum, ihl, ihr, mul_one]
      have := (bit y).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at this
      rw [add_comm]; exact this
    · rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_image] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := hb; simp at h

/-! ## Splitting a concatenated transcript at a leaf of `t` -/

def splitT : BinaryTree X Y A B → List Bool → List Bool × List Bool
  | .leaf _ _, l => ([], l)
  | .alice _ _ _, [] => ([], [])
  | .alice _ l _, false :: rest => ((false :: (splitT l rest).1), (splitT l rest).2)
  | .alice _ _ r, true :: rest => ((true :: (splitT r rest).1), (splitT r rest).2)
  | .bob _ _ _, [] => ([], [])
  | .bob _ l _, false :: rest => ((false :: (splitT l rest).1), (splitT l rest).2)
  | .bob _ _ r, true :: rest => ((true :: (splitT r rest).1), (splitT r rest).2)

theorem splitT_append (t : BinaryTree X Y A B) (h u : List Bool) (hh : h ∈ leaves t) :
    splitT t (h ++ u) = (h, u) := by
  induction t generalizing h with
  | leaf pa pb => simp [leaves] at hh; subst hh; simp [splitT]
  | alice bit l r ihl ihr =>
    simp only [leaves, Finset.mem_union, Finset.mem_image] at hh
    rcases hh with ⟨h', hm, rfl⟩ | ⟨h', hm, rfl⟩
    · simp [splitT, ihl h' hm]
    · simp [splitT, ihr h' hm]
  | bob bit l r ihl ihr =>
    simp only [leaves, Finset.mem_union, Finset.mem_image] at hh
    rcases hh with ⟨h', hm, rfl⟩ | ⟨h', hm, rfl⟩
    · simp [splitT, ihl h' hm]
    · simp [splitT, ihr h' hm]

/-! ## Deterministic continuations and grafting -/

theorem randomize_run (d : DecisionTree X Y A B) (x : X) (y : Y) :
    d.randomize.run x y = PMF.pure (d.run x y) := by
  induction d with
  | leaf a b => simp [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_map]
  | alice f l r ihl ihr =>
    simp only [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind]
    cases f x <;> simp [ihl, ihr, PMF.pure_map]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind]
    cases f y <;> simp [ihl, ihr, PMF.pure_map]

def graftD : BinaryTree X Y A B → (List Bool → DecisionTree X Y A B) → BinaryTree X Y A B
  | .leaf _ _, c => (c []).randomize
  | .alice bit l r, c => .alice bit (graftD l (fun h => c (false :: h)))
      (graftD r (fun h => c (true :: h)))
  | .bob bit l r, c => .bob bit (graftD l (fun h => c (false :: h)))
      (graftD r (fun h => c (true :: h)))

theorem graftD_run (t : BinaryTree X Y A B) (c : List Bool → DecisionTree X Y A B) (x : X)
    (y : Y) : (graftD t c).run x y = (t.run x y).map
      (fun z => (z.1 ++ ((c z.1).run x y).1, ((c z.1).run x y).2)) := by
  induction t generalizing c with
  | leaf pa pb =>
    simp only [graftD, randomize_run, BinaryTree.run, PMF.map_bind, PMF.map_comp]
    have : ∀ av : A, ((pb y).map (((fun z : List Bool × A × B =>
        (z.1 ++ ((c z.1).run x y).1, ((c z.1).run x y).2)) ∘
          fun bv => (([] : List Bool), av, bv)))) = PMF.pure ((c []).run x y) := by
      intro av
      have := PMF.map_const (pb y) ((c []).run x y)
      rw [← this]; rfl
    simp only [this, PMF.bind_const]
  | alice bit l r ihl ihr =>
    simp only [graftD, BinaryTree.run, PMF.map_bind]
    congr 1; funext v
    cases v <;> simp [ihl, ihr, PMF.map_comp, Function.comp_def]
  | bob bit l r ihl ihr =>
    simp only [graftD, BinaryTree.run, PMF.map_bind]
    congr 1; funext v
    cases v <;> simp [ihl, ihr, PMF.map_comp, Function.comp_def]


/-! ## Finite expectations over `finiteRun` -/

open Classical in
theorem finiteRun_apply_eq_sum [Fintype A] [Fintype B] (t : BinaryTree X Y A B) (x : X) (y : Y)
    (z : t.Trace × A × B) :
    t.finiteRun x y z = ∑ w ∈ (leaves t ×ˢ (Finset.univ ×ˢ Finset.univ) :
        Finset (List Bool × A × B)),
      if z = (pad (t.height + 1) w.1, w.2) then t.run x y w else 0 := by
  unfold BinaryTree.finiteRun
  rw [PMF.map_apply]
  convert tsum_eq_sum (s := (leaves t ×ˢ (Finset.univ ×ˢ Finset.univ) :
        Finset (List Bool × A × B))) ?_ using 1
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  · infer_instance
  intro w hw
  have : t.run x y w = 0 := by
    by_contra hne
    apply hw
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact mem_leaves_of_run_ne_zero t x y w.1 w.2.1 w.2.2 hne
  simp [this]

open Classical in
theorem sum_finiteRun [Fintype A] [Fintype B] (t : BinaryTree X Y A B) (x : X) (y : Y)
    (F : t.Trace × A × B → ℝ) :
    ∑ z, (t.finiteRun x y z).toReal * F z =
      ∑ h ∈ leaves t, ∑ a, ∑ b, (t.run x y (h, a, b)).toReal * F (pad (t.height + 1) h, a, b) := by
  have hfin : ∀ w, t.run x y w ≠ ⊤ := fun w => PMF.apply_ne_top _ _
  have key : ∀ z, (t.finiteRun x y z).toReal = ∑ w ∈ (leaves t ×ˢ (Finset.univ ×ˢ Finset.univ) :
        Finset (List Bool × A × B)),
      if z = (pad (t.height + 1) w.1, w.2) then (t.run x y w).toReal else 0 := by
    intro z
    rw [finiteRun_apply_eq_sum, ENNReal.toReal_sum (fun w _ => by split_ifs <;> simp [hfin])]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs <;> simp
  simp_rw [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_product, Finset.sum_congr rfl (fun h _ => Finset.sum_product _ _ _)]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun b _ => ?_)))
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

/-! ## Unary sending in decision trees -/

theorem sendAliceList_run {C : Type} [Nonempty C] (p : X → C) (k : C → DecisionTree X Y A B)
    (l : List C) (x : X) (y : Y) (hx : p x ∈ l) :
    ((DecisionTree.sendAliceList p k l).run x y).2 = ((k (p x)).run x y).2 ∧
    ((DecisionTree.sendAliceList p k l).run x y).1.length ≤
      l.length + ((k (p x)).run x y).1.length := by
  induction l with
  | nil => simp at hx
  | cons c cs ih =>
    by_cases hc : p x = c
    · subst hc
      simp [DecisionTree.sendAliceList, DecisionTree.run]
    · have hx' : p x ∈ cs := by simpa [hc] using hx
      obtain ⟨h1, h2⟩ := ih hx'
      simp only [DecisionTree.sendAliceList, DecisionTree.run, hc, decide_false,
        Bool.false_eq_true, if_false, List.length_cons]
      exact ⟨h1, by omega⟩

theorem sendBobList_run {C : Type} [Nonempty C] (p : Y → C) (k : C → DecisionTree X Y A B)
    (l : List C) (x : X) (y : Y) (hy : p y ∈ l) :
    ((DecisionTree.sendBobList p k l).run x y).2 = ((k (p y)).run x y).2 ∧
    ((DecisionTree.sendBobList p k l).run x y).1.length ≤
      l.length + ((k (p y)).run x y).1.length := by
  induction l with
  | nil => simp at hy
  | cons c cs ih =>
    by_cases hc : p y = c
    · subst hc
      simp [DecisionTree.sendBobList, DecisionTree.run]
    · have hy' : p y ∈ cs := by simpa [hc] using hy
      obtain ⟨h1, h2⟩ := ih hy'
      simp only [DecisionTree.sendBobList, DecisionTree.run, hc, decide_false,
        Bool.false_eq_true, if_false, List.length_cons]
      exact ⟨h1, by omega⟩

end B1
end CommThresholdPR.StrongConverse

-- ===== inlined module B1_Graft =====

/-! # CT.B1_Graft — information of a grafted tree, Fano bound (fork B1) -/

noncomputable section
open scoped BigOperators ENNReal

namespace CommThresholdPR.StrongConverse
namespace B1

variable {X Y A B : Type}

theorem pmf_map_congr {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr (fun a => ?_)
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

section Graft
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Joint law of inputs, padded transcript and outputs of a private tree. -/
def Jt (t : BinaryTree X Y A B) (μ : PMF (X × Y)) : PMF (X × Y × t.Trace × A × B) :=
  μ.bind fun xy => (t.finiteRun xy.1 xy.2).map fun z => (xy.1, xy.2, z)

theorem mem_support_Jt (t : BinaryTree X Y A B) (μ : PMF (X × Y))
    (ω : X × Y × t.Trace × A × B) (hω : ω ∈ (Jt t μ).support) :
    ∃ h : List Bool, μ (ω.1, ω.2.1) ≠ 0 ∧ t.run ω.1 ω.2.1 (h, ω.2.2.2.1, ω.2.2.2.2) ≠ 0 ∧
      ω.2.2.1 = pad (t.height + 1) h := by
  rw [Jt, PMF.mem_support_bind_iff] at hω
  obtain ⟨xy, hxy, hz⟩ := hω
  rw [PMF.support_map] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  unfold BinaryTree.finiteRun at hz
  rw [PMF.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w.1, hxy, hw, rfl⟩

theorem tree_law_eq (t : BinaryTree X Y A B) (μ : PMF (X × Y)) :
    t.law μ = (Jt t μ).map (fun ω =>
      (⟨ω.1, ω.2.1, ω.2.2.2.1, ω.2.2.2.2, ω.2.2.1⟩ : Record X Y A B t.Trace)) := by
  simp only [BinaryTree.law, Jt, PMF.map_bind, PMF.map_comp]
  rfl

/-- The record map giving the grafted tree's law from `Jt`. -/
def graftRec (t : BinaryTree X Y A B) (c : List Bool → DecisionTree X Y A B)
    (ω : X × Y × t.Trace × A × B) : Record X Y A B (graftD t c).Trace :=
  ⟨ω.1, ω.2.1, ((c (unpad ω.2.2.1)).run ω.1 ω.2.1).2.1,
    ((c (unpad ω.2.2.1)).run ω.1 ω.2.1).2.2,
    pad ((graftD t c).height + 1) (unpad ω.2.2.1 ++ ((c (unpad ω.2.2.1)).run ω.1 ω.2.1).1)⟩

theorem graft_law_eq (t : BinaryTree X Y A B) (c : List Bool → DecisionTree X Y A B)
    (μ : PMF (X × Y)) : (graftD t c).law μ = (Jt t μ).map (graftRec t c) := by
  simp only [BinaryTree.law, Jt, PMF.map_bind]
  congr 1; funext xy
  simp only [BinaryTree.finiteRun, graftD_run, PMF.map_comp]
  apply pmf_map_congr
  intro w hw
  have hl := length_le_of_mem_support_run t _ _ w hw
  have : unpad (pad (t.height + 1) w.1) = w.1 := unpad_pad _ _ (by omega)
  simp only [Function.comp, graftRec]
  change _ = (⟨xy.1, xy.2, ((c (unpad (pad (t.height + 1) w.1))).run xy.1 xy.2).2.1,
    ((c (unpad (pad (t.height + 1) w.1))).run xy.1 xy.2).2.2,
    pad ((graftD t c).height + 1) (unpad (pad (t.height + 1) w.1) ++
      ((c (unpad (pad (t.height + 1) w.1))).run xy.1 xy.2).1)⟩ : Record X Y A B _)
  rw [this]
  rfl

/-- Padded continuation transcript. -/
def upVar (t : BinaryTree X Y A B) (c : List Bool → DecisionTree X Y A B) (N : ℕ)
    (ω : X × Y × t.Trace × A × B) : Fin (N + 1) → Option Bool :=
  pad (N + 1) ((c (unpad ω.2.2.1)).run ω.1 ω.2.1).1

theorem graft_info_le (t : BinaryTree X Y A B) (c : List Bool → DecisionTree X Y A B) (N : ℕ)
    (hN : ∀ h x y, ((c h).run x y).1.length ≤ N) (μ : PMF (X × Y)) :
    (graftD t c).info μ ≤ t.info μ + 2 * entropy (Jt t μ) (upVar t c N) := by
  set J := Jt t μ with hJ
  let hp : X × Y × t.Trace × A × B → t.Trace := fun ω => ω.2.2.1
  let up := upVar t c N
  let G := (graftD t c).height + 1
  let gv : t.Trace × (Fin (N + 1) → Option Bool) → (graftD t c).Trace :=
    fun q => pad G (unpad q.1 ++ unpad q.2)
  let fv : (graftD t c).Trace → t.Trace × (Fin (N + 1) → Option Bool) :=
    fun V => (pad (t.height + 1) (splitT t (unpad V)).1, pad (N + 1) (splitT t (unpad V)).2)
  have key : ∀ ω ∈ J.support, (graftRec t c ω).v = gv (hp ω, up ω) ∧
      (hp ω, up ω) = fv (graftRec t c ω).v := by
    intro ω hω
    obtain ⟨h, _, hrun, hhp⟩ := mem_support_Jt t μ ω hω
    have hleaf := mem_leaves_of_run_ne_zero t _ _ _ _ _ hrun
    have hlen := length_le_height_of_mem_leaves t h hleaf
    have hun : unpad ω.2.2.1 = h := by rw [hhp]; exact unpad_pad _ _ (by omega)
    set U := ((c h).run ω.1 ω.2.1).1 with hU
    have hUlen : U.length ≤ N := hN _ _ _
    have hup : up ω = pad (N + 1) U := by
      show pad (N + 1) ((c (unpad ω.2.2.1)).run ω.1 ω.2.1).1 = _; rw [hun]
    have hv : (graftRec t c ω).v = pad G (h ++ U) := by
      show pad G (unpad ω.2.2.1 ++ ((c (unpad ω.2.2.1)).run ω.1 ω.2.1).1) = _
      rw [hun]
    -- length of the full transcript
    have hfull : (h ++ U).length ≤ (graftD t c).height := by
      have hmem : ((h ++ U), ((c h).run ω.1 ω.2.1).2) ∈ ((graftD t c).run ω.1 ω.2.1).support := by
        rw [graftD_run, PMF.support_map]
        exact ⟨(h, ω.2.2.2.1, ω.2.2.2.2), hrun, rfl⟩
      exact length_le_of_mem_support_run _ _ _ _ hmem
    refine ⟨?_, ?_⟩
    · rw [hv, hup]
      show pad G (h ++ U) = pad G (unpad ω.2.2.1 ++ unpad (pad (N + 1) U))
      rw [hun, unpad_pad _ _ (by omega)]
    · rw [hv]
      show (ω.2.2.1, up ω) = (pad (t.height + 1) (splitT t (unpad (pad G (h ++ U)))).1,
        pad (N + 1) (splitT t (unpad (pad G (h ++ U)))).2)
      rw [unpad_pad _ _ (by omega), splitT_append t h U hleaf, hup, hhp]
  have hX : cmi ((graftD t c).law μ) Record.x Record.v Record.y =
      cmi J (fun ω => ω.1) (fun ω => (hp ω, up ω)) (fun ω => ω.2.1) := by
    rw [graft_law_eq, cmi_map]
    exact cmi_congr_ae J _ _ _ _ _ _ id id gv fv id id (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ω hω => (key ω hω).1) (fun ω hω => (key ω hω).2) (fun _ _ => rfl) (fun _ _ => rfl)
  have hY : cmi ((graftD t c).law μ) Record.y Record.v Record.x =
      cmi J (fun ω => ω.2.1) (fun ω => (hp ω, up ω)) (fun ω => ω.1) := by
    rw [graft_law_eq, cmi_map]
    exact cmi_congr_ae J _ _ _ _ _ _ id id gv fv id id (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ω hω => (key ω hω).1) (fun ω hω => (key ω hω).2) (fun _ _ => rfl) (fun _ _ => rfl)
  have hT : t.info μ = cmi J (fun ω => ω.1) hp (fun ω => ω.2.1) +
      cmi J (fun ω => ω.2.1) hp (fun ω => ω.1) := by
    rw [BinaryTree.info, tree_law_eq, cmi_map, cmi_map]
  have e1 : cmi J (fun ω => ω.1) up (fun ω => (ω.2.1, hp ω)) ≤ entropy J up :=
    (cmi_le_condEntropy_right _ _ _ _).trans (condEntropy_le_entropy _ _ _)
  have e2 : cmi J (fun ω => ω.2.1) up (fun ω => (ω.1, hp ω)) ≤ entropy J up :=
    (cmi_le_condEntropy_right _ _ _ _).trans (condEntropy_le_entropy _ _ _)
  rw [BinaryTree.info, hX, hY, hT, cmi_chain, cmi_chain]
  linarith

end Graft

/-! ## Fano-type bound -/

theorem entropy_le_fano {Ω Z : Type} [Fintype Ω] [Fintype Z] (p : PMF Ω) (f : Ω → Z) (z0 : Z) :
    entropy p f ≤ WildeQIT.binaryEntropy (prob p (fun ω => f ω ≠ z0)) +
      prob p (fun ω => f ω ≠ z0) * Real.logb 2 (Fintype.card Z) := by
  classical
  let ind : Ω → Bool := fun ω => decide (f ω ≠ z0)
  have h1 : entropy p f ≤ entropy p (fun ω => (f ω, ind ω)) := entropy_le_pair p f ind
  have h2 : entropy p (fun ω => (f ω, ind ω)) = entropy p ind + condEntropy p f ind := by
    unfold condEntropy; ring
  have h3 : entropy p ind = WildeQIT.binaryEntropy (prob p (fun ω => f ω ≠ z0)) := by
    rw [entropy_bool]
    congr 1
    exact prob_congr p (fun ω _ => by simp [ind])
  have hq : prob p (fun ω => ind ω = true) = prob p (fun ω => f ω ≠ z0) :=
    prob_congr p (fun ω _ => by simp [ind])
  have h4 : condEntropy p f ind ≤ prob p (fun ω => f ω ≠ z0) * Real.logb 2 (Fintype.card Z) := by
    rw [condEntropy_eq_sum, Fintype.sum_bool]
    have hf : prob p (fun ω => ind ω = false) * entropy (condition p (fun ω => ind ω = false)) f
        = 0 := by
      by_cases h0 : prob p (fun ω => ind ω = false) = 0
      · rw [h0, zero_mul]
      · have hpos : 0 < prob p (fun ω => ind ω = false) :=
          lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm h0)
        have : entropy (condition p (fun ω => ind ω = false)) f =
            entropy (condition p (fun ω => ind ω = false)) (fun _ => z0) := by
          apply entropy_congr
          intro ω hω
          rw [mem_support_condition _ _ hpos] at hω
          simpa [ind] using hω.2
        rw [this, entropy_const, mul_zero]
    rw [hf, add_zero, hq]
    exact mul_le_mul_of_nonneg_left (entropy_le_logb_card _ _) (prob_nonneg _ _)
  linarith

end B1
end CommThresholdPR.StrongConverse

-- ===== inlined module B1_Repair =====

/-! # CT.B1_Repair — the zero-error repair of a protocol (fork B1) -/

noncomputable section
open scoped BigOperators ENNReal

namespace CommThresholdPR.StrongConverse
namespace B1

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## Derandomizing the outputs at a leaf -/

theorem exists_min_weighted {α : Type} [Fintype α] [Nonempty α] (w : PMF α) (f : α → ℝ) :
    ∃ a, f a ≤ ∑ a', (w a').toReal * f a' := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, ?_⟩
  calc f a = ∑ a', (w a').toReal * f a := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
    _ ≤ ∑ a', (w a').toReal * f a' :=
      Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (ha a' (Finset.mem_univ _))
        ENNReal.toReal_nonneg)

theorem exists_det [Nonempty A] [Nonempty B] (c : X → Y → A → B → ℝ) (pa : X → PMF A)
    (pb : Y → PMF B) :
    ∃ ab : (X → A) × (Y → B), ∑ x, ∑ y, c x y (ab.1 x) (ab.2 y) ≤
      ∑ x, ∑ y, ∑ a' : A, ∑ b' : B, (pa x a').toReal * (pb y b').toReal * c x y a' b' := by
  choose a ha using fun x => exists_min_weighted (pa x)
    (fun a' => ∑ y, ∑ b', (pb y b').toReal * c x y a' b')
  choose b hb using fun y => exists_min_weighted (pb y) (fun b' => ∑ x, c x y (a x) b')
  refine ⟨(a, b), ?_⟩
  calc ∑ x, ∑ y, c x y (a x) (b y) = ∑ y, ∑ x, c x y (a x) (b y) := Finset.sum_comm
    _ ≤ ∑ y, ∑ b' : B, (pb y b').toReal * ∑ x, c x y (a x) b' :=
        Finset.sum_le_sum (fun y _ => hb y)
    _ = ∑ x, ∑ y, ∑ b' : B, (pb y b').toReal * c x y (a x) b' := by
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ ≤ ∑ x, ∑ a' : A, (pa x a').toReal * ∑ y, ∑ b' : B, (pb y b').toReal * c x y a' b' :=
        Finset.sum_le_sum (fun x _ => ha x)
    _ = ∑ x, ∑ y, ∑ a' : A, ∑ b' : B, (pa x a').toReal * (pb y b').toReal * c x y a' b' := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b' _ => ?_))
        ring

/-! ## The minimum positive input mass -/

def muMin (μ : PMF (X × Y)) : ℝ := by
  classical
  exact if h : (Finset.univ.filter (fun xy => μ xy ≠ 0)).Nonempty then
    (Finset.univ.filter (fun xy => μ xy ≠ 0)).inf' h (fun xy => (μ xy).toReal) else 1

theorem muMin_pos (μ : PMF (X × Y)) : 0 < muMin μ := by
  classical
  unfold muMin
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    exact ENNReal.toReal_pos hxy (PMF.apply_ne_top _ _)
  · exact one_pos

theorem muMin_le (μ : PMF (X × Y)) (xy : X × Y) (hxy : μ xy ≠ 0) : muMin μ ≤ (μ xy).toReal := by
  classical
  unfold muMin
  have hmem : xy ∈ Finset.univ.filter (fun xy => μ xy ≠ 0) := by simp [hxy]
  rw [dif_pos ⟨xy, hmem⟩]
  exact Finset.inf'_le _ hmem

/-! ## Leaf quantities of a protocol -/

section Quantities
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (π : Protocol X Y A B)

def alpha (r : Fin π.publicSize) (h : List Bool) (x : X) : ℝ :=
  (π.publicLaw r).toReal * (qA (π.tree r) h x).toReal

def beta (r : Fin π.publicSize) (h : List Bool) (y : Y) : ℝ := (qB (π.tree r) h y).toReal

def mass (r : Fin π.publicSize) (h : List Bool) (x : X) (y : Y) : ℝ :=
  (μ (x, y)).toReal * alpha π r h x * beta π r h y

open Classical in
def wrongI (x : X) (y : Y) (a : A) (b : B) : ℝ := if ¬ g.accepts x y a b then 1 else 0

def errK (r : Fin π.publicSize) (h : List Bool) (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, (lA (π.tree r) h x a).toReal * (lB (π.tree r) h y b).toReal * wrongI g x y a b

def outs [Nonempty A] [Nonempty B] (r : Fin π.publicSize) (h : List Bool) :
    (X → A) × (Y → B) :=
  Classical.choose (exists_det (fun x y a b => mass μ π r h x y * wrongI g x y a b)
    (lA (π.tree r) h) (lB (π.tree r) h))

def eW [Nonempty A] [Nonempty B] (r : Fin π.publicSize) (h : List Bool) : ℝ :=
  ∑ x, ∑ y, mass μ π r h x y * wrongI g x y ((outs g μ π r h).1 x) ((outs g μ π r h).2 y)

def wW (r : Fin π.publicSize) (h : List Bool) : ℝ := ∑ x, ∑ y, mass μ π r h x y

def Abar (r : Fin π.publicSize) (h : List Bool) : ℝ := ∑ x, alpha π r h x

def Bbar (r : Fin π.publicSize) (h : List Bool) : ℝ := ∑ y, beta π r h y

open Classical in
def LA [Nonempty A] [Nonempty B] (s τ : ℝ) (r : Fin π.publicSize) (h : List Bool) : Finset X :=
  if τ * wW μ π r h < eW g μ π r h then ∅
  else Finset.univ.filter (fun x => s * Abar π r h < alpha π r h x)

open Classical in
def LB (s : ℝ) (r : Fin π.publicSize) (h : List Bool) : Finset Y :=
  Finset.univ.filter (fun y => s * Bbar π r h < beta π r h y)

end Quantities

/-! ## Basic sign facts -/

section Signs
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (π : Protocol X Y A B)

theorem alpha_nonneg (r h x) : 0 ≤ alpha π r h x :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem beta_nonneg (r h y) : 0 ≤ beta π r h y := ENNReal.toReal_nonneg

theorem mass_nonneg (r h x y) : 0 ≤ mass μ π r h x y :=
  mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (alpha_nonneg π r h x)) (beta_nonneg π r h y)

theorem wrongI_nonneg (x y a b) : 0 ≤ wrongI g x y a b := by
  unfold wrongI; split_ifs <;> norm_num

theorem wrongI_le_one (x y a b) : wrongI g x y a b ≤ 1 := by
  unfold wrongI; split_ifs <;> norm_num

theorem eW_nonneg [Nonempty A] [Nonempty B] (r h) : 0 ≤ eW g μ π r h :=
  Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (mass_nonneg μ π r h x y) (wrongI_nonneg g _ _ _ _)))

theorem eW_le [Nonempty A] [Nonempty B] (r h) :
    eW g μ π r h ≤ ∑ x, ∑ y, mass μ π r h x y * errK g π r h x y := by
  have := Classical.choose_spec (exists_det (fun x y a b => mass μ π r h x y * wrongI g x y a b)
    (lA (π.tree r) h) (lB (π.tree r) h))
  refine this.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  unfold errK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

theorem wW_le_AB (r h) : wW μ π r h ≤ Abar π r h * Bbar π r h := by
  unfold wW Abar Bbar
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
  unfold mass
  have h1 := pmf_toReal_le_one μ (x, y)
  have h2 := mul_nonneg (alpha_nonneg π r h x) (beta_nonneg π r h y)
  calc (μ (x, y)).toReal * alpha π r h x * beta π r h y
      = (μ (x, y)).toReal * (alpha π r h x * beta π r h y) := by ring
    _ ≤ 1 * (alpha π r h x * beta π r h y) := mul_le_mul_of_nonneg_right h1 h2
    _ = alpha π r h x * beta π r h y := one_mul _

end Signs

/-! ## Exchange and continuation trees -/

section Trees
variable (g : TotalRelation X Y A B)

def validA (x : X) (y : Y) : A := Classical.choose (g.total x y)
def validB (x : X) (y : Y) : B := Classical.choose (Classical.choose_spec (g.total x y))
theorem valid_spec (x : X) (y : Y) : g.accepts x y (validA g x y) (validB g x y) :=
  Classical.choose_spec (Classical.choose_spec (g.total x y))

def exch [Nonempty X] [Nonempty Y] : DecisionTree X Y A B :=
  DecisionTree.sendAliceList id (fun cx => DecisionTree.sendBobList id
    (fun cy => DecisionTree.leaf (fun _ => validA g cx cy) (fun _ => validB g cx cy))
    Finset.univ.toList) Finset.univ.toList

theorem exch_run [Nonempty X] [Nonempty Y] (x : X) (y : Y) :
    g.accepts x y ((exch g).run x y).2.1 ((exch g).run x y).2.2 ∧
    ((exch g).run x y).1.length ≤ Fintype.card X + Fintype.card Y := by
  obtain ⟨h1, h2⟩ := sendAliceList_run (X := X) (Y := Y) (A := A) (B := B) id
    (fun cx => DecisionTree.sendBobList id
      (fun cy => DecisionTree.leaf (fun _ => validA g cx cy) (fun _ => validB g cx cy))
      Finset.univ.toList) Finset.univ.toList x y (Finset.mem_toList.2 (Finset.mem_univ _))
  obtain ⟨h3, h4⟩ := sendBobList_run (X := X) (Y := Y) (A := A) (B := B) id
    (fun cy => DecisionTree.leaf (fun _ => validA g x cy) (fun _ => validB g x cy))
    Finset.univ.toList x y (Finset.mem_toList.2 (Finset.mem_univ _))
  simp only [id] at h1 h2 h3 h4
  unfold exch
  rw [h1, h3]
  simp only [DecisionTree.run, List.length_nil, add_zero, Finset.length_toList, Finset.card_univ] at h2 h4 ⊢
  exact ⟨valid_spec g x y, by omega⟩

def contTree [Nonempty X] [Nonempty Y] (LA' : Finset X) (LB' : Finset Y) (oa : X → A)
    (ob : Y → B) : DecisionTree X Y A B := by
  classical
  exact .alice (fun x => decide (x ∈ LA')) (exch g)
    (.bob (fun y => decide (y ∈ LB')) (exch g) (.leaf oa ob))

theorem contTree_run [Nonempty X] [Nonempty Y] (LA' : Finset X) (LB' : Finset Y) (oa : X → A)
    (ob : Y → B) (x : X) (y : Y) :
    ((contTree g LA' LB' oa ob).run x y).1.length ≤ 2 + Fintype.card X + Fintype.card Y ∧
    (x ∈ LA' ∧ y ∈ LB' → (contTree g LA' LB' oa ob).run x y = ([true, true], oa x, ob y)) ∧
    (¬ (x ∈ LA' ∧ y ∈ LB') → g.accepts x y ((contTree g LA' LB' oa ob).run x y).2.1
      ((contTree g LA' LB' oa ob).run x y).2.2) := by
  obtain ⟨he1, he2⟩ := exch_run g x y
  unfold contTree
  by_cases hx : x ∈ LA'
  · by_cases hy : y ∈ LB'
    · refine ⟨?_, fun _ => by simp [DecisionTree.run, hx, hy], fun h => absurd ⟨hx, hy⟩ h⟩
      simp [DecisionTree.run, hx, hy]
      omega
    · simp only [DecisionTree.run, hx, hy, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, List.length_cons, and_false, not_false_eq_true,
        true_and, IsEmpty.forall_iff, forall_const]
      exact ⟨by omega, he1⟩
  · simp only [DecisionTree.run, hx, decide_false, Bool.false_eq_true, if_false,
      List.length_cons, false_and, not_false_eq_true, IsEmpty.forall_iff, forall_const, true_and]
    exact ⟨by omega, he1⟩

end Trees

/-! ## The repaired protocol -/

section Repair
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (π : Protocol X Y A B)

def cont (s τ : ℝ) (r : Fin π.publicSize) (h : List Bool) : DecisionTree X Y A B :=
  contTree g (LA g μ π s τ r h) (LB π s r h) (outs g μ π r h).1 (outs g μ π r h).2

def repaired (s τ : ℝ) : Protocol X Y A B :=
  ⟨π.publicSize, π.publicLaw, fun r => graftD (π.tree r) (cont g μ π s τ r)⟩

/-- Inside the checked rectangle of a good leaf the fixed outputs are correct. -/
theorem threshold_correct (s τ : ℝ) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hτs : τ ≤ muMin μ * s ^ 2)
    (r : Fin π.publicSize) (h : List Bool) (x : X) (y : Y)
    (hμ : μ (x, y) ≠ 0) (hx : x ∈ LA g μ π s τ r h) (hy : y ∈ LB π s r h) :
    g.accepts x y ((outs g μ π r h).1 x) ((outs g μ π r h).2 y) := by
  classical
  by_contra hw
  unfold LA at hx
  split_ifs at hx with hbad
  · simp at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  unfold LB at hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have hA0 : 0 ≤ s * Abar π r h :=
    mul_nonneg hs (Finset.sum_nonneg (fun x _ => alpha_nonneg π r h x))
  have hB0 : 0 ≤ s * Bbar π r h :=
    mul_nonneg hs (Finset.sum_nonneg (fun y _ => beta_nonneg π r h y))
  have hab : s * Abar π r h * (s * Bbar π r h) < alpha π r h x * beta π r h y :=
    mul_lt_mul'' hx hy hA0 hB0
  have hmu := muMin_le μ (x, y) hμ
  have hmu0 := muMin_pos μ
  have hmass : muMin μ * (s * Abar π r h * (s * Bbar π r h)) < mass μ π r h x y := by
    unfold mass
    calc muMin μ * (s * Abar π r h * (s * Bbar π r h))
        < muMin μ * (alpha π r h x * beta π r h y) := mul_lt_mul_of_pos_left hab hmu0
      _ ≤ (μ (x, y)).toReal * (alpha π r h x * beta π r h y) :=
          mul_le_mul_of_nonneg_right hmu (mul_nonneg (alpha_nonneg π r h x) (beta_nonneg π r h y))
      _ = _ := by ring
  have hw1 : wrongI g x y ((outs g μ π r h).1 x) ((outs g μ π r h).2 y) = 1 := by
    unfold wrongI; simp [hw]
  have he : mass μ π r h x y ≤ eW g μ π r h := by
    unfold eW
    have hterm : mass μ π r h x y ≤ ∑ y', mass μ π r h x y' *
        wrongI g x y' ((outs g μ π r h).1 x) ((outs g μ π r h).2 y') := by
      have := Finset.single_le_sum (f := fun y' => mass μ π r h x y' *
        wrongI g x y' ((outs g μ π r h).1 x) ((outs g μ π r h).2 y'))
        (fun y' _ => mul_nonneg (mass_nonneg μ π r h x y') (wrongI_nonneg g _ _ _ _))
        (Finset.mem_univ y)
      simpa [hw1] using this
    refine hterm.trans ?_
    exact Finset.single_le_sum (f := fun x' => ∑ y', mass μ π r h x' y' *
        wrongI g x' y' ((outs g μ π r h).1 x') ((outs g μ π r h).2 y'))
      (fun x' _ => Finset.sum_nonneg (fun y' _ =>
        mul_nonneg (mass_nonneg μ π r h x' y') (wrongI_nonneg g _ _ _ _))) (Finset.mem_univ x)
  have hwle := wW_le_AB μ π r h
  have hAB0 : 0 ≤ Abar π r h * Bbar π r h :=
    mul_nonneg (Finset.sum_nonneg (fun x _ => alpha_nonneg π r h x))
      (Finset.sum_nonneg (fun y _ => beta_nonneg π r h y))
  have : τ * wW μ π r h ≤ muMin μ * (s * Abar π r h * (s * Bbar π r h)) := by
    calc τ * wW μ π r h ≤ τ * (Abar π r h * Bbar π r h) := mul_le_mul_of_nonneg_left hwle hτ
      _ ≤ muMin μ * s ^ 2 * (Abar π r h * Bbar π r h) := mul_le_mul_of_nonneg_right hτs hAB0
      _ = _ := by ring
  push Not at hbad
  linarith

end Repair

end B1
end CommThresholdPR.StrongConverse

-- ===== inlined module B1_Bound =====

/-! # CT.B1_Bound — error, zero error, exchange probability and information of the repair -/

noncomputable section
open scoped BigOperators ENNReal

namespace CommThresholdPR.StrongConverse
namespace B1

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem sum_xyh_comm (L : Finset (List Bool)) (F : X → Y → List Bool → ℝ) :
    ∑ x, ∑ y, ∑ h ∈ L, F x y h = ∑ h ∈ L, ∑ x, ∑ y, F x y h := by
  calc ∑ x, ∑ y, ∑ h ∈ L, F x y h = ∑ x, ∑ h ∈ L, ∑ y, F x y h :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

open Classical in
theorem prob_Jt (t : BinaryTree X Y A B) (μ : PMF (X × Y)) (E : X × Y × t.Trace × A × B → Prop) :
    prob (Jt t μ) E = ∑ x, ∑ y, (μ (x, y)).toReal * ∑ h ∈ leaves t, ∑ a, ∑ b,
      (t.run x y (h, a, b)).toReal * (if E (x, y, pad (t.height + 1) h, a, b) then 1 else 0) := by
  unfold Jt
  rw [prob_bind, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  congr 1
  rw [prob_map, prob_def]
  have := sum_finiteRun t x y (fun z => if E (x, y, z) then 1 else 0)
  simp only at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split_ifs <;> simp

theorem sum_run_ab (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) (K : A → B → ℝ) :
    ∑ a, ∑ b, (t.run x y (h, a, b)).toReal * K a b =
      (qA t h x).toReal * (qB t h y).toReal *
        ∑ a, ∑ b, (lA t h x a).toReal * (lB t h y b).toReal * K a b := by
  simp_rw [run_apply, ENNReal.toReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

theorem sum_lA_lB (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) :
    ∑ a, ∑ b, (lA t h x a).toReal * (lB t h y b).toReal * (1 : ℝ) = 1 := by
  simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, pmf_sum_toReal, one_mul]

theorem qA_le_one (t : BinaryTree X Y A B) (h : List Bool) (x : X) : qA t h x ≤ 1 := by
  induction t generalizing h with
  | leaf pa pb => cases h <;> simp [qA]
  | alice bit l r ihl ihr =>
    cases h with
    | nil => simp [qA]
    | cons u h' =>
      cases u
      · exact (mul_le_mul' (PMF.coe_le_one _ _) (ihl h')).trans (by simp)
      · exact (mul_le_mul' (PMF.coe_le_one _ _) (ihr h')).trans (by simp)
  | bob bit l r ihl ihr =>
    cases h with
    | nil => simp [qA]
    | cons u h' =>
      cases u
      · exact ihl h'
      · exact ihr h'

theorem qB_le_one (t : BinaryTree X Y A B) (h : List Bool) (y : Y) : qB t h y ≤ 1 := by
  induction t generalizing h with
  | leaf pa pb => cases h <;> simp [qB]
  | bob bit l r ihl ihr =>
    cases h with
    | nil => simp [qB]
    | cons u h' =>
      cases u
      · exact (mul_le_mul' (PMF.coe_le_one _ _) (ihl h')).trans (by simp)
      · exact (mul_le_mul' (PMF.coe_le_one _ _) (ihr h')).trans (by simp)
  | alice bit l r ihl ihr =>
    cases h with
    | nil => simp [qB]
    | cons u h' =>
      cases u
      · exact ihl h'
      · exact ihr h'

theorem qA_ne_top (t : BinaryTree X Y A B) (h : List Bool) (x : X) : qA t h x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (qA_le_one t h x)

theorem qB_ne_top (t : BinaryTree X Y A B) (h : List Bool) (y : Y) : qB t h y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (qB_le_one t h y)

theorem sum_leaves_toReal (t : BinaryTree X Y A B) (x : X) (y : Y) :
    ∑ h ∈ leaves t, (qA t h x).toReal * (qB t h y).toReal = 1 := by
  have h2 := congrArg ENNReal.toReal (sum_leaves_qA_qB t x y)
  rw [ENNReal.toReal_sum (fun h _ => ENNReal.mul_ne_top (qA_ne_top t h x) (qB_ne_top t h y))]
    at h2
  simpa [ENNReal.toReal_mul] using h2

theorem sum_lA_lB_const (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) (c : ℝ) :
    ∑ a, ∑ b, (lA t h x a).toReal * (lB t h y b).toReal * c = c := by
  calc ∑ a, ∑ b, (lA t h x a).toReal * (lB t h y b).toReal * c
      = (∑ a, ∑ b, (lA t h x a).toReal * (lB t h y b).toReal * (1 : ℝ)) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun b _ => by ring)
    _ = c := by rw [sum_lA_lB, one_mul]

section Expansions
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (π : Protocol X Y A B)

theorem error_expand :
    protocolError g μ π = ∑ r, ∑ h ∈ leaves (π.tree r), ∑ x, ∑ y,
      mass μ π r h x y * errK g π r h x y := by
  classical
  rw [protocolError_eq_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  unfold lawError
  rw [tree_law_eq, prob_map, prob_Jt, Finset.mul_sum, ← sum_xyh_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [sum_run_ab]
  unfold mass alpha beta errK wrongI
  ring

theorem leaves_sum_AB :
    ∑ r, ∑ h ∈ leaves (π.tree r), Abar π r h * Bbar π r h =
      (Fintype.card X : ℝ) * Fintype.card Y := by
  have hrow : ∀ r, ∑ h ∈ leaves (π.tree r), Abar π r h * Bbar π r h =
      (π.publicLaw r).toReal * ((Fintype.card X : ℝ) * Fintype.card Y) := by
    intro r
    have : ∀ h, Abar π r h * Bbar π r h = (π.publicLaw r).toReal *
        ∑ x, ∑ y, (qA (π.tree r) h x).toReal * (qB (π.tree r) h y).toReal := by
      intro h
      unfold Abar Bbar alpha beta
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [Finset.sum_congr rfl (fun h _ => this h), ← Finset.mul_sum]
    congr 1
    rw [← sum_xyh_comm]
    have h1 : ∀ x y, ∑ h ∈ leaves (π.tree r), (qA (π.tree r) h x).toReal *
        (qB (π.tree r) h y).toReal = 1 := fun x y => sum_leaves_toReal _ x y
    simp [h1]
  simp_rw [hrow, ← Finset.sum_mul, pmf_sum_toReal, one_mul]

end Expansions

section RepairBounds
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (π : Protocol X Y A B)

theorem repaired_error_zero (s τ : ℝ) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hτs : τ ≤ muMin μ * s ^ 2) :
    protocolError g μ (repaired g μ π s τ) = 0 := by
  rw [protocolError_eq_sum]
  apply Finset.sum_eq_zero
  intro r _
  show (π.publicLaw r).toReal * lawError g ((graftD (π.tree r) (cont g μ π s τ r)).law μ) = 0
  unfold lawError
  rw [graft_law_eq, prob_map, prob_eq_zero_of_forall, mul_zero]
  intro ω hω
  obtain ⟨h, hμ, hrun, hhp⟩ := mem_support_Jt _ μ ω hω
  have hleaf := mem_leaves_of_run_ne_zero _ _ _ _ _ _ hrun
  have hlen := length_le_height_of_mem_leaves _ h hleaf
  have hun : unpad ω.2.2.1 = h := by rw [hhp]; exact unpad_pad _ _ (by omega)
  simp only [graftRec, not_not]
  rw [hun]
  obtain ⟨_, h2, h3⟩ := contTree_run g (LA g μ π s τ r h) (LB π s r h) (outs g μ π r h).1
    (outs g μ π r h).2 ω.1 ω.2.1
  unfold cont
  by_cases hin : ω.1 ∈ LA g μ π s τ r h ∧ ω.2.1 ∈ LB π s r h
  · rw [h2 hin]
    exact threshold_correct g μ π s τ hs hτ hτs r h ω.1 ω.2.1 hμ hin.1 hin.2
  · exact h3 hin

/-- Probability of an input exchange at the leaves of seed `r`. -/
def Fev (s τ : ℝ) (r : Fin π.publicSize) (ω : X × Y × (π.tree r).Trace × A × B) : Prop :=
  ¬ (ω.1 ∈ LA g μ π s τ r (unpad ω.2.2.1) ∧ ω.2.1 ∈ LB π s r (unpad ω.2.2.1))

open Classical in
theorem sum_prob_Fev (s τ : ℝ) :
    ∑ r, (π.publicLaw r).toReal * prob (Jt (π.tree r) μ) (Fev g μ π s τ r) =
      ∑ r, ∑ h ∈ leaves (π.tree r), ∑ x, ∑ y, mass μ π r h x y *
        (if ¬ (x ∈ LA g μ π s τ r h ∧ y ∈ LB π s r h) then 1 else 0) := by
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [prob_Jt, Finset.mul_sum, ← sum_xyh_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hlen := length_le_height_of_mem_leaves _ h hh
  have hun : unpad (pad ((π.tree r).height + 1) h) = h := unpad_pad _ _ (by omega)
  simp only [Fev, hun]
  rw [sum_run_ab, sum_lA_lB_const]
  unfold mass alpha beta
  ring

open Classical in
theorem leaf_F_bound (s τ : ℝ) (hs : 0 ≤ s) (hτ : 0 < τ) (r : Fin π.publicSize) (h : List Bool) :
    ∑ x, ∑ y, mass μ π r h x y *
        (if ¬ (x ∈ LA g μ π s τ r h ∧ y ∈ LB π s r h) then 1 else 0) ≤
      eW g μ π r h / τ +
        ((Fintype.card X : ℝ) + Fintype.card Y) * s * (Abar π r h * Bbar π r h) := by
  set bad := τ * wW μ π r h < eW g μ π r h with hbad
  have hA0 : 0 ≤ Abar π r h := Finset.sum_nonneg (fun x _ => alpha_nonneg π r h x)
  have hB0 : 0 ≤ Bbar π r h := Finset.sum_nonneg (fun y _ => beta_nonneg π r h y)
  have hpt : ∀ x y, mass μ π r h x y *
      (if ¬ (x ∈ LA g μ π s τ r h ∧ y ∈ LB π s r h) then 1 else 0) ≤
      mass μ π r h x y * (if bad then 1 else 0) +
      mass μ π r h x y * (if ¬ s * Abar π r h < alpha π r h x then 1 else 0) +
      mass μ π r h x y * (if ¬ s * Bbar π r h < beta π r h y then 1 else 0) := by
    intro x y
    have hm := mass_nonneg μ π r h x y
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hm
    unfold LA LB
    by_cases hb : bad
    · have : (if bad then (1:ℝ) else 0) = 1 := if_pos hb
      rw [this]
      split_ifs <;> norm_num
    · rw [if_neg hb, if_neg (show ¬ (τ * wW μ π r h < eW g μ π r h) from hb)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all <;> linarith
  have T1 : ∑ x, ∑ y, mass μ π r h x y * (if bad then 1 else 0) ≤ eW g μ π r h / τ := by
    simp_rw [← Finset.sum_mul]
    by_cases hb : bad
    · rw [if_pos hb, mul_one, le_div_iff₀ hτ]
      have : τ * wW μ π r h < eW g μ π r h := hb
      unfold wW at this; linarith
    · rw [if_neg hb, mul_zero]; exact div_nonneg (eW_nonneg g μ π r h) hτ.le
  have T2 : ∑ x, ∑ y, mass μ π r h x y * (if ¬ s * Abar π r h < alpha π r h x then 1 else 0) ≤
      (Fintype.card X : ℝ) * s * (Abar π r h * Bbar π r h) := by
    have hx : ∀ x, ∑ y, mass μ π r h x y * (if ¬ s * Abar π r h < alpha π r h x then 1 else 0)
        ≤ s * Abar π r h * Bbar π r h := by
      intro x
      have hsum : ∑ y, (μ (x, y)).toReal * beta π r h y ≤ Bbar π r h := by
        unfold Bbar
        refine Finset.sum_le_sum (fun y _ => ?_)
        have := pmf_toReal_le_one μ (x, y)
        nlinarith [beta_nonneg π r h y]
      have heq : ∑ y, mass μ π r h x y * (if ¬ s * Abar π r h < alpha π r h x then 1 else 0) =
          (if ¬ s * Abar π r h < alpha π r h x then 1 else 0) * alpha π r h x *
            ∑ y, (μ (x, y)).toReal * beta π r h y := by
        rw [Finset.mul_sum]; unfold mass
        exact Finset.sum_congr rfl (fun y _ => by ring)
      rw [heq]
      have hs0 : 0 ≤ ∑ y, (μ (x, y)).toReal * beta π r h y :=
        Finset.sum_nonneg (fun y _ => mul_nonneg ENNReal.toReal_nonneg (beta_nonneg π r h y))
      by_cases hc : s * Abar π r h < alpha π r h x
      · simp only [hc, not_true_eq_false, if_false, zero_mul]
        exact mul_nonneg (mul_nonneg hs hA0) hB0
      · simp only [hc, not_false_eq_true, if_true, one_mul]
        exact mul_le_mul (le_of_not_gt hc) hsum hs0 (mul_nonneg hs hA0)
    calc _ ≤ ∑ _x : X, s * Abar π r h * Bbar π r h := Finset.sum_le_sum (fun x _ => hx x)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have T3 : ∑ x, ∑ y, mass μ π r h x y * (if ¬ s * Bbar π r h < beta π r h y then 1 else 0) ≤
      (Fintype.card Y : ℝ) * s * (Abar π r h * Bbar π r h) := by
    rw [Finset.sum_comm]
    have hy : ∀ y, ∑ x, mass μ π r h x y * (if ¬ s * Bbar π r h < beta π r h y then 1 else 0)
        ≤ s * Bbar π r h * Abar π r h := by
      intro y
      have hsum : ∑ x, (μ (x, y)).toReal * alpha π r h x ≤ Abar π r h := by
        unfold Abar
        refine Finset.sum_le_sum (fun x _ => ?_)
        have := pmf_toReal_le_one μ (x, y)
        nlinarith [alpha_nonneg π r h x]
      have heq : ∑ x, mass μ π r h x y * (if ¬ s * Bbar π r h < beta π r h y then 1 else 0) =
          (if ¬ s * Bbar π r h < beta π r h y then 1 else 0) * beta π r h y *
            ∑ x, (μ (x, y)).toReal * alpha π r h x := by
        rw [Finset.mul_sum]; unfold mass
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [heq]
      have hs0 : 0 ≤ ∑ x, (μ (x, y)).toReal * alpha π r h x :=
        Finset.sum_nonneg (fun x _ => mul_nonneg ENNReal.toReal_nonneg (alpha_nonneg π r h x))
      by_cases hc : s * Bbar π r h < beta π r h y
      · simp only [hc, not_true_eq_false, if_false, zero_mul]
        exact mul_nonneg (mul_nonneg hs hB0) hA0
      · simp only [hc, not_false_eq_true, if_true, one_mul]
        exact mul_le_mul (le_of_not_gt hc) hsum hs0 (mul_nonneg hs hB0)
    calc _ ≤ ∑ _y : Y, s * Bbar π r h * Abar π r h := Finset.sum_le_sum (fun y _ => hy y)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ ≤ ∑ x, ∑ y, (mass μ π r h x y * (if bad then 1 else 0) +
      mass μ π r h x y * (if ¬ s * Abar π r h < alpha π r h x then 1 else 0) +
      mass μ π r h x y * (if ¬ s * Bbar π r h < beta π r h y then 1 else 0)) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hpt x y))
    _ = ∑ x, ∑ y, mass μ π r h x y * (if bad then 1 else 0) +
        ∑ x, ∑ y, mass μ π r h x y * (if ¬ s * Abar π r h < alpha π r h x then 1 else 0) +
        ∑ x, ∑ y, mass μ π r h x y * (if ¬ s * Bbar π r h < beta π r h y then 1 else 0) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ _ := by linarith

open Classical in
theorem qbar_bound (s τ ε : ℝ) (hs : 0 ≤ s) (hτ : 0 < τ) (herr : protocolError g μ π ≤ ε) :
    ∑ r, ∑ h ∈ leaves (π.tree r), ∑ x, ∑ y, mass μ π r h x y *
        (if ¬ (x ∈ LA g μ π s τ r h ∧ y ∈ LB π s r h) then 1 else 0) ≤
      ε / τ + ((Fintype.card X : ℝ) + Fintype.card Y) * s *
        ((Fintype.card X : ℝ) * Fintype.card Y) := by
  have h1 := fun r => Finset.sum_le_sum (s := leaves (π.tree r))
    (fun h _ => leaf_F_bound g μ π s τ hs hτ r h)
  refine (Finset.sum_le_sum (fun r _ => h1 r)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, leaves_sum_AB]
  have he : ∑ r, ∑ h ∈ leaves (π.tree r), eW g μ π r h / τ ≤ ε / τ := by
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hτ.le
    refine le_trans ?_ (le_of_eq_of_le (error_expand g μ π).symm herr)
    exact Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun h _ => eW_le g μ π r h))
  linarith

end RepairBounds

end B1
end CommThresholdPR.StrongConverse

-- ===== inlined module B1 =====

/-! # CT.B1 — milestone `proposition_B_1` (local name `ct_proposition_B_1`)

Continuity of `IC_μ(g, ·)` at zero error (Suruga, Appendix B). Every protocol `π` is
repaired into a zero-error protocol: at each leaf of `π`, deterministic outputs are fixed by
averaging; the players check membership in a rectangle `L_A × L_B` on which those outputs are
provably correct and otherwise exchange their inputs. The exchange probability is at most
`ε^{1/3} K₀`, and the extra transcript adds at most `2 (h(β) + β L)` information. -/

noncomputable section
open scoped BigOperators ENNReal

namespace CommThresholdPR.StrongConverse
namespace B1

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem jensen_bE {ι : Type} [Fintype ι] (w : PMF ι) (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) :
    ∑ i, (w i).toReal * WildeQIT.binaryEntropy (q i) ≤
      WildeQIT.binaryEntropy (∑ i, (w i).toReal * q i) := by
  simp_rw [binaryEntropy_eq]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ := (Real.strictConcave_binEntropy.concaveOn).le_map_sum (t := Finset.univ)
    (w := fun i => (w i).toReal) (p := q) (fun i _ => ENNReal.toReal_nonneg)
    (pmf_sum_toReal w) (fun i _ => ⟨hq0 i, hq1 i⟩)
  simp only [smul_eq_mul] at hJ
  rw [show ∑ i, (w i).toReal * (Real.binEntropy (q i) / Real.log 2) =
      (∑ i, (w i).toReal * Real.binEntropy (q i)) / Real.log 2 by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)]
  exact div_le_div_of_nonneg_right hJ hlog.le

section Info
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (π : Protocol X Y A B)

/-- Bound on the continuation-transcript entropy constant. -/
def Lc (X Y : Type) [Fintype X] [Fintype Y] : ℝ :=
  Real.logb 2 (Fintype.card (Fin (2 + Fintype.card X + Fintype.card Y + 1) → Option Bool))

theorem Lc_nonneg : 0 ≤ Lc X Y := by
  unfold Lc
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast Fintype.card_pos

open Classical in
theorem repaired_info_le (s τ β : ℝ)
    (hq : ∑ r, ∑ h ∈ leaves (π.tree r), ∑ x, ∑ y, mass μ π r h x y *
        (if ¬ (x ∈ LA g μ π s τ r h ∧ y ∈ LB π s r h) then 1 else 0) ≤ β)
    (hβ : β ≤ 1 / 2) :
    (repaired g μ π s τ).info μ ≤
      π.info μ + 2 * (WildeQIT.binaryEntropy β + β * Lc X Y) := by
  set N := 2 + Fintype.card X + Fintype.card Y with hNdef
  have hN : ∀ r h x y, ((cont g μ π s τ r h).run x y).1.length ≤ N := fun r h x y =>
    (contTree_run g _ _ _ _ x y).1
  let u0 : Fin (N + 1) → Option Bool := pad (N + 1) [true, true]
  let J := fun r => Jt (π.tree r) μ
  let up := fun r => upVar (π.tree r) (cont g μ π s τ r) N
  let q := fun r => prob (J r) (fun ω => up r ω ≠ u0)
  have hgr : ∀ r, ((repaired g μ π s τ).tree r).info μ ≤
      (π.tree r).info μ + 2 * entropy (J r) (up r) := fun r =>
    graft_info_le (π.tree r) (cont g μ π s τ r) N (hN r) μ
  have hfano : ∀ r, entropy (J r) (up r) ≤ WildeQIT.binaryEntropy (q r) + q r * Lc X Y :=
    fun r => entropy_le_fano (J r) (up r) u0
  have hqF : ∀ r, q r ≤ prob (J r) (Fev g μ π s τ r) := by
    intro r
    apply prob_mono
    intro ω hne
    by_contra hF
    unfold Fev at hF
    rw [not_not] at hF
    apply hne
    show pad (N + 1) ((cont g μ π s τ r (unpad ω.2.2.1)).run ω.1 ω.2.1).1 = u0
    unfold cont
    rw [(contTree_run g _ _ _ _ ω.1 ω.2.1).2.1 hF]
  have hq0 : ∀ r, 0 ≤ q r := fun r => prob_nonneg _ _
  have hq1 : ∀ r, q r ≤ 1 := fun r => prob_le_one _ _
  set Q := ∑ r, (π.publicLaw r).toReal * q r with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun r _ => mul_nonneg ENNReal.toReal_nonneg (hq0 r))
  have hQβ : Q ≤ β := by
    refine le_trans ?_ ((le_of_eq (sum_prob_Fev g μ π s τ)).trans hq)
    exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hqF r) ENNReal.toReal_nonneg)
  have hstep : (repaired g μ π s τ).info μ ≤ ∑ r, (π.publicLaw r).toReal *
      ((π.tree r).info μ + 2 * (WildeQIT.binaryEntropy (q r) + q r * Lc X Y)) := by
    rw [info_eq_sum]
    refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    have := hgr r; have := hfano r
    show ((repaired g μ π s τ).tree r).info μ ≤ _
    linarith
  have hsplit : ∑ r, (π.publicLaw r).toReal *
      ((π.tree r).info μ + 2 * (WildeQIT.binaryEntropy (q r) + q r * Lc X Y)) =
      π.info μ + 2 * (∑ r, (π.publicLaw r).toReal * WildeQIT.binaryEntropy (q r) + Q * Lc X Y) := by
    rw [info_eq_sum π μ, hQ, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  have hjen := jensen_bE π.publicLaw q hq0 hq1
  have hmono : WildeQIT.binaryEntropy Q ≤ WildeQIT.binaryEntropy β :=
    binaryEntropy_monotoneOn ⟨hQ0, hQβ.trans hβ⟩ ⟨hQ0.trans hQβ, hβ⟩ hQβ
  have hL : Q * Lc X Y ≤ β * Lc X Y := mul_le_mul_of_nonneg_right hQβ Lc_nonneg
  rw [hsplit] at hstep
  linarith

end Info

/-! ## The repair with explicit parameters -/

section Final
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable (g : TotalRelation X Y A B) (μ : PMF (X × Y))

def K0 (μ : PMF (X × Y)) : ℝ :=
  1 / muMin μ + ((Fintype.card X : ℝ) + Fintype.card Y) * ((Fintype.card X : ℝ) * Fintype.card Y)

def betaF (μ : PMF (X × Y)) (ε : ℝ) : ℝ := ε ^ (1 / 3 : ℝ) * K0 μ

def lossF (μ : PMF (X × Y)) (ε : ℝ) : ℝ :=
  2 * (WildeQIT.binaryEntropy (betaF μ ε) + betaF μ ε * Lc X Y)

theorem K0_nonneg : 0 ≤ K0 μ := by
  unfold K0
  have := muMin_pos μ
  positivity

open Classical in
theorem repair_exists (ε : ℝ) (hε : 0 < ε) (π : Protocol X Y A B) :
    ∃ π' : Protocol X Y A B, protocolError g μ π' = 0 ∧
      (protocolError g μ π ≤ ε → betaF μ ε ≤ 1 / 2 →
        π'.info μ ≤ π.info μ + lossF (X := X) (Y := Y) μ ε) := by
  set s := ε ^ (1 / 3 : ℝ) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hε _
  have hmu := muMin_pos μ
  set τ := muMin μ * s ^ 2 with hτdef
  have hτ : 0 < τ := by positivity
  refine ⟨repaired g μ π s τ, repaired_error_zero g μ π s τ hs.le hτ.le le_rfl, ?_⟩
  intro herr hβ
  have hs3 : s ^ 3 = ε := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hqb := qbar_bound g μ π s τ ε hs.le hτ herr
  have hετ : ε / τ = s / muMin μ := by
    rw [← hs3, hτdef]; field_simp
  have hqb' : ∑ r, ∑ h ∈ leaves (π.tree r), ∑ x, ∑ y, mass μ π r h x y *
        (if ¬ (x ∈ LA g μ π s τ r h ∧ y ∈ LB π s r h) then 1 else 0) ≤ betaF μ ε := by
    refine hqb.trans (le_of_eq ?_)
    rw [hετ, betaF, K0, ← hsdef]
    ring
  exact repaired_info_le g μ π s τ (betaF μ ε) hqb' hβ

theorem tendsto_betaF : Filter.Tendsto (betaF μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun ε : ℝ => ε ^ (1 / 3 : ℝ) * K0 μ) 0 :=
    (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).mul continuousAt_const
  have h0 : (0 : ℝ) ^ (1 / 3 : ℝ) * K0 μ = 0 := by
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul]
  have := hc.tendsto
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_lossF :
    Filter.Tendsto (lossF (X := X) (Y := Y) μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hb := tendsto_betaF (X := X) (Y := Y) μ
  have hbe : Filter.Tendsto (fun ε => WildeQIT.binaryEntropy (betaF μ ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous WildeQIT.binaryEntropy := by
      have : WildeQIT.binaryEntropy = fun t => Real.binEntropy t / Real.log 2 :=
        funext binaryEntropy_eq
      rw [this]; fun_prop
    have h0 : WildeQIT.binaryEntropy 0 = 0 := by simp [binaryEntropy_eq]
    have := (hcont.tendsto 0).comp hb
    rwa [h0] at this
  have := ((hbe.add (hb.mul_const (Lc X Y))).const_mul 2)
  simp only [zero_mul, add_zero, mul_zero] at this
  exact this

end Final

end B1

end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
open CommThresholdPR.StrongConverse.B1 in
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] in
theorem solution (g : TotalRelation X Y A B) (μ : PMF (X × Y)) :
    Filter.Tendsto (informationComplexity g μ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (informationComplexity g μ 0)) := by
  classical
  let S : ℝ → Set ℝ := fun ε => {c | ∃ π : Protocol X Y A B,
    protocolError g μ π ≤ ε ∧ c = π.info μ}
  have hIC : ∀ ε, informationComplexity g μ ε = operationalInf (S ε) := fun ε => rfl
  have hbdd : ∀ ε, BddBelow (S ε) := fun ε => ⟨0, by
    rintro c ⟨π, -, rfl⟩; exact info_nonneg π μ⟩
  have hopI : ∀ ε, (S ε).Nonempty → operationalInf (S ε) = sInf (S ε) := fun ε hne => by
    unfold operationalInf; rw [if_pos ⟨hne, hbdd ε⟩]
  have hopE : ∀ ε, ¬ (S ε).Nonempty → operationalInf (S ε) = 0 := fun ε hne => by
    unfold operationalInf; rw [if_neg (fun h => hne h.1)]
  -- a nonempty `S ε` (ε > 0) makes `S 0` nonempty
  have hzero : ∀ ε, 0 < ε → (S ε).Nonempty → (S 0).Nonempty := by
    rintro ε hε ⟨c, π, -, rfl⟩
    obtain ⟨π', h0, -⟩ := repair_exists g μ ε hε π
    exact ⟨π'.info μ, π', h0.le, rfl⟩
  have hupper : ∀ ε, 0 < ε → informationComplexity g μ ε ≤ informationComplexity g μ 0 := by
    intro ε hε
    rw [hIC, hIC]
    by_cases h0 : (S 0).Nonempty
    · have hsub : S 0 ⊆ S ε := by
        rintro c ⟨π, hπ, rfl⟩; exact ⟨π, hπ.trans hε.le, rfl⟩
      rw [hopI 0 h0, hopI ε (h0.mono hsub)]
      exact csInf_le_csInf (hbdd ε) h0 hsub
    · have hε0 : ¬ (S ε).Nonempty := fun h => h0 (hzero ε hε h)
      rw [hopE 0 h0, hopE ε hε0]
  have hlower : ∀ ε, 0 < ε → betaF μ ε ≤ 1 / 2 →
      informationComplexity g μ 0 - lossF (X := X) (Y := Y) μ ε ≤
        informationComplexity g μ ε := by
    intro ε hε hβ
    have hloss : 0 ≤ lossF (X := X) (Y := Y) μ ε := by
      unfold lossF
      have hb0 : 0 ≤ betaF μ ε :=
        mul_nonneg (Real.rpow_nonneg hε.le _) (K0_nonneg μ)
      have := binaryEntropy_nonneg hb0 (by linarith)
      have := mul_nonneg hb0 (Lc_nonneg (X := X) (Y := Y))
      linarith
    rw [hIC, hIC]
    by_cases hne : (S ε).Nonempty
    · rw [hopI ε hne]
      apply le_csInf hne
      rintro c ⟨π, hπ, rfl⟩
      obtain ⟨π', h0, hinfo⟩ := repair_exists g μ ε hε π
      have hmem : π'.info μ ∈ S 0 := ⟨π', h0.le, rfl⟩
      rw [hopI 0 ⟨_, hmem⟩]
      have := csInf_le (hbdd 0) hmem
      have := hinfo hπ hβ
      linarith
    · have h0 : ¬ (S 0).Nonempty := by
        intro h
        apply hne
        obtain ⟨c, hc⟩ := h
        obtain ⟨π, hπ, rfl⟩ := hc
        exact ⟨π.info μ, π, hπ.trans hε.le, rfl⟩
      rw [hopE ε hne, hopE 0 h0]
      linarith
  have hev_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε :=
    self_mem_nhdsWithin
  have hev_beta : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), betaF μ ε ≤ 1 / 2 :=
    ((tendsto_betaF (X := X) (Y := Y) μ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      (fun ε h => le_of_lt h)
  have hlow_t : Filter.Tendsto (fun ε => informationComplexity g μ 0 - lossF (X := X) (Y := Y) μ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (informationComplexity g μ 0)) := by
    have := (tendsto_lossF (X := X) (Y := Y) μ).const_sub (informationComplexity g μ 0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_pos, hev_beta] with ε hε hβ using hlower ε hε hβ
  · filter_upwards [hev_pos] with ε hε using hupper ε hε

