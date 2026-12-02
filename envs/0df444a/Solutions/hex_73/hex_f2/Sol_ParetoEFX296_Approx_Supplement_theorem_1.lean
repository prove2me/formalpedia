-- Prove2me | solution 1 for ParetoEFX296.Approx.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:52.979088+00:00
-- url     : https://prove2.me/submissions/8bbff217-69dd-435e-9a5c-a8ee8b929823

import Definitions.hex_c2.hex_5f.Def_ParetoEFX296_Approx_Supplement_Table1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ParetoEFX296.Approx.Supplement.MaxA3b
open ParetoEFX296.Approx
open ParetoEFX296.Approx.Supplement

def weight : Agent → Good8 → ℕ
  | .one, .x => 7 | .one, .y => 6 | .one, .a => 3 | .one, .b => 3
  | .one, .c => 1 | .one, .d => 1 | .one, .p => 2 | .one, .q => 1
  | .two, .x => 6 | .two, .y => 7 | .two, .a => 1 | .two, .b => 3
  | .two, .c => 3 | .two, .d => 1 | .two, .p => 1 | .two, .q => 2
  | .three, .x => 7 | .three, .y => 6 | .three, .a => 1 | .three, .b => 1
  | .three, .c => 3 | .three, .d => 3 | .three, .p => 2 | .three, .q => 1
  | .four, .x => 6 | .four, .y => 7 | .four, .a => 3 | .four, .b => 1
  | .four, .c => 1 | .four, .d => 3 | .four, .p => 1 | .four, .q => 2

def coeffValue (A : Allocation Agent Good8) (i j : Agent) : ℕ :=
  (if A .x = j then weight i .x else 0) +
  (if A .y = j then weight i .y else 0) +
  (if A .a = j then weight i .a else 0) +
  (if A .b = j then weight i .b else 0) +
  (if A .c = j then weight i .c else 0) +
  (if A .d = j then weight i .d else 0) +
  (if A .p = j then weight i .p else 0) +
  (if A .q = j then weight i .q else 0)

def agents : List Agent := [.one,.two,.three,.four]

def alloc8 (x y a b c d p q : Agent) : Allocation Agent Good8
  | .x => x | .y => y | .a => a | .b => b
  | .c => c | .d => d | .p => p | .q => q

def obstruct (A : Allocation Agent Good8) (i : Agent) (g : Good8) : Bool :=
  decide (i ≠ A g ∧ coeffValue A i i + weight i g < coeffValue A i (A g))

def dominates (A B : Allocation Agent Good8) : Bool :=
  (agents.all fun i => decide (coeffValue A i i ≤ coeffValue B i i)) &&
  (agents.any fun i => decide (coeffValue A i i < coeffValue B i i))

lemma weight_identity (i : Agent) (g : Good8) : (weight i g : ℝ) = v1 i g := by
  cases i <;> cases g <;> norm_num [weight, v1]

lemma coeffValue_eq_sum (A : Allocation Agent Good8) (i j : Agent) :
    coeffValue A i j = ∑ g ∈ bundle A j, weight i g := by
  have hU : (Finset.univ : Finset Good8) = {.x,.y,.a,.b,.c,.d,.p,.q} := rfl
  simp [bundle, Finset.sum_filter, hU, coeffValue, add_assoc]

lemma value_identity (A : Allocation Agent Good8) (i j : Agent) :
    value v1 i (bundle A j) = (coeffValue A i j : ℝ) := by
  simp only [coeffValue_eq_sum, value, Nat.cast_sum, weight_identity]

lemma obstruct_sound (A : Allocation Agent Good8) (i : Agent) (g : Good8)
    (h : obstruct A i g = true) : ¬ IsAlphaEFX v1 1 A := by
  simp only [obstruct, decide_eq_true_eq] at h
  intro hEFX
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have hle := hEFX i (A g) h.1 g hg
  simp only [one_mul] at hle
  have hsum : value v1 i ((bundle A (A g)).erase g) + v1 i g =
      value v1 i (bundle A (A g)) := Finset.sum_erase_add _ _ hg
  rw [value_identity] at hle hsum
  have hlt : (coeffValue A i i : ℝ) + (weight i g : ℝ) < coeffValue A i (A g) := by
    exact_mod_cast h.2
  rw [weight_identity] at hlt
  linarith

lemma dominates_sound (A B : Allocation Agent Good8) (h : dominates A B = true) :
    ParetoDominates v1 B A := by
  simp only [dominates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  have hi (i : Agent) : i ∈ agents := by cases i <;> simp [agents]
  constructor
  · intro i
    rw [value_identity, value_identity]
    exact_mod_cast h.1 i (hi i)
  · obtain ⟨i, _, hlt⟩ := h.2
    refine ⟨i, ?_⟩
    rw [value_identity, value_identity]
    exact_mod_cast hlt

abbrev Partial := Good8 → Option Agent

def Matches (M : Partial) (A : Allocation Agent Good8) : Prop :=
  ∀ g i, M g = some i → A g = i

def fill (M : Partial) (i : Agent) : Allocation Agent Good8 :=
  fun g => (M g).getD i

def setOwner (M : Partial) (g : Good8) (i : Agent) : Partial :=
  fun h => if h = g then some i else M h

def emptyPartial : Partial := fun _ => none

lemma matches_setOwner (M : Partial) (A : Allocation Agent Good8)
    (h : Matches M A) (g : Good8) : Matches (setOwner M g (A g)) A := by
  intro k i hi
  by_cases hk : k = g
  · subst k
    simpa [setOwner] using hi
  · exact h k i (by simpa [setOwner, hk] using hi)

lemma matches_empty (A : Allocation Agent Good8) : Matches emptyPartial A := by
  intro g i h
  simp [emptyPartial] at h

lemma bundle_own_subset_fill (M : Partial) (A : Allocation Agent Good8)
    (h : Matches M A) (i : Agent) : bundle A i ⊆ bundle (fill M i) i := by
  intro g hg
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  cases hm : M g with
  | none => simp [fill, hm]
  | some j =>
    have hj := h g j hm
    simpa [fill, hm] using hj.symm.trans hg

lemma bundle_fill_foreign_subset (M : Partial) (A : Allocation Agent Good8)
    (h : Matches M A) (i j : Agent) (hij : i ≠ j) :
    bundle (fill M i) j ⊆ bundle A j := by
  intro g hg
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  cases hm : M g with
  | none =>
    have he : i = j := by simpa [fill, hm] using hg
    exact (hij he).elim
  | some k =>
    have he : k = j := by simpa [fill, hm] using hg
    exact (h g k hm).trans he

lemma coeff_own_le_fill (M : Partial) (A : Allocation Agent Good8)
    (h : Matches M A) (i : Agent) : coeffValue A i i ≤ coeffValue (fill M i) i i := by
  rw [coeffValue_eq_sum, coeffValue_eq_sum]
  exact Finset.sum_le_sum_of_subset (bundle_own_subset_fill M A h i)

lemma coeff_fill_foreign_le (M : Partial) (A : Allocation Agent Good8)
    (h : Matches M A) (i j : Agent) (hij : i ≠ j) :
    coeffValue (fill M i) i j ≤ coeffValue A i j := by
  rw [coeffValue_eq_sum, coeffValue_eq_sum]
  exact Finset.sum_le_sum_of_subset (bundle_fill_foreign_subset M A h i j hij)

lemma partial_obstruct_transfer (M : Partial) (A : Allocation Agent Good8)
    (h : Matches M A) (i : Agent) (g : Good8) (hg : M g ≠ none)
    (ho : obstruct (fill M i) i g = true) : obstruct A i g = true := by
  cases hm : M g with
  | none => simp_all
  | some j =>
    have hAg : A g = j := h g j hm
    have hFg : fill M i g = j := by simp [fill, hm]
    simp only [obstruct, hFg, decide_eq_true_eq] at ho
    simp only [obstruct, hAg, decide_eq_true_eq]
    refine ⟨ho.1, ?_⟩
    calc
      coeffValue A i i + weight i g ≤ coeffValue (fill M i) i i + weight i g :=
        Nat.add_le_add_right (coeff_own_le_fill M A h i) _
      _ < coeffValue (fill M i) i j := ho.2
      _ ≤ coeffValue A i j := coeff_fill_foreign_le M A h i j ho.1

def dominatesPartial (M : Partial) (B : Allocation Agent Good8) : Bool :=
  (agents.all fun i => decide (coeffValue (fill M i) i i ≤ coeffValue B i i)) &&
  (agents.any fun i => decide (coeffValue (fill M i) i i < coeffValue B i i))

lemma partial_dominates_transfer (M : Partial) (A B : Allocation Agent Good8)
    (hm : Matches M A) (h : dominatesPartial M B = true) : dominates A B = true := by
  simp only [dominatesPartial, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at h
  simp only [dominates, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro i hi
    exact (coeff_own_le_fill M A hm i).trans (h.1 i hi)
  · obtain ⟨i, hi, hlt⟩ := h.2
    exact ⟨i, hi, lt_of_le_of_lt (coeff_own_le_fill M A hm i) hlt⟩

inductive Tree where
  | efx : Agent → Good8 → Tree
  | dom : Allocation Agent Good8 → Tree
  | branch : Good8 → Tree → Tree → Tree → Tree → Tree

def validTree (M : Partial) : Tree → Bool
  | .efx i g => decide (M g ≠ none) && obstruct (fill M i) i g
  | .dom B => dominatesPartial M B
  | .branch g t₁ t₂ t₃ t₄ =>
    validTree (setOwner M g .one) t₁ && validTree (setOwner M g .two) t₂ &&
    validTree (setOwner M g .three) t₃ && validTree (setOwner M g .four) t₄

lemma validTree_sound (M : Partial) (t : Tree) (A : Allocation Agent Good8)
    (hm : Matches M A) (hv : validTree M t = true) :
    ¬ (IsAlphaEFX v1 1 A ∧ IsParetoOptimal v1 A) := by
  induction t generalizing M with
  | efx i g =>
    simp only [validTree, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro h
    exact obstruct_sound A i g (partial_obstruct_transfer M A hm i g hv.1 hv.2) h.1
  | dom B =>
    intro h
    exact h.2 ⟨B, dominates_sound A B (partial_dominates_transfer M A B hm hv)⟩
  | branch g t₁ t₂ t₃ t₄ ih₁ ih₂ ih₃ ih₄ =>
    simp only [validTree, Bool.and_eq_true] at hv
    have hm' := matches_setOwner M A hm g
    cases ha : A g with
    | one => exact ih₁ _ (by simpa [ha] using hm') hv.1.1.1
    | two => exact ih₂ _ (by simpa [ha] using hm') hv.1.1.2
    | three => exact ih₃ _ (by simpa [ha] using hm') hv.1.2
    | four => exact ih₄ _ (by simpa [ha] using hm') hv.2

def tNode0 : Tree := .efx .two .a
def tNode1 : Tree := .efx .two .x
def tNode2 : Tree := .efx .three .y
def tNode3 : Tree := .efx .four .x
def tNode4 : Tree := .branch .c tNode1 tNode2 tNode3 tNode2
def tNode5 : Tree := .branch .c tNode1 tNode3 tNode1 tNode1
def tNode6 : Tree := .branch .c tNode1 tNode2 tNode1 tNode1
def tNode7 : Tree := .branch .b tNode1 tNode4 tNode5 tNode6
def tNode8 : Tree := .efx .three .x
def tNode9 : Tree := .branch .d tNode1 tNode8 tNode1 tNode1
def tNode10 : Tree := .branch .c tNode1 tNode3 tNode3 tNode9
def tNode11 : Tree := .branch .c tNode1 tNode9 tNode1 tNode1
def tNode12 : Tree := .branch .b tNode1 tNode10 tNode5 tNode11
def tNode13 : Tree := .branch .d tNode1 tNode2 tNode1 tNode1
def tNode14 : Tree := .branch .c tNode1 tNode2 tNode13 tNode2
def tNode15 : Tree := .branch .b tNode1 tNode14 tNode11 tNode6
def tNode16 : Tree := .branch .a tNode0 tNode7 tNode12 tNode15
def tNode17 : Tree := .efx .four .b
def tNode18 : Tree := .efx .three .a
def tNode19 : Tree := .branch .c tNode18 tNode18 tNode17 tNode18
def tNode20 : Tree := .efx .four .c
def tNode21 : Tree := .efx .four .a
def tNode22 : Tree := .branch .p tNode18 tNode18 tNode21 tNode18
def tNode23 : Tree := .branch .d tNode18 tNode21 tNode21 tNode22
def tNode24 : Tree := .branch .d tNode18 tNode18 tNode21 tNode18
def tNode25 : Tree := .branch .c tNode18 tNode20 tNode23 tNode24
def tNode26 : Tree := .branch .c tNode18 tNode18 tNode24 tNode18
def tNode27 : Tree := .branch .b tNode17 tNode19 tNode25 tNode26
def tNode28 : Tree := .efx .three .b
def tNode29 : Tree := .branch .c tNode28 tNode18 tNode21 tNode28
def tNode30 : Tree := .branch .c tNode21 tNode18 tNode21 tNode24
def tNode31 : Tree := .efx .three .c
def tNode32 : Tree := .efx .three .d
def tNode33 : Tree := .efx .one .p
def tNode34 : Tree := .branch .p tNode18 tNode33 tNode21 tNode18
def tNode35 : Tree := .branch .d tNode32 tNode18 tNode21 tNode34
def tNode36 : Tree := .branch .d tNode18 tNode2 tNode21 tNode18
def tNode37 : Tree := .branch .c tNode31 tNode18 tNode35 tNode36
def tNode38 : Tree := .branch .b tNode29 tNode21 tNode30 tNode37
def tNode39 : Tree := .branch .p tNode28 tNode28 tNode17 tNode28
def tNode40 : Tree := .branch .d tNode28 tNode17 tNode21 tNode39
def tNode41 : Tree := .branch .d tNode28 tNode28 tNode17 tNode28
def tNode42 : Tree := .branch .c tNode28 tNode20 tNode40 tNode41
def tNode43 : Tree := .branch .c tNode17 tNode28 tNode17 tNode41
def tNode44 : Tree := .branch .d tNode8 tNode31 tNode21 tNode31
def tNode45 : Tree := .efx .three .p
def tNode46 : Tree := .efx .four .p
def tNode47 : Tree := .efx .one .c
def tNode48 : Tree := .branch .q tNode17 tNode47 tNode47 tNode47
def tNode49 : Tree := .efx .three .q
def tNode50 : Tree := .dom (alloc8 .one .four .four .two .two .three .three .two)
def tNode51 : Tree := .branch .q tNode49 tNode49 tNode0 tNode50
def tNode52 : Tree := .branch .p tNode45 tNode46 tNode48 tNode51
def tNode53 : Tree := .branch .d tNode17 tNode17 tNode21 tNode52
def tNode54 : Tree := .dom (alloc8 .one .two .four .one .three .four .three .two)
def tNode55 : Tree := .branch .p tNode45 tNode45 tNode54 tNode31
def tNode56 : Tree := .branch .d tNode32 tNode32 tNode17 tNode55
def tNode57 : Tree := .branch .c tNode44 tNode20 tNode53 tNode56
def tNode58 : Tree := .branch .d tNode8 tNode31 tNode20 tNode31
def tNode59 : Tree := .branch .d tNode31 tNode2 tNode20 tNode31
def tNode60 : Tree := .efx .four .d
def tNode61 : Tree := .efx .four .q
def tNode62 : Tree := .dom (alloc8 .one .two .four .two .three .four .three .three)
def tNode63 : Tree := .branch .q tNode49 tNode61 tNode20 tNode62
def tNode64 : Tree := .dom (alloc8 .one .two .four .one .three .three .one .four)
def tNode65 : Tree := .branch .q tNode28 tNode28 tNode64 tNode28
def tNode66 : Tree := .branch .p tNode45 tNode45 tNode63 tNode65
def tNode67 : Tree := .branch .d tNode60 tNode60 tNode20 tNode66
def tNode68 : Tree := .dom (alloc8 .one .two .four .two .three .three .one .four)
def tNode69 : Tree := .branch .p tNode45 tNode45 tNode46 tNode68
def tNode70 : Tree := .branch .d tNode32 tNode32 tNode69 tNode28
def tNode71 : Tree := .branch .c tNode58 tNode59 tNode67 tNode70
def tNode72 : Tree := .branch .b tNode42 tNode43 tNode57 tNode71
def tNode73 : Tree := .efx .two .b
def tNode74 : Tree := .branch .q tNode73 tNode28 tNode17 tNode28
def tNode75 : Tree := .branch .p tNode28 tNode17 tNode17 tNode74
def tNode76 : Tree := .branch .d tNode28 tNode28 tNode75 tNode28
def tNode77 : Tree := .branch .c tNode28 tNode28 tNode76 tNode28
def tNode78 : Tree := .efx .one .q
def tNode79 : Tree := .branch .q tNode28 tNode78 tNode17 tNode28
def tNode80 : Tree := .branch .p tNode28 tNode33 tNode79 tNode18
def tNode81 : Tree := .branch .d tNode32 tNode28 tNode17 tNode80
def tNode82 : Tree := .branch .p tNode28 tNode33 tNode17 tNode18
def tNode83 : Tree := .branch .d tNode28 tNode2 tNode82 tNode18
def tNode84 : Tree := .branch .c tNode31 tNode28 tNode81 tNode83
def tNode85 : Tree := .branch .p tNode31 tNode31 tNode20 tNode31
def tNode86 : Tree := .branch .d tNode8 tNode31 tNode85 tNode31
def tNode87 : Tree := .branch .p tNode32 tNode32 tNode60 tNode32
def tNode88 : Tree := .efx .two .d
def tNode89 : Tree := .dom (alloc8 .three .two .one .one .three .four .one .four)
def tNode90 : Tree := .branch .q tNode17 tNode17 tNode88 tNode89
def tNode91 : Tree := .dom (alloc8 .one .three .four .two .two .four .three .two)
def tNode92 : Tree := .branch .q tNode61 tNode61 tNode88 tNode91
def tNode93 : Tree := .branch .p tNode46 tNode46 tNode90 tNode92
def tNode94 : Tree := .efx .two .p
def tNode95 : Tree := .dom (alloc8 .four .two .one .one .three .three .one .four)
def tNode96 : Tree := .branch .q tNode49 tNode61 tNode94 tNode95
def tNode97 : Tree := .branch .q tNode18 tNode18 tNode50 tNode18
def tNode98 : Tree := .branch .p tNode45 tNode45 tNode96 tNode97
def tNode99 : Tree := .branch .d tNode87 tNode60 tNode93 tNode98
def tNode100 : Tree := .branch .q tNode49 tNode61 tNode17 tNode62
def tNode101 : Tree := .branch .q tNode18 tNode18 tNode64 tNode18
def tNode102 : Tree := .branch .p tNode45 tNode45 tNode100 tNode101
def tNode103 : Tree := .branch .d tNode32 tNode32 tNode102 tNode18
def tNode104 : Tree := .branch .c tNode86 tNode59 tNode99 tNode103
def tNode105 : Tree := .branch .p tNode31 tNode2 tNode20 tNode31
def tNode106 : Tree := .branch .d tNode31 tNode2 tNode105 tNode18
def tNode107 : Tree := .branch .p tNode32 tNode2 tNode60 tNode32
def tNode108 : Tree := .branch .q tNode94 tNode45 tNode20 tNode45
def tNode109 : Tree := .branch .q tNode61 tNode61 tNode20 tNode91
def tNode110 : Tree := .dom (alloc8 .three .two .one .one .two .four .one .four)
def tNode111 : Tree := .branch .q tNode49 tNode61 tNode110 tNode78
def tNode112 : Tree := .branch .p tNode108 tNode46 tNode109 tNode111
def tNode113 : Tree := .dom (alloc8 .two .four .one .one .three .three .one .two)
def tNode114 : Tree := .branch .q tNode49 tNode49 tNode113 tNode50
def tNode115 : Tree := .branch .p tNode45 tNode45 tNode114 tNode18
def tNode116 : Tree := .branch .d tNode32 tNode107 tNode112 tNode115
def tNode117 : Tree := .branch .q tNode49 tNode49 tNode64 tNode0
def tNode118 : Tree := .branch .p tNode45 tNode45 tNode117 tNode18
def tNode119 : Tree := .branch .d tNode18 tNode18 tNode118 tNode18
def tNode120 : Tree := .branch .c tNode31 tNode106 tNode116 tNode119
def tNode121 : Tree := .branch .b tNode77 tNode84 tNode104 tNode120
def tNode122 : Tree := .branch .a tNode27 tNode38 tNode72 tNode121
def tNode123 : Tree := .efx .two .q
def tNode124 : Tree := .branch .q tNode0 tNode18 tNode123 tNode18
def tNode125 : Tree := .branch .p tNode18 tNode21 tNode21 tNode124
def tNode126 : Tree := .branch .d tNode18 tNode21 tNode21 tNode125
def tNode127 : Tree := .branch .q tNode0 tNode18 tNode0 tNode0
def tNode128 : Tree := .branch .p tNode0 tNode127 tNode0 tNode0
def tNode129 : Tree := .branch .d tNode0 tNode21 tNode88 tNode128
def tNode130 : Tree := .branch .c tNode0 tNode126 tNode20 tNode129
def tNode131 : Tree := .efx .two .y
def tNode132 : Tree := .branch .c tNode0 tNode17 tNode131 tNode0
def tNode133 : Tree := .branch .c tNode0 tNode129 tNode0 tNode0
def tNode134 : Tree := .branch .b tNode0 tNode130 tNode132 tNode133
def tNode135 : Tree := .branch .q tNode1 tNode28 tNode73 tNode73
def tNode136 : Tree := .branch .p tNode73 tNode17 tNode94 tNode135
def tNode137 : Tree := .branch .d tNode88 tNode21 tNode17 tNode136
def tNode138 : Tree := .branch .c tNode1 tNode137 tNode73 tNode73
def tNode139 : Tree := .efx .two .c
def tNode140 : Tree := .branch .q tNode1 tNode31 tNode139 tNode139
def tNode141 : Tree := .branch .p tNode139 tNode20 tNode94 tNode140
def tNode142 : Tree := .branch .d tNode88 tNode21 tNode20 tNode141
def tNode143 : Tree := .branch .q tNode49 tNode47 tNode47 tNode47
def tNode144 : Tree := .branch .q tNode49 tNode17 tNode61 tNode62
def tNode145 : Tree := .branch .p tNode46 tNode143 tNode46 tNode144
def tNode146 : Tree := .branch .d tNode17 tNode21 tNode17 tNode145
def tNode147 : Tree := .branch .q tNode94 tNode45 tNode94 tNode88
def tNode148 : Tree := .dom (alloc8 .three .one .four .two .two .four .one .two)
def tNode149 : Tree := .dom (alloc8 .three .one .four .two .two .four .one .four)
def tNode150 : Tree := .branch .p tNode147 tNode148 tNode94 tNode149
def tNode151 : Tree := .branch .d tNode60 tNode17 tNode60 tNode150
def tNode152 : Tree := .branch .c tNode142 tNode146 tNode20 tNode151
def tNode153 : Tree := .branch .c tNode73 tNode17 tNode131 tNode73
def tNode154 : Tree := .branch .d tNode60 tNode20 tNode60 tNode150
def tNode155 : Tree := .branch .p tNode94 tNode46 tNode94 tNode94
def tNode156 : Tree := .branch .d tNode88 tNode155 tNode88 tNode88
def tNode157 : Tree := .branch .c tNode139 tNode154 tNode139 tNode156
def tNode158 : Tree := .branch .b tNode138 tNode152 tNode153 tNode157
def tNode159 : Tree := .branch .c tNode1 tNode21 tNode0 tNode0
def tNode160 : Tree := .branch .d tNode0 tNode21 tNode0 tNode0
def tNode161 : Tree := .branch .c tNode21 tNode21 tNode0 tNode160
def tNode162 : Tree := .branch .c tNode0 tNode160 tNode0 tNode0
def tNode163 : Tree := .branch .b tNode159 tNode161 tNode0 tNode162
def tNode164 : Tree := .branch .p tNode73 tNode135 tNode73 tNode73
def tNode165 : Tree := .branch .d tNode73 tNode136 tNode88 tNode164
def tNode166 : Tree := .branch .c tNode1 tNode165 tNode73 tNode73
def tNode167 : Tree := .branch .p tNode139 tNode140 tNode139 tNode139
def tNode168 : Tree := .branch .d tNode139 tNode141 tNode88 tNode167
def tNode169 : Tree := .branch .q tNode88 tNode32 tNode123 tNode32
def tNode170 : Tree := .branch .p tNode32 tNode60 tNode60 tNode169
def tNode171 : Tree := .branch .q tNode49 tNode28 tNode61 tNode62
def tNode172 : Tree := .branch .p tNode46 tNode28 tNode46 tNode171
def tNode173 : Tree := .branch .q tNode94 tNode45 tNode123 tNode45
def tNode174 : Tree := .branch .q tNode49 tNode62 tNode61 tNode95
def tNode175 : Tree := .branch .q tNode94 tNode46 tNode78 tNode94
def tNode176 : Tree := .dom (alloc8 .one .four .four .two .two .three .three .three)
def tNode177 : Tree := .branch .q tNode49 tNode113 tNode123 tNode176
def tNode178 : Tree := .branch .p tNode173 tNode174 tNode175 tNode177
def tNode179 : Tree := .branch .d tNode170 tNode172 tNode60 tNode178
def tNode180 : Tree := .branch .d tNode139 tNode20 tNode139 tNode139
def tNode181 : Tree := .branch .q tNode88 tNode32 tNode88 tNode0
def tNode182 : Tree := .branch .p tNode88 tNode181 tNode88 tNode88
def tNode183 : Tree := .branch .q tNode94 tNode45 tNode94 tNode0
def tNode184 : Tree := .branch .p tNode183 tNode148 tNode94 tNode149
def tNode185 : Tree := .branch .q tNode123 tNode176 tNode123 tNode0
def tNode186 : Tree := .branch .p tNode94 tNode185 tNode94 tNode18
def tNode187 : Tree := .branch .d tNode182 tNode184 tNode88 tNode186
def tNode188 : Tree := .branch .c tNode168 tNode179 tNode180 tNode187
def tNode189 : Tree := .branch .d tNode73 tNode17 tNode73 tNode73
def tNode190 : Tree := .branch .c tNode73 tNode189 tNode131 tNode73
def tNode191 : Tree := .efx .one .d
def tNode192 : Tree := .branch .q tNode0 tNode191 tNode191 tNode191
def tNode193 : Tree := .branch .p tNode94 tNode185 tNode94 tNode192
def tNode194 : Tree := .branch .d tNode182 tNode184 tNode88 tNode193
def tNode195 : Tree := .branch .c tNode139 tNode194 tNode139 tNode0
def tNode196 : Tree := .branch .b tNode166 tNode188 tNode190 tNode195
def tNode197 : Tree := .branch .a tNode134 tNode158 tNode163 tNode196
def tNode198 : Tree := .branch .d tNode0 tNode18 tNode128 tNode88
def tNode199 : Tree := .branch .c tNode0 tNode18 tNode198 tNode18
def tNode200 : Tree := .branch .p tNode0 tNode18 tNode0 tNode0
def tNode201 : Tree := .branch .d tNode0 tNode18 tNode200 tNode88
def tNode202 : Tree := .branch .c tNode0 tNode201 tNode0 tNode0
def tNode203 : Tree := .branch .c tNode0 tNode18 tNode0 tNode131
def tNode204 : Tree := .branch .b tNode0 tNode199 tNode202 tNode203
def tNode205 : Tree := .branch .c tNode1 tNode28 tNode73 tNode73
def tNode206 : Tree := .dom (alloc8 .one .two .four .two .three .four .three .four)
def tNode207 : Tree := .branch .q tNode49 tNode206 tNode113 tNode49
def tNode208 : Tree := .branch .p tNode45 tNode18 tNode207 tNode45
def tNode209 : Tree := .branch .d tNode18 tNode18 tNode208 tNode18
def tNode210 : Tree := .dom (alloc8 .one .four .one .two .three .three .three .two)
def tNode211 : Tree := .branch .q tNode123 tNode17 tNode210 tNode123
def tNode212 : Tree := .branch .p tNode45 tNode18 tNode211 tNode45
def tNode213 : Tree := .branch .q tNode94 tNode45 tNode88 tNode94
def tNode214 : Tree := .branch .q tNode123 tNode78 tNode210 tNode123
def tNode215 : Tree := .dom (alloc8 .one .three .four .two .two .four .three .four)
def tNode216 : Tree := .branch .q tNode123 tNode215 tNode88 tNode123
def tNode217 : Tree := .branch .p tNode213 tNode214 tNode216 tNode94
def tNode218 : Tree := .branch .p tNode88 tNode32 tNode88 tNode88
def tNode219 : Tree := .branch .d tNode32 tNode212 tNode217 tNode218
def tNode220 : Tree := .branch .p tNode139 tNode31 tNode139 tNode139
def tNode221 : Tree := .branch .d tNode31 tNode18 tNode220 tNode139
def tNode222 : Tree := .branch .c tNode31 tNode209 tNode219 tNode221
def tNode223 : Tree := .dom (alloc8 .one .four .one .one .two .three .three .two)
def tNode224 : Tree := .branch .q tNode123 tNode18 tNode223 tNode123
def tNode225 : Tree := .branch .q tNode123 tNode176 tNode88 tNode123
def tNode226 : Tree := .branch .p tNode45 tNode224 tNode225 tNode94
def tNode227 : Tree := .branch .d tNode32 tNode18 tNode226 tNode32
def tNode228 : Tree := .dom (alloc8 .one .four .four .one .two .three .three .two)
def tNode229 : Tree := .branch .p tNode94 tNode228 tNode94 tNode94
def tNode230 : Tree := .branch .d tNode88 tNode229 tNode88 tNode88
def tNode231 : Tree := .branch .c tNode139 tNode227 tNode230 tNode139
def tNode232 : Tree := .branch .p tNode73 tNode18 tNode73 tNode33
def tNode233 : Tree := .branch .d tNode28 tNode18 tNode232 tNode73
def tNode234 : Tree := .branch .c tNode73 tNode233 tNode73 tNode131
def tNode235 : Tree := .branch .b tNode205 tNode222 tNode231 tNode234
def tNode236 : Tree := .branch .p tNode73 tNode28 tNode73 tNode73
def tNode237 : Tree := .branch .d tNode73 tNode28 tNode236 tNode88
def tNode238 : Tree := .branch .c tNode1 tNode237 tNode73 tNode73
def tNode239 : Tree := .branch .d tNode139 tNode31 tNode220 tNode88
def tNode240 : Tree := .branch .q tNode28 tNode28 tNode50 tNode28
def tNode241 : Tree := .branch .q tNode49 tNode113 tNode46 tNode123
def tNode242 : Tree := .branch .p tNode45 tNode240 tNode241 tNode45
def tNode243 : Tree := .branch .d tNode32 tNode28 tNode242 tNode32
def tNode244 : Tree := .branch .q tNode123 tNode28 tNode223 tNode123
def tNode245 : Tree := .branch .q tNode123 tNode176 tNode0 tNode123
def tNode246 : Tree := .branch .p tNode45 tNode244 tNode245 tNode94
def tNode247 : Tree := .branch .q tNode123 tNode215 tNode0 tNode123
def tNode248 : Tree := .dom (alloc8 .three .four .one .one .two .three .one .two)
def tNode249 : Tree := .branch .q tNode0 tNode248 tNode0 tNode0
def tNode250 : Tree := .branch .p tNode94 tNode247 tNode249 tNode94
def tNode251 : Tree := .branch .d tNode218 tNode246 tNode250 tNode88
def tNode252 : Tree := .branch .d tNode139 tNode31 tNode139 tNode139
def tNode253 : Tree := .branch .c tNode239 tNode243 tNode251 tNode252
def tNode254 : Tree := .dom (alloc8 .one .four .one .two .two .three .three .four)
def tNode255 : Tree := .branch .p tNode45 tNode31 tNode254 tNode94
def tNode256 : Tree := .branch .q tNode123 tNode50 tNode0 tNode123
def tNode257 : Tree := .branch .p tNode94 tNode256 tNode192 tNode94
def tNode258 : Tree := .branch .d tNode32 tNode255 tNode257 tNode88
def tNode259 : Tree := .branch .c tNode139 tNode258 tNode0 tNode139
def tNode260 : Tree := .branch .d tNode73 tNode28 tNode73 tNode73
def tNode261 : Tree := .branch .c tNode73 tNode260 tNode73 tNode131
def tNode262 : Tree := .branch .b tNode238 tNode253 tNode259 tNode261
def tNode263 : Tree := .branch .c tNode1 tNode28 tNode0 tNode0
def tNode264 : Tree := .branch .q tNode0 tNode18 tNode0 tNode78
def tNode265 : Tree := .branch .p tNode18 tNode18 tNode264 tNode33
def tNode266 : Tree := .branch .d tNode18 tNode18 tNode265 tNode2
def tNode267 : Tree := .branch .p tNode0 tNode18 tNode0 tNode33
def tNode268 : Tree := .branch .d tNode0 tNode267 tNode0 tNode0
def tNode269 : Tree := .branch .c tNode31 tNode266 tNode268 tNode0
def tNode270 : Tree := .branch .d tNode0 tNode18 tNode0 tNode0
def tNode271 : Tree := .branch .c tNode0 tNode270 tNode0 tNode0
def tNode272 : Tree := .branch .b tNode263 tNode269 tNode271 tNode0
def tNode273 : Tree := .branch .a tNode204 tNode235 tNode262 tNode272
def tNode274 : Tree := .branch .y tNode16 tNode122 tNode197 tNode273
def tNode275 : Tree := .branch .c tNode18 tNode28 tNode21 tNode28
def tNode276 : Tree := .branch .c tNode18 tNode21 tNode21 tNode24
def tNode277 : Tree := .branch .d tNode18 tNode32 tNode21 tNode22
def tNode278 : Tree := .branch .d tNode2 tNode18 tNode21 tNode18
def tNode279 : Tree := .branch .c tNode18 tNode31 tNode277 tNode278
def tNode280 : Tree := .branch .b tNode21 tNode275 tNode276 tNode279
def tNode281 : Tree := .efx .one .a
def tNode282 : Tree := .branch .p tNode18 tNode281 tNode21 tNode18
def tNode283 : Tree := .branch .d tNode21 tNode191 tNode21 tNode282
def tNode284 : Tree := .branch .d tNode18 tNode191 tNode21 tNode18
def tNode285 : Tree := .branch .c tNode20 tNode18 tNode283 tNode284
def tNode286 : Tree := .branch .c tNode18 tNode18 tNode284 tNode18
def tNode287 : Tree := .branch .b tNode19 tNode17 tNode285 tNode286
def tNode288 : Tree := .branch .d tNode88 tNode28 tNode17 tNode28
def tNode289 : Tree := .branch .c tNode28 tNode17 tNode17 tNode288
def tNode290 : Tree := .efx .one .b
def tNode291 : Tree := .branch .p tNode28 tNode290 tNode17 tNode28
def tNode292 : Tree := .branch .d tNode17 tNode191 tNode21 tNode291
def tNode293 : Tree := .branch .d tNode28 tNode191 tNode17 tNode28
def tNode294 : Tree := .branch .c tNode20 tNode28 tNode292 tNode293
def tNode295 : Tree := .branch .d tNode31 tNode8 tNode21 tNode31
def tNode296 : Tree := .branch .p tNode46 tNode45 tNode47 tNode62
def tNode297 : Tree := .branch .d tNode17 tNode17 tNode21 tNode296
def tNode298 : Tree := .branch .p tNode45 tNode45 tNode50 tNode31
def tNode299 : Tree := .branch .d tNode32 tNode32 tNode17 tNode298
def tNode300 : Tree := .branch .c tNode20 tNode295 tNode297 tNode299
def tNode301 : Tree := .branch .d tNode88 tNode31 tNode20 tNode31
def tNode302 : Tree := .branch .d tNode31 tNode8 tNode20 tNode31
def tNode303 : Tree := .branch .p tNode45 tNode45 tNode91 tNode50
def tNode304 : Tree := .branch .d tNode60 tNode60 tNode20 tNode303
def tNode305 : Tree := .branch .c tNode301 tNode302 tNode304 tNode70
def tNode306 : Tree := .branch .b tNode289 tNode294 tNode300 tNode305
def tNode307 : Tree := .branch .q tNode73 tNode28 tNode73 tNode73
def tNode308 : Tree := .branch .p tNode94 tNode28 tNode307 tNode18
def tNode309 : Tree := .branch .d tNode88 tNode32 tNode17 tNode308
def tNode310 : Tree := .branch .p tNode94 tNode28 tNode17 tNode18
def tNode311 : Tree := .branch .d tNode88 tNode28 tNode310 tNode18
def tNode312 : Tree := .branch .c tNode28 tNode31 tNode309 tNode311
def tNode313 : Tree := .branch .q tNode28 tNode290 tNode290 tNode290
def tNode314 : Tree := .branch .p tNode17 tNode290 tNode17 tNode313
def tNode315 : Tree := .branch .d tNode28 tNode191 tNode314 tNode28
def tNode316 : Tree := .branch .c tNode28 tNode28 tNode315 tNode28
def tNode317 : Tree := .branch .p tNode31 tNode47 tNode20 tNode31
def tNode318 : Tree := .branch .d tNode31 tNode8 tNode317 tNode31
def tNode319 : Tree := .branch .p tNode32 tNode191 tNode60 tNode32
def tNode320 : Tree := .branch .q tNode88 tNode78 tNode47 tNode88
def tNode321 : Tree := .dom (alloc8 .three .one .four .two .two .four .three .four)
def tNode322 : Tree := .branch .q tNode123 tNode78 tNode88 tNode321
def tNode323 : Tree := .branch .p tNode46 tNode46 tNode320 tNode322
def tNode324 : Tree := .branch .q tNode123 tNode78 tNode94 tNode176
def tNode325 : Tree := .branch .p tNode45 tNode45 tNode324 tNode50
def tNode326 : Tree := .branch .d tNode60 tNode319 tNode323 tNode325
def tNode327 : Tree := .branch .d tNode32 tNode32 tNode303 tNode18
def tNode328 : Tree := .branch .c tNode301 tNode318 tNode326 tNode327
def tNode329 : Tree := .branch .p tNode94 tNode31 tNode20 tNode31
def tNode330 : Tree := .branch .d tNode88 tNode31 tNode329 tNode18
def tNode331 : Tree := .branch .p tNode2 tNode32 tNode60 tNode32
def tNode332 : Tree := .branch .q tNode45 tNode33 tNode33 tNode33
def tNode333 : Tree := .branch .q tNode123 tNode78 tNode20 tNode321
def tNode334 : Tree := .branch .q tNode123 tNode78 tNode110 tNode33
def tNode335 : Tree := .branch .p tNode46 tNode332 tNode333 tNode334
def tNode336 : Tree := .branch .q tNode123 tNode78 tNode176 tNode191
def tNode337 : Tree := .branch .p tNode45 tNode45 tNode336 tNode191
def tNode338 : Tree := .branch .d tNode331 tNode32 tNode335 tNode337
def tNode339 : Tree := .branch .p tNode45 tNode45 tNode113 tNode47
def tNode340 : Tree := .branch .d tNode18 tNode18 tNode339 tNode18
def tNode341 : Tree := .branch .c tNode330 tNode31 tNode338 tNode340
def tNode342 : Tree := .branch .b tNode312 tNode316 tNode328 tNode341
def tNode343 : Tree := .branch .a tNode280 tNode287 tNode306 tNode342
def tNode344 : Tree := .branch .c tNode2 tNode47 tNode3 tNode2
def tNode345 : Tree := .efx .one .x
def tNode346 : Tree := .efx .one .y
def tNode347 : Tree := .branch .d tNode8 tNode345 tNode346 tNode346
def tNode348 : Tree := .branch .c tNode3 tNode346 tNode3 tNode347
def tNode349 : Tree := .branch .d tNode2 tNode345 tNode346 tNode346
def tNode350 : Tree := .branch .c tNode2 tNode346 tNode349 tNode2
def tNode351 : Tree := .branch .b tNode344 tNode345 tNode348 tNode350
def tNode352 : Tree := .branch .b tNode348 tNode345 tNode345 tNode345
def tNode353 : Tree := .branch .b tNode350 tNode345 tNode345 tNode345
def tNode354 : Tree := .branch .a tNode351 tNode345 tNode352 tNode353
def tNode355 : Tree := .branch .q tNode0 tNode49 tNode0 tNode0
def tNode356 : Tree := .branch .q tNode0 tNode49 tNode123 tNode176
def tNode357 : Tree := .branch .p tNode355 tNode46 tNode46 tNode356
def tNode358 : Tree := .branch .d tNode21 tNode17 tNode17 tNode357
def tNode359 : Tree := .branch .q tNode31 tNode47 tNode47 tNode47
def tNode360 : Tree := .branch .p tNode20 tNode47 tNode20 tNode359
def tNode361 : Tree := .branch .d tNode21 tNode31 tNode20 tNode360
def tNode362 : Tree := .dom (alloc8 .one .four .one .two .two .three .three .three)
def tNode363 : Tree := .branch .q tNode17 tNode49 tNode123 tNode362
def tNode364 : Tree := .branch .q tNode64 tNode78 tNode123 tNode45
def tNode365 : Tree := .branch .p tNode363 tNode332 tNode46 tNode364
def tNode366 : Tree := .branch .d tNode17 tNode60 tNode60 tNode365
def tNode367 : Tree := .branch .c tNode358 tNode361 tNode20 tNode366
def tNode368 : Tree := .branch .p tNode17 tNode290 tNode290 tNode290
def tNode369 : Tree := .branch .d tNode21 tNode290 tNode17 tNode368
def tNode370 : Tree := .branch .d tNode17 tNode290 tNode290 tNode290
def tNode371 : Tree := .branch .c tNode369 tNode290 tNode20 tNode370
def tNode372 : Tree := .branch .p tNode17 tNode290 tNode346 tNode290
def tNode373 : Tree := .branch .d tNode17 tNode191 tNode290 tNode372
def tNode374 : Tree := .branch .c tNode17 tNode17 tNode47 tNode373
def tNode375 : Tree := .dom (alloc8 .three .four .one .two .two .four .one .two)
def tNode376 : Tree := .branch .p tNode91 tNode33 tNode33 tNode375
def tNode377 : Tree := .branch .d tNode20 tNode60 tNode60 tNode376
def tNode378 : Tree := .branch .d tNode20 tNode47 tNode47 tNode47
def tNode379 : Tree := .branch .p tNode20 tNode47 tNode47 tNode47
def tNode380 : Tree := .branch .d tNode20 tNode191 tNode47 tNode379
def tNode381 : Tree := .dom (alloc8 .three .two .four .one .two .three .one .four)
def tNode382 : Tree := .branch .p tNode46 tNode33 tNode33 tNode381
def tNode383 : Tree := .dom (alloc8 .two .four .one .one .three .three .three .two)
def tNode384 : Tree := .branch .p tNode383 tNode33 tNode33 tNode47
def tNode385 : Tree := .branch .d tNode382 tNode191 tNode60 tNode384
def tNode386 : Tree := .branch .c tNode377 tNode378 tNode380 tNode385
def tNode387 : Tree := .branch .b tNode367 tNode371 tNode374 tNode386
def tNode388 : Tree := .branch .p tNode21 tNode281 tNode281 tNode281
def tNode389 : Tree := .branch .d tNode21 tNode281 tNode21 tNode388
def tNode390 : Tree := .branch .d tNode21 tNode281 tNode281 tNode281
def tNode391 : Tree := .branch .c tNode389 tNode281 tNode20 tNode390
def tNode392 : Tree := .branch .b tNode391 tNode345 tNode281 tNode281
def tNode393 : Tree := .branch .p tNode21 tNode281 tNode346 tNode281
def tNode394 : Tree := .branch .d tNode21 tNode191 tNode281 tNode393
def tNode395 : Tree := .branch .c tNode21 tNode21 tNode47 tNode394
def tNode396 : Tree := .branch .b tNode395 tNode281 tNode346 tNode281
def tNode397 : Tree := .dom (alloc8 .three .two .four .one .two .four .one .one)
def tNode398 : Tree := .branch .p tNode28 tNode33 tNode46 tNode397
def tNode399 : Tree := .branch .p tNode60 tNode191 tNode191 tNode191
def tNode400 : Tree := .branch .q tNode94 tNode78 tNode123 tNode176
def tNode401 : Tree := .branch .p tNode400 tNode33 tNode33 tNode375
def tNode402 : Tree := .branch .d tNode398 tNode399 tNode60 tNode401
def tNode403 : Tree := .branch .d tNode379 tNode47 tNode47 tNode47
def tNode404 : Tree := .branch .q tNode139 tNode47 tNode47 tNode47
def tNode405 : Tree := .branch .p tNode404 tNode47 tNode47 tNode47
def tNode406 : Tree := .branch .d tNode20 tNode191 tNode47 tNode405
def tNode407 : Tree := .branch .p tNode60 tNode191 tNode191 tNode47
def tNode408 : Tree := .branch .q tNode176 tNode78 tNode78 tNode18
def tNode409 : Tree := .branch .p tNode408 tNode33 tNode33 tNode47
def tNode410 : Tree := .branch .d tNode376 tNode191 tNode407 tNode409
def tNode411 : Tree := .branch .c tNode402 tNode403 tNode406 tNode410
def tNode412 : Tree := .dom (alloc8 .three .two .four .one .three .four .one .two)
def tNode413 : Tree := .branch .p tNode412 tNode33 tNode33 tNode281
def tNode414 : Tree := .branch .d tNode413 tNode191 tNode191 tNode191
def tNode415 : Tree := .branch .c tNode414 tNode47 tNode47 tNode47
def tNode416 : Tree := .branch .b tNode411 tNode290 tNode290 tNode415
def tNode417 : Tree := .branch .a tNode387 tNode392 tNode396 tNode416
def tNode418 : Tree := .branch .q tNode0 tNode49 tNode176 tNode123
def tNode419 : Tree := .branch .p tNode18 tNode45 tNode418 tNode45
def tNode420 : Tree := .branch .d tNode18 tNode18 tNode419 tNode18
def tNode421 : Tree := .branch .q tNode17 tNode49 tNode176 tNode123
def tNode422 : Tree := .branch .p tNode18 tNode45 tNode421 tNode45
def tNode423 : Tree := .branch .q tNode362 tNode49 tNode149 tNode123
def tNode424 : Tree := .branch .q tNode215 tNode78 tNode321 tNode123
def tNode425 : Tree := .branch .q tNode94 tNode78 tNode94 tNode33
def tNode426 : Tree := .branch .p tNode423 tNode332 tNode424 tNode425
def tNode427 : Tree := .branch .q tNode88 tNode78 tNode88 tNode191
def tNode428 : Tree := .branch .p tNode32 tNode32 tNode427 tNode191
def tNode429 : Tree := .branch .d tNode422 tNode32 tNode426 tNode428
def tNode430 : Tree := .branch .q tNode139 tNode78 tNode139 tNode47
def tNode431 : Tree := .branch .p tNode31 tNode31 tNode430 tNode47
def tNode432 : Tree := .branch .d tNode18 tNode31 tNode431 tNode88
def tNode433 : Tree := .branch .c tNode420 tNode31 tNode429 tNode432
def tNode434 : Tree := .branch .d tNode28 tNode290 tNode290 tNode290
def tNode435 : Tree := .branch .c tNode28 tNode290 tNode434 tNode28
def tNode436 : Tree := .branch .p tNode50 tNode33 tNode375 tNode33
def tNode437 : Tree := .branch .d tNode18 tNode32 tNode436 tNode32
def tNode438 : Tree := .branch .d tNode31 tNode47 tNode47 tNode47
def tNode439 : Tree := .branch .q tNode321 tNode78 tNode88 tNode78
def tNode440 : Tree := .branch .p tNode439 tNode33 tNode47 tNode33
def tNode441 : Tree := .branch .p tNode32 tNode191 tNode47 tNode191
def tNode442 : Tree := .branch .d tNode436 tNode191 tNode440 tNode441
def tNode443 : Tree := .branch .p tNode31 tNode47 tNode47 tNode47
def tNode444 : Tree := .branch .d tNode31 tNode191 tNode443 tNode47
def tNode445 : Tree := .branch .c tNode437 tNode438 tNode442 tNode444
def tNode446 : Tree := .branch .p tNode18 tNode290 tNode290 tNode290
def tNode447 : Tree := .branch .d tNode18 tNode28 tNode446 tNode191
def tNode448 : Tree := .branch .q tNode73 tNode290 tNode290 tNode290
def tNode449 : Tree := .branch .p tNode448 tNode290 tNode290 tNode346
def tNode450 : Tree := .branch .d tNode446 tNode191 tNode449 tNode290
def tNode451 : Tree := .branch .c tNode447 tNode31 tNode450 tNode47
def tNode452 : Tree := .branch .b tNode433 tNode435 tNode445 tNode451
def tNode453 : Tree := .branch .d tNode18 tNode281 tNode281 tNode281
def tNode454 : Tree := .branch .c tNode18 tNode281 tNode453 tNode18
def tNode455 : Tree := .branch .b tNode454 tNode345 tNode281 tNode281
def tNode456 : Tree := .branch .d tNode28 tNode32 tNode436 tNode32
def tNode457 : Tree := .branch .q tNode321 tNode78 tNode20 tNode78
def tNode458 : Tree := .branch .p tNode457 tNode33 tNode47 tNode33
def tNode459 : Tree := .branch .d tNode436 tNode191 tNode458 tNode441
def tNode460 : Tree := .branch .c tNode456 tNode438 tNode459 tNode444
def tNode461 : Tree := .branch .p tNode31 tNode33 tNode281 tNode33
def tNode462 : Tree := .branch .d tNode461 tNode191 tNode191 tNode191
def tNode463 : Tree := .branch .c tNode462 tNode47 tNode47 tNode47
def tNode464 : Tree := .branch .b tNode460 tNode290 tNode463 tNode290
def tNode465 : Tree := .branch .p tNode18 tNode281 tNode281 tNode281
def tNode466 : Tree := .branch .d tNode18 tNode18 tNode465 tNode191
def tNode467 : Tree := .branch .q tNode0 tNode281 tNode281 tNode281
def tNode468 : Tree := .branch .p tNode467 tNode281 tNode281 tNode346
def tNode469 : Tree := .branch .d tNode465 tNode191 tNode468 tNode281
def tNode470 : Tree := .branch .c tNode466 tNode31 tNode469 tNode47
def tNode471 : Tree := .branch .b tNode470 tNode281 tNode281 tNode346
def tNode472 : Tree := .branch .a tNode452 tNode455 tNode464 tNode471
def tNode473 : Tree := .branch .y tNode343 tNode354 tNode417 tNode472
def tNode474 : Tree := .branch .c tNode0 tNode21 tNode21 tNode160
def tNode475 : Tree := .branch .c tNode0 tNode21 tNode1 tNode0
def tNode476 : Tree := .branch .b tNode0 tNode474 tNode475 tNode162
def tNode477 : Tree := .branch .c tNode131 tNode17 tNode73 tNode73
def tNode478 : Tree := .branch .q tNode61 tNode47 tNode78 tNode397
def tNode479 : Tree := .branch .p tNode46 tNode47 tNode46 tNode478
def tNode480 : Tree := .branch .d tNode17 tNode21 tNode17 tNode479
def tNode481 : Tree := .branch .p tNode94 tNode20 tNode47 tNode404
def tNode482 : Tree := .branch .d tNode20 tNode21 tNode88 tNode481
def tNode483 : Tree := .branch .q tNode94 tNode33 tNode33 tNode33
def tNode484 : Tree := .branch .p tNode94 tNode91 tNode483 tNode215
def tNode485 : Tree := .branch .d tNode60 tNode17 tNode60 tNode484
def tNode486 : Tree := .branch .c tNode20 tNode480 tNode482 tNode485
def tNode487 : Tree := .branch .p tNode94 tNode17 tNode290 tNode448
def tNode488 : Tree := .branch .d tNode17 tNode21 tNode191 tNode487
def tNode489 : Tree := .branch .c tNode73 tNode488 tNode1 tNode73
def tNode490 : Tree := .branch .d tNode60 tNode20 tNode60 tNode484
def tNode491 : Tree := .branch .c tNode139 tNode490 tNode139 tNode156
def tNode492 : Tree := .branch .b tNode477 tNode486 tNode489 tNode491
def tNode493 : Tree := .branch .c tNode131 tNode17 tNode0 tNode0
def tNode494 : Tree := .branch .q tNode123 tNode281 tNode281 tNode281
def tNode495 : Tree := .branch .p tNode21 tNode21 tNode281 tNode494
def tNode496 : Tree := .branch .d tNode21 tNode21 tNode191 tNode495
def tNode497 : Tree := .branch .p tNode0 tNode467 tNode281 tNode0
def tNode498 : Tree := .branch .d tNode88 tNode21 tNode191 tNode497
def tNode499 : Tree := .branch .c tNode20 tNode496 tNode0 tNode498
def tNode500 : Tree := .branch .c tNode0 tNode498 tNode0 tNode0
def tNode501 : Tree := .branch .b tNode493 tNode499 tNode0 tNode500
def tNode502 : Tree := .branch .c tNode131 tNode189 tNode73 tNode73
def tNode503 : Tree := .branch .q tNode28 tNode47 tNode78 tNode28
def tNode504 : Tree := .branch .q tNode61 tNode17 tNode78 tNode397
def tNode505 : Tree := .branch .p tNode46 tNode503 tNode46 tNode504
def tNode506 : Tree := .branch .q tNode123 tNode191 tNode191 tNode191
def tNode507 : Tree := .branch .p tNode60 tNode60 tNode191 tNode506
def tNode508 : Tree := .branch .q tNode94 tNode46 tNode94 tNode94
def tNode509 : Tree := .dom (alloc8 .four .two .one .one .three .three .three .four)
def tNode510 : Tree := .branch .q tNode61 tNode397 tNode78 tNode509
def tNode511 : Tree := .branch .q tNode123 tNode33 tNode33 tNode33
def tNode512 : Tree := .dom (alloc8 .three .four .one .two .two .four .one .one)
def tNode513 : Tree := .branch .q tNode123 tNode383 tNode78 tNode512
def tNode514 : Tree := .branch .p tNode508 tNode510 tNode511 tNode513
def tNode515 : Tree := .branch .d tNode60 tNode505 tNode507 tNode514
def tNode516 : Tree := .branch .p tNode139 tNode404 tNode47 tNode139
def tNode517 : Tree := .branch .d tNode88 tNode481 tNode139 tNode516
def tNode518 : Tree := .branch .q tNode88 tNode191 tNode191 tNode191
def tNode519 : Tree := .branch .p tNode88 tNode518 tNode191 tNode88
def tNode520 : Tree := .branch .q tNode123 tNode321 tNode78 tNode0
def tNode521 : Tree := .branch .q tNode0 tNode18 tNode78 tNode47
def tNode522 : Tree := .branch .p tNode94 tNode520 tNode94 tNode521
def tNode523 : Tree := .branch .d tNode88 tNode484 tNode519 tNode522
def tNode524 : Tree := .branch .c tNode180 tNode515 tNode517 tNode523
def tNode525 : Tree := .branch .p tNode73 tNode448 tNode290 tNode73
def tNode526 : Tree := .branch .d tNode88 tNode487 tNode191 tNode525
def tNode527 : Tree := .branch .c tNode73 tNode526 tNode1 tNode73
def tNode528 : Tree := .branch .q tNode123 tNode321 tNode78 tNode191
def tNode529 : Tree := .branch .p tNode94 tNode528 tNode94 tNode191
def tNode530 : Tree := .branch .d tNode88 tNode484 tNode519 tNode529
def tNode531 : Tree := .branch .c tNode139 tNode530 tNode139 tNode0
def tNode532 : Tree := .branch .b tNode502 tNode524 tNode527 tNode531
def tNode533 : Tree := .branch .a tNode476 tNode492 tNode501 tNode532
def tNode534 : Tree := .dom (alloc8 .one .two .four .one .three .three .three .four)
def tNode535 : Tree := .branch .q tNode0 tNode17 tNode17 tNode534
def tNode536 : Tree := .branch .q tNode0 tNode61 tNode61 tNode91
def tNode537 : Tree := .branch .p tNode535 tNode46 tNode46 tNode536
def tNode538 : Tree := .branch .d tNode21 tNode17 tNode17 tNode537
def tNode539 : Tree := .branch .p tNode20 tNode20 tNode47 tNode48
def tNode540 : Tree := .branch .d tNode21 tNode20 tNode3 tNode539
def tNode541 : Tree := .branch .q tNode17 tNode61 tNode61 tNode148
def tNode542 : Tree := .branch .q tNode17 tNode33 tNode33 tNode33
def tNode543 : Tree := .branch .q tNode110 tNode61 tNode78 tNode49
def tNode544 : Tree := .branch .p tNode541 tNode46 tNode542 tNode543
def tNode545 : Tree := .branch .d tNode17 tNode60 tNode60 tNode544
def tNode546 : Tree := .branch .c tNode538 tNode20 tNode540 tNode545
def tNode547 : Tree := .branch .p tNode17 tNode346 tNode290 tNode290
def tNode548 : Tree := .branch .d tNode17 tNode290 tNode191 tNode547
def tNode549 : Tree := .branch .c tNode17 tNode47 tNode17 tNode548
def tNode550 : Tree := .branch .d tNode21 tNode17 tNode290 tNode368
def tNode551 : Tree := .branch .c tNode550 tNode20 tNode290 tNode370
def tNode552 : Tree := .branch .q tNode20 tNode61 tNode78 tNode397
def tNode553 : Tree := .dom (alloc8 .three .two .four .one .three .four .one .four)
def tNode554 : Tree := .branch .q tNode553 tNode191 tNode191 tNode191
def tNode555 : Tree := .branch .p tNode552 tNode33 tNode33 tNode554
def tNode556 : Tree := .branch .d tNode20 tNode60 tNode60 tNode555
def tNode557 : Tree := .branch .d tNode20 tNode47 tNode191 tNode379
def tNode558 : Tree := .branch .q tNode110 tNode78 tNode78 tNode88
def tNode559 : Tree := .branch .p tNode558 tNode33 tNode33 tNode47
def tNode560 : Tree := .branch .d tNode382 tNode60 tNode191 tNode559
def tNode561 : Tree := .branch .c tNode556 tNode557 tNode378 tNode560
def tNode562 : Tree := .branch .b tNode546 tNode549 tNode551 tNode561
def tNode563 : Tree := .branch .p tNode21 tNode346 tNode281 tNode281
def tNode564 : Tree := .branch .d tNode21 tNode281 tNode191 tNode563
def tNode565 : Tree := .branch .c tNode21 tNode47 tNode21 tNode564
def tNode566 : Tree := .branch .b tNode565 tNode346 tNode281 tNode281
def tNode567 : Tree := .branch .d tNode21 tNode21 tNode281 tNode388
def tNode568 : Tree := .branch .c tNode567 tNode20 tNode281 tNode390
def tNode569 : Tree := .branch .b tNode568 tNode281 tNode345 tNode281
def tNode570 : Tree := .branch .q tNode88 tNode28 tNode17 tNode28
def tNode571 : Tree := .branch .q tNode88 tNode78 tNode78 tNode553
def tNode572 : Tree := .branch .p tNode570 tNode46 tNode33 tNode571
def tNode573 : Tree := .branch .q tNode94 tNode61 tNode78 tNode509
def tNode574 : Tree := .branch .p tNode573 tNode33 tNode33 tNode554
def tNode575 : Tree := .branch .d tNode572 tNode60 tNode399 tNode574
def tNode576 : Tree := .branch .q tNode20 tNode47 tNode47 tNode47
def tNode577 : Tree := .branch .p tNode576 tNode47 tNode47 tNode47
def tNode578 : Tree := .branch .d tNode20 tNode47 tNode191 tNode577
def tNode579 : Tree := .branch .q tNode17 tNode61 tNode78 tNode397
def tNode580 : Tree := .branch .q tNode553 tNode47 tNode47 tNode47
def tNode581 : Tree := .branch .p tNode579 tNode33 tNode33 tNode580
def tNode582 : Tree := .branch .q tNode509 tNode78 tNode78 tNode375
def tNode583 : Tree := .branch .p tNode582 tNode33 tNode33 tNode47
def tNode584 : Tree := .branch .d tNode581 tNode407 tNode191 tNode583
def tNode585 : Tree := .branch .c tNode575 tNode578 tNode403 tNode584
def tNode586 : Tree := .branch .b tNode585 tNode290 tNode290 tNode415
def tNode587 : Tree := .branch .a tNode562 tNode566 tNode569 tNode586
def tNode588 : Tree := .branch .c tNode1 tNode3 tNode47 tNode1
def tNode589 : Tree := .branch .d tNode1 tNode346 tNode345 tNode346
def tNode590 : Tree := .branch .c tNode3 tNode3 tNode346 tNode589
def tNode591 : Tree := .branch .c tNode1 tNode589 tNode346 tNode1
def tNode592 : Tree := .branch .b tNode588 tNode590 tNode345 tNode591
def tNode593 : Tree := .branch .c tNode1 tNode3 tNode346 tNode1
def tNode594 : Tree := .branch .b tNode593 tNode345 tNode345 tNode345
def tNode595 : Tree := .branch .b tNode591 tNode345 tNode345 tNode345
def tNode596 : Tree := .branch .a tNode592 tNode594 tNode345 tNode595
def tNode597 : Tree := .branch .q tNode0 tNode210 tNode0 tNode0
def tNode598 : Tree := .branch .q tNode0 tNode215 tNode123 tNode123
def tNode599 : Tree := .branch .p tNode597 tNode598 tNode94 tNode94
def tNode600 : Tree := .branch .q tNode0 tNode149 tNode123 tNode123
def tNode601 : Tree := .branch .q tNode210 tNode49 tNode78 tNode123
def tNode602 : Tree := .branch .q tNode0 tNode33 tNode33 tNode33
def tNode603 : Tree := .branch .p tNode600 tNode601 tNode602 tNode94
def tNode604 : Tree := .branch .p tNode88 tNode192 tNode191 tNode88
def tNode605 : Tree := .branch .d tNode599 tNode603 tNode604 tNode88
def tNode606 : Tree := .branch .c tNode0 tNode605 tNode139 tNode139
def tNode607 : Tree := .branch .q tNode0 tNode553 tNode78 tNode78
def tNode608 : Tree := .branch .p tNode127 tNode607 tNode33 tNode94
def tNode609 : Tree := .branch .q tNode0 tNode321 tNode78 tNode123
def tNode610 : Tree := .branch .p tNode609 tNode554 tNode33 tNode33
def tNode611 : Tree := .branch .p tNode88 tNode191 tNode191 tNode191
def tNode612 : Tree := .branch .d tNode608 tNode610 tNode611 tNode88
def tNode613 : Tree := .branch .q tNode46 tNode383 tNode78 tNode123
def tNode614 : Tree := .branch .p tNode613 tNode580 tNode33 tNode33
def tNode615 : Tree := .dom (alloc8 .three .two .four .one .two .four .one .four)
def tNode616 : Tree := .branch .q tNode509 tNode615 tNode78 tNode78
def tNode617 : Tree := .branch .p tNode616 tNode47 tNode33 tNode33
def tNode618 : Tree := .branch .p tNode518 tNode47 tNode191 tNode191
def tNode619 : Tree := .branch .d tNode614 tNode617 tNode191 tNode618
def tNode620 : Tree := .branch .p tNode139 tNode47 tNode47 tNode47
def tNode621 : Tree := .branch .d tNode620 tNode47 tNode47 tNode47
def tNode622 : Tree := .branch .d tNode139 tNode620 tNode191 tNode47
def tNode623 : Tree := .branch .c tNode612 tNode619 tNode621 tNode622
def tNode624 : Tree := .branch .p tNode73 tNode290 tNode290 tNode290
def tNode625 : Tree := .branch .d tNode624 tNode290 tNode290 tNode290
def tNode626 : Tree := .branch .c tNode73 tNode625 tNode290 tNode73
def tNode627 : Tree := .branch .p tNode73 tNode290 tNode290 tNode346
def tNode628 : Tree := .branch .d tNode73 tNode627 tNode191 tNode290
def tNode629 : Tree := .branch .c tNode73 tNode628 tNode73 tNode47
def tNode630 : Tree := .branch .b tNode606 tNode623 tNode626 tNode629
def tNode631 : Tree := .dom (alloc8 .three .four .one .two .two .three .one .four)
def tNode632 : Tree := .branch .p tNode94 tNode631 tNode33 tNode33
def tNode633 : Tree := .branch .d tNode88 tNode632 tNode88 tNode88
def tNode634 : Tree := .branch .q tNode88 tNode321 tNode78 tNode123
def tNode635 : Tree := .branch .p tNode634 tNode580 tNode33 tNode33
def tNode636 : Tree := .dom (alloc8 .three .four .one .one .two .three .three .two)
def tNode637 : Tree := .branch .q tNode636 tNode20 tNode78 tNode78
def tNode638 : Tree := .branch .p tNode637 tNode47 tNode33 tNode33
def tNode639 : Tree := .branch .p tNode88 tNode47 tNode191 tNode191
def tNode640 : Tree := .branch .d tNode635 tNode638 tNode191 tNode639
def tNode641 : Tree := .branch .c tNode633 tNode640 tNode139 tNode139
def tNode642 : Tree := .branch .p tNode631 tNode281 tNode33 tNode33
def tNode643 : Tree := .branch .d tNode642 tNode191 tNode191 tNode191
def tNode644 : Tree := .branch .c tNode643 tNode47 tNode47 tNode47
def tNode645 : Tree := .branch .b tNode641 tNode644 tNode290 tNode290
def tNode646 : Tree := .branch .p tNode0 tNode281 tNode281 tNode281
def tNode647 : Tree := .branch .d tNode646 tNode281 tNode281 tNode281
def tNode648 : Tree := .branch .c tNode0 tNode647 tNode281 tNode0
def tNode649 : Tree := .branch .b tNode648 tNode281 tNode345 tNode281
def tNode650 : Tree := .branch .p tNode0 tNode281 tNode281 tNode346
def tNode651 : Tree := .branch .d tNode0 tNode650 tNode191 tNode281
def tNode652 : Tree := .branch .c tNode0 tNode651 tNode0 tNode47
def tNode653 : Tree := .branch .b tNode652 tNode281 tNode281 tNode346
def tNode654 : Tree := .branch .a tNode630 tNode645 tNode649 tNode653
def tNode655 : Tree := .branch .y tNode533 tNode587 tNode596 tNode654
def tNode656 : Tree := .branch .p tNode18 tNode18 tNode127 tNode18
def tNode657 : Tree := .branch .d tNode2 tNode18 tNode656 tNode18
def tNode658 : Tree := .branch .d tNode0 tNode200 tNode0 tNode0
def tNode659 : Tree := .branch .c tNode0 tNode657 tNode658 tNode31
def tNode660 : Tree := .branch .c tNode0 tNode28 tNode0 tNode1
def tNode661 : Tree := .branch .b tNode0 tNode659 tNode271 tNode660
def tNode662 : Tree := .branch .p tNode73 tNode18 tNode73 tNode73
def tNode663 : Tree := .branch .d tNode73 tNode18 tNode662 tNode28
def tNode664 : Tree := .branch .c tNode131 tNode663 tNode73 tNode73
def tNode665 : Tree := .branch .d tNode139 tNode18 tNode220 tNode31
def tNode666 : Tree := .branch .q tNode49 tNode47 tNode397 tNode78
def tNode667 : Tree := .branch .p tNode45 tNode47 tNode666 tNode45
def tNode668 : Tree := .branch .d tNode18 tNode18 tNode667 tNode18
def tNode669 : Tree := .branch .p tNode45 tNode191 tNode95 tNode45
def tNode670 : Tree := .branch .q tNode123 tNode33 tNode636 tNode78
def tNode671 : Tree := .branch .q tNode123 tNode321 tNode88 tNode78
def tNode672 : Tree := .branch .p tNode94 tNode670 tNode671 tNode483
def tNode673 : Tree := .branch .d tNode218 tNode669 tNode672 tNode32
def tNode674 : Tree := .branch .c tNode665 tNode668 tNode673 tNode31
def tNode675 : Tree := .branch .p tNode94 tNode50 tNode215 tNode45
def tNode676 : Tree := .branch .d tNode32 tNode18 tNode675 tNode32
def tNode677 : Tree := .branch .c tNode139 tNode676 tNode230 tNode139
def tNode678 : Tree := .branch .c tNode73 tNode28 tNode73 tNode1
def tNode679 : Tree := .branch .b tNode664 tNode674 tNode677 tNode678
def tNode680 : Tree := .branch .c tNode131 tNode260 tNode73 tNode73
def tNode681 : Tree := .branch .q tNode123 tNode397 tNode46 tNode78
def tNode682 : Tree := .branch .p tNode45 tNode206 tNode681 tNode45
def tNode683 : Tree := .branch .d tNode32 tNode28 tNode682 tNode32
def tNode684 : Tree := .branch .q tNode123 tNode321 tNode0 tNode78
def tNode685 : Tree := .branch .q tNode0 tNode20 tNode47 tNode78
def tNode686 : Tree := .branch .p tNode94 tNode684 tNode685 tNode94
def tNode687 : Tree := .branch .p tNode88 tNode32 tNode88 tNode191
def tNode688 : Tree := .branch .d tNode88 tNode675 tNode686 tNode687
def tNode689 : Tree := .branch .p tNode139 tNode31 tNode139 tNode47
def tNode690 : Tree := .branch .d tNode88 tNode31 tNode689 tNode139
def tNode691 : Tree := .branch .c tNode252 tNode683 tNode688 tNode690
def tNode692 : Tree := .branch .p tNode94 tNode31 tNode50 tNode45
def tNode693 : Tree := .branch .p tNode94 tNode176 tNode191 tNode94
def tNode694 : Tree := .branch .d tNode88 tNode692 tNode693 tNode32
def tNode695 : Tree := .branch .c tNode139 tNode694 tNode0 tNode139
def tNode696 : Tree := .branch .p tNode73 tNode28 tNode73 tNode290
def tNode697 : Tree := .branch .d tNode88 tNode28 tNode696 tNode191
def tNode698 : Tree := .branch .c tNode73 tNode697 tNode73 tNode1
def tNode699 : Tree := .branch .b tNode680 tNode691 tNode695 tNode698
def tNode700 : Tree := .branch .c tNode131 tNode18 tNode0 tNode0
def tNode701 : Tree := .branch .p tNode0 tNode467 tNode0 tNode281
def tNode702 : Tree := .branch .d tNode88 tNode18 tNode701 tNode191
def tNode703 : Tree := .branch .c tNode18 tNode18 tNode702 tNode0
def tNode704 : Tree := .branch .p tNode0 tNode18 tNode0 tNode281
def tNode705 : Tree := .branch .d tNode88 tNode18 tNode704 tNode191
def tNode706 : Tree := .branch .c tNode0 tNode705 tNode0 tNode0
def tNode707 : Tree := .branch .b tNode700 tNode703 tNode706 tNode0
def tNode708 : Tree := .branch .a tNode661 tNode679 tNode699 tNode707
def tNode709 : Tree := .branch .q tNode0 tNode49 tNode62 tNode49
def tNode710 : Tree := .branch .p tNode18 tNode45 tNode709 tNode45
def tNode711 : Tree := .branch .d tNode18 tNode18 tNode710 tNode18
def tNode712 : Tree := .branch .q tNode31 tNode47 tNode20 tNode78
def tNode713 : Tree := .branch .p tNode31 tNode47 tNode712 tNode31
def tNode714 : Tree := .branch .d tNode18 tNode2 tNode713 tNode31
def tNode715 : Tree := .branch .q tNode17 tNode49 tNode62 tNode49
def tNode716 : Tree := .branch .p tNode18 tNode45 tNode715 tNode45
def tNode717 : Tree := .branch .q tNode32 tNode191 tNode60 tNode78
def tNode718 : Tree := .branch .p tNode32 tNode191 tNode717 tNode32
def tNode719 : Tree := .dom (alloc8 .one .two .four .one .three .four .three .three)
def tNode720 : Tree := .branch .q tNode719 tNode61 tNode148 tNode49
def tNode721 : Tree := .branch .q tNode46 tNode33 tNode46 tNode78
def tNode722 : Tree := .dom (alloc8 .three .one .four .two .two .four .three .two)
def tNode723 : Tree := .branch .q tNode91 tNode61 tNode722 tNode78
def tNode724 : Tree := .branch .p tNode720 tNode721 tNode723 tNode332
def tNode725 : Tree := .branch .d tNode716 tNode718 tNode724 tNode32
def tNode726 : Tree := .branch .c tNode711 tNode714 tNode725 tNode31
def tNode727 : Tree := .branch .d tNode18 tNode191 tNode446 tNode28
def tNode728 : Tree := .branch .q tNode17 tNode290 tNode290 tNode290
def tNode729 : Tree := .branch .p tNode728 tNode346 tNode290 tNode290
def tNode730 : Tree := .branch .d tNode446 tNode290 tNode729 tNode191
def tNode731 : Tree := .branch .c tNode727 tNode47 tNode730 tNode31
def tNode732 : Tree := .branch .p tNode206 tNode33 tNode615 tNode33
def tNode733 : Tree := .branch .d tNode18 tNode32 tNode732 tNode32
def tNode734 : Tree := .branch .d tNode31 tNode47 tNode443 tNode191
def tNode735 : Tree := .branch .q tNode397 tNode78 tNode88 tNode78
def tNode736 : Tree := .branch .p tNode735 tNode33 tNode47 tNode33
def tNode737 : Tree := .branch .d tNode732 tNode441 tNode736 tNode191
def tNode738 : Tree := .branch .c tNode733 tNode734 tNode737 tNode438
def tNode739 : Tree := .branch .c tNode28 tNode28 tNode434 tNode290
def tNode740 : Tree := .branch .b tNode726 tNode731 tNode738 tNode739
def tNode741 : Tree := .branch .d tNode18 tNode191 tNode465 tNode18
def tNode742 : Tree := .branch .q tNode21 tNode281 tNode281 tNode281
def tNode743 : Tree := .branch .p tNode742 tNode346 tNode281 tNode281
def tNode744 : Tree := .branch .d tNode465 tNode281 tNode743 tNode191
def tNode745 : Tree := .branch .c tNode741 tNode47 tNode744 tNode31
def tNode746 : Tree := .branch .b tNode745 tNode346 tNode281 tNode281
def tNode747 : Tree := .branch .d tNode28 tNode32 tNode732 tNode32
def tNode748 : Tree := .branch .q tNode397 tNode78 tNode20 tNode78
def tNode749 : Tree := .branch .p tNode748 tNode33 tNode47 tNode33
def tNode750 : Tree := .branch .d tNode732 tNode441 tNode749 tNode191
def tNode751 : Tree := .branch .c tNode747 tNode734 tNode750 tNode438
def tNode752 : Tree := .branch .b tNode751 tNode290 tNode463 tNode290
def tNode753 : Tree := .branch .c tNode18 tNode18 tNode453 tNode281
def tNode754 : Tree := .branch .b tNode753 tNode281 tNode281 tNode345
def tNode755 : Tree := .branch .a tNode740 tNode746 tNode752 tNode754
def tNode756 : Tree := .branch .q tNode0 tNode17 tNode0 tNode0
def tNode757 : Tree := .branch .q tNode0 tNode176 tNode123 tNode123
def tNode758 : Tree := .branch .p tNode756 tNode757 tNode94 tNode94
def tNode759 : Tree := .branch .q tNode0 tNode362 tNode123 tNode123
def tNode760 : Tree := .branch .q tNode210 tNode45 tNode123 tNode78
def tNode761 : Tree := .branch .p tNode759 tNode760 tNode94 tNode602
def tNode762 : Tree := .branch .p tNode88 tNode192 tNode88 tNode191
def tNode763 : Tree := .branch .d tNode758 tNode761 tNode88 tNode762
def tNode764 : Tree := .branch .c tNode0 tNode763 tNode139 tNode139
def tNode765 : Tree := .branch .p tNode18 tNode321 tNode94 tNode33
def tNode766 : Tree := .branch .p tNode215 tNode553 tNode33 tNode33
def tNode767 : Tree := .branch .d tNode765 tNode766 tNode88 tNode611
def tNode768 : Tree := .branch .q tNode46 tNode397 tNode123 tNode78
def tNode769 : Tree := .branch .p tNode768 tNode615 tNode33 tNode33
def tNode770 : Tree := .branch .q tNode397 tNode28 tNode78 tNode78
def tNode771 : Tree := .branch .p tNode770 tNode47 tNode33 tNode33
def tNode772 : Tree := .branch .d tNode769 tNode771 tNode618 tNode191
def tNode773 : Tree := .branch .d tNode139 tNode620 tNode47 tNode191
def tNode774 : Tree := .branch .c tNode767 tNode772 tNode773 tNode621
def tNode775 : Tree := .branch .p tNode73 tNode290 tNode346 tNode290
def tNode776 : Tree := .branch .d tNode73 tNode775 tNode290 tNode191
def tNode777 : Tree := .branch .c tNode73 tNode776 tNode47 tNode73
def tNode778 : Tree := .branch .c tNode73 tNode625 tNode73 tNode290
def tNode779 : Tree := .branch .b tNode764 tNode774 tNode777 tNode778
def tNode780 : Tree := .branch .p tNode94 tNode553 tNode33 tNode33
def tNode781 : Tree := .branch .d tNode88 tNode780 tNode88 tNode88
def tNode782 : Tree := .branch .p tNode509 tNode47 tNode33 tNode33
def tNode783 : Tree := .branch .d tNode766 tNode782 tNode639 tNode191
def tNode784 : Tree := .branch .c tNode781 tNode783 tNode139 tNode139
def tNode785 : Tree := .branch .p tNode553 tNode281 tNode33 tNode33
def tNode786 : Tree := .branch .d tNode785 tNode191 tNode191 tNode191
def tNode787 : Tree := .branch .c tNode786 tNode47 tNode47 tNode47
def tNode788 : Tree := .branch .b tNode784 tNode787 tNode290 tNode290
def tNode789 : Tree := .branch .p tNode0 tNode281 tNode346 tNode281
def tNode790 : Tree := .branch .d tNode0 tNode789 tNode281 tNode191
def tNode791 : Tree := .branch .c tNode0 tNode790 tNode47 tNode0
def tNode792 : Tree := .branch .b tNode791 tNode281 tNode346 tNode281
def tNode793 : Tree := .branch .c tNode0 tNode647 tNode0 tNode281
def tNode794 : Tree := .branch .b tNode793 tNode281 tNode281 tNode345
def tNode795 : Tree := .branch .a tNode779 tNode788 tNode792 tNode794
def tNode796 : Tree := .branch .c tNode1 tNode2 tNode1 tNode47
def tNode797 : Tree := .branch .d tNode1 tNode346 tNode346 tNode345
def tNode798 : Tree := .branch .c tNode2 tNode2 tNode797 tNode346
def tNode799 : Tree := .branch .c tNode1 tNode797 tNode1 tNode346
def tNode800 : Tree := .branch .b tNode796 tNode798 tNode799 tNode345
def tNode801 : Tree := .branch .c tNode1 tNode2 tNode1 tNode346
def tNode802 : Tree := .branch .b tNode801 tNode345 tNode345 tNode345
def tNode803 : Tree := .branch .b tNode799 tNode345 tNode345 tNode345
def tNode804 : Tree := .branch .a tNode800 tNode802 tNode803 tNode345
def tNode805 : Tree := .branch .y tNode708 tNode755 tNode795 tNode804
def tNode806 : Tree := .branch .x tNode274 tNode473 tNode655 tNode805
def proofTree : Tree := tNode806

theorem proofTree_valid : validTree emptyPartial proofTree = true := by
  decide +kernel

end ParetoEFX296.Approx.Supplement.MaxA3b

open ParetoEFX296.Approx
open ParetoEFX296.Approx.Supplement

theorem solution :
    ¬ ∃ A : Allocation Agent Good8,
      IsAlphaEFX v1 1 A ∧ IsParetoOptimal v1 A := by
  intro ⟨A, hEFX, hPO⟩
  exact MaxA3b.validTree_sound MaxA3b.emptyPartial MaxA3b.proofTree A
    (MaxA3b.matches_empty A) MaxA3b.proofTree_valid ⟨hEFX, hPO⟩

#print axioms solution
