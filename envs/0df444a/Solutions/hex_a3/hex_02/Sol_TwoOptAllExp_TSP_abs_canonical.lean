-- Prove2me | solution 1 for TwoOptAllExp.TSP.abs_canonical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:20:15.853597+00:00
-- url     : https://prove2.me/submissions/94b29275-f553-4e1e-b2ea-a6ee43e68358

import Mathlib
import Definitions.hex_0d.hex_ec.Def_TwoOptAllExp_TSP_AbsDyn

namespace TwoOptAllExp.TSP

open Function

/-! ### Infrastructure (fork canF) -/

def canF_newVal (s : Var → ℕ) : Label → ℕ
  | .A i => 1 - s (.A i)
  | .B i => 1 - s (.B i)
  | .C0 => 1 - s .C0
  | .D _ j => j
  | .E _ j => j

def canF_applyL (s : Var → ℕ) (l : Label) : Var → ℕ := update s l.var (canF_newVal s l)

def canF_applyAll (s : Var → ℕ) (L : List Label) : Var → ℕ := L.foldl canF_applyL s

def canF_Exec (n : ℕ) : (Var → ℕ) → List Label → Prop
  | _, [] => True
  | s, l :: L => AStep n s (canF_applyL s l) ∧ LRealizes s (canF_applyL s l) l ∧
      canF_Exec n (canF_applyL s l) L

theorem canF_applyAll_append (s : Var → ℕ) (L1 L2 : List Label) :
    canF_applyAll s (L1 ++ L2) = canF_applyAll (canF_applyAll s L1) L2 := by
  simp [canF_applyAll, List.foldl_append]

theorem canF_applyAll_cons (s : Var → ℕ) (l : Label) (L : List Label) :
    canF_applyAll s (l :: L) = canF_applyAll (canF_applyL s l) L := rfl

theorem canF_applyAll_nil (s : Var → ℕ) : canF_applyAll s [] = s := rfl

theorem canF_exec_append (n : ℕ) (L1 L2 : List Label) : ∀ s,
    canF_Exec n s (L1 ++ L2) ↔ canF_Exec n s L1 ∧ canF_Exec n (canF_applyAll s L1) L2 := by
  induction L1 with
  | nil => intro s; simp [canF_Exec, canF_applyAll]
  | cons l L ih =>
    intro s
    simp only [List.cons_append, canF_Exec, ih, canF_applyAll_cons, and_assoc]

theorem canF_exec_take (n : ℕ) : ∀ (L : List Label) (s : Var → ℕ), canF_Exec n s L →
    ∀ j < L.length, AStep n (canF_applyAll s (L.take j)) (canF_applyAll s (L.take (j + 1))) ∧
      ∀ l, L[j]? = some l →
        LRealizes (canF_applyAll s (L.take j)) (canF_applyAll s (L.take (j + 1))) l := by
  intro L
  induction L with
  | nil => intro s _ j hj; simp at hj
  | cons l L ih =>
    intro s h j hj
    obtain ⟨hA, hR, hE⟩ := h
    cases j with
    | zero =>
      refine ⟨by simpa [canF_applyAll] using hA, ?_⟩
      intro l' hl'
      simp at hl'
      subst hl'
      simpa [canF_applyAll] using hR
    | succ j =>
      have := ih (canF_applyL s l) hE j (by simpa using hj)
      simpa [List.take_succ_cons, canF_applyAll_cons] using this

/-- Per-layer validity. -/
def canF_VL (s : Var → ℕ) (i : ℕ) : Prop :=
  ((s (.D i), s (.E i)) ∉ ([(0, 2), (1, 0), (1, 3), (2, 1), (2, 4)] : List (ℕ × ℕ))) ∧
    (s (.D i) = 2 → s (.A i) = 0) ∧
    (s (.E i) = 2 → (s (.B (i - 1)), s (.B i)) ≠ (1, 0)) ∧
    (s (.E i) = 3 ∨ s (.E i) = 4 → s (.B i) = 1)

def canF_near : Var → ℕ → Prop
  | .A j, i => i = j
  | .B j, i => i = j ∨ i = j + 1
  | .C0, _ => False
  | .D j, i => i = j
  | .E j, i => i = j

theorem canF_valid_update {n : ℕ} {s : Var → ℕ} (hs : ValidStates n s) (v : Var) (r : ℕ)
    (hloc : ∀ i, 1 ≤ i → i < n → canF_near v i → canF_VL (update s v r) i) :
    ValidStates n (update s v r) := by
  intro i h1 h2
  by_cases hn : canF_near v i
  · exact hloc i h1 h2 hn
  · have key : ∀ w, (w = .D i ∨ w = .E i ∨ w = .A i ∨ w = .B (i - 1) ∨ w = .B i) →
        update s v r w = s w := by
      intro w hw
      apply update_of_ne
      intro hwv
      subst hwv
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [canF_near] at hn <;> omega
    have := hs i h1 h2
    show canF_VL _ i
    unfold canF_VL
    rw [key (.D i) (by simp), key (.E i) (by simp), key (.A i) (by simp),
      key (.B (i - 1)) (by simp), key (.B i) (by simp)]
    exact this

theorem canF_isAssignment_update {n : ℕ} {s : Var → ℕ} (hs : IsAssignment n s) {v : Var} {r : ℕ}
    (hex : v.Exists n) (hr : r < v.numValues) : IsAssignment n (update s v r) := by
  intro w
  by_cases h : w = v
  · subst h; simp [hex, hr]
  · rw [update_of_ne h]; exact hs w

theorem canF_exec_one {n : ℕ} {s : Var → ℕ} {l : Label} (hs : IsAssignment n s)
    (hval : ValidStates n (update s l.var (canF_newVal s l)))
    (ht : Table5 n s l.var (s l.var) (canF_newVal s l))
    (hex : l.var.Exists n) (hr : canF_newVal s l < l.var.numValues)
    (hexc : ¬ ∃ i, l.var = .E i ∧ (s l.var, canF_newVal s l) ∈ exceptionPairs)
    (hch : l.Changes (s l.var) (canF_newVal s l))
    (hne : s l.var ≠ canF_newVal s l) :
    canF_Exec n s [l] := by
  refine ⟨⟨canF_isAssignment_update hs hex hr, hval, l.var, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
  · intro w hw; simp [canF_applyL, update_of_ne hw]
  · simpa [canF_applyL] using hne
  · simpa [canF_applyL] using hexc
  · simpa [canF_applyL] using ht
  · intro w hw; simp [canF_applyL, update_of_ne hw]
  · simpa [canF_applyL] using hch

theorem canF_exec_props {n : ℕ} {s : Var → ℕ} {L : List Label} (h : canF_Exec n s L)
    (hs : IsAssignment n s) (hv : ValidStates n s) :
    IsAssignment n (canF_applyAll s L) ∧ ValidStates n (canF_applyAll s L) := by
  induction L generalizing s with
  | nil => exact ⟨hs, hv⟩
  | cons l L ih =>
    obtain ⟨hA, _, hE⟩ := h
    exact ih hE hA.1 hA.2.1

theorem canF_prec1 : Precedes [1, 2, 0] 1 2 := by unfold Precedes; decide
theorem canF_prec2 : Precedes [1, 2, 0] 2 0 := by unfold Precedes; decide
theorem canF_prec3 : Precedes [0, 1, 2, 3, 4] 2 3 := by unfold Precedes; decide
theorem canF_prec4 : Precedes [0, 1, 2, 3, 4] 3 4 := by unfold Precedes; decide
theorem canF_prec5 : Precedes [1, 3, 4, 0, 2] 4 0 := by unfold Precedes; decide

theorem canF_exec_cons_of {n : ℕ} {s : Var → ℕ} {l : Label} {L : List Label}
    (h1 : canF_Exec n s [l]) (h2 : canF_Exec n (canF_applyL s l) L) : canF_Exec n s (l :: L) :=
  ⟨h1.1, h1.2.1, h2⟩

def canF_lay : Var → ℕ
  | .A i => i | .B i => i | .D i => i | .E i => i | .C0 => 0

def canF_JIn (n k : ℕ) (s : Var → ℕ) : Prop :=
  k = n ∨ (k < n ∧ ((s (.A k) = 1 ∧ s (.B k) = 0 ∧ s (.D k) = 0 ∧ s (.E k) = 0) ∨
    (s (.A k) = 0 ∧ s (.B k) = 1 ∧ s (.D k) = 2 ∧ s (.E k) = 2)))

def canF_KIn (n k : ℕ) (s : Var → ℕ) : Prop :=
  k < n ∧ ((s (.A k) = 1 ∧ s (.B k) = 0 ∧ s (.D k) = 1 ∧ s (.E k) = 1) ∨
    (s (.A k) = 0 ∧ s (.B k) = 1 ∧ s (.D k) = 0 ∧ s (.E k) = 4))

def canF_KStart : ℕ → (Var → ℕ) → Prop
  | 0, _ => True
  | 1, s => s (.A 0) = 1 ∧ s (.B 0) = 1 ∧ s .C0 = 1
  | j + 2, s => s (.A (j + 1)) = 0 ∧ s (.B (j + 1)) = 1 ∧ s (.D (j + 1)) = 2 ∧ s (.E (j + 1)) = 2

def canF_JFin : ℕ → (Var → ℕ) → Var → ℕ
  | 0, s => s
  | 1, s => update (update (update s (.A 0) 1) (.B 0) 1) .C0 1
  | j + 2, s =>
    update (update (update (update s (.A (j + 1)) 1) (.B (j + 1)) 1) (.D (j + 1)) 1) (.E (j + 1)) 2

def canF_KFin : ℕ → (Var → ℕ) → Var → ℕ
  | 0, s => s
  | 1, s => update (update (update s (.A 0) 0) (.B 0) 0) .C0 0
  | j + 2, s =>
    update (update (update (update s (.A (j + 1)) 0) (.B (j + 1)) 0) (.D (j + 1)) 0) (.E (j + 1)) 0

def canF_JP (n k : ℕ) : Prop := ∀ s : Var → ℕ, IsAssignment n s → ValidStates n s →
  (∀ v, canF_lay v < k → s v = 0) → canF_JIn n k s →
  canF_Exec n s (P k) ∧ canF_applyAll s (P k) = canF_JFin k s

def canF_KP (n k : ℕ) : Prop := ∀ s : Var → ℕ, IsAssignment n s → ValidStates n s →
  (∀ v, canF_lay v + 1 < k → s v = 0) → canF_KStart k s → canF_KIn n k s →
  canF_Exec n s (Q k) ∧ canF_applyAll s (Q k) = canF_KFin k s

theorem canF_VL_updB (s : Var → ℕ) (j r : ℕ) (h : canF_VL s (j + 1))
    (h3 : s (.E (j + 1)) = 2 → (r, s (.B (j + 1))) ≠ (1, 0)) :
    canF_VL (update s (.B j) r) (j + 1) := by
  have e1 : update s (.B j) r (.D (j + 1)) = s (.D (j + 1)) := update_of_ne (by simp) _ _
  have e2 : update s (.B j) r (.E (j + 1)) = s (.E (j + 1)) := update_of_ne (by simp) _ _
  have e3 : update s (.B j) r (.A (j + 1)) = s (.A (j + 1)) := update_of_ne (by simp) _ _
  have e4 : update s (.B j) r (.B (j + 1)) = s (.B (j + 1)) := update_of_ne (by simp) _ _
  have e5 : update s (.B j) r (.B (j + 1 - 1)) = r := by simp
  unfold canF_VL at *
  rw [e1, e2, e3, e4, e5]
  exact ⟨h.1, h.2.1, h3, h.2.2.2⟩

/-! ### Generic single moves -/

theorem canF_stepA {n : ℕ} (i : ℕ) (hi : i < n) {t : Var → ℕ} (hs : IsAssignment n t)
    (hv : ValidStates n t) (hr : t (.A i) ≤ 1) (hval : t (.D i) = 2 → 1 - t (.A i) = 0)
    (ht : Table5 n t (.A i) (t (.A i)) (1 - t (.A i))) : canF_Exec n t [.A i] := by
  refine canF_exec_one hs ?_ ht ?_ ?_ ?_ ?_ ?_
  · apply canF_valid_update hv; intro i' h1 h2 hnear
    simp only [canF_near, Label.var] at hnear; subst hnear
    have := hv i' h1 h2
    unfold canF_VL
    simp only [Label.var, update_apply, reduceCtorEq, if_false, if_true, ite_true, ite_false, Var.A.injEq] at this ⊢
    simp only [canF_newVal]
    exact ⟨this.1, hval, this.2.2.1, this.2.2.2⟩
  · exact hi
  · show 1 - t (.A i) < 2; omega
  · simp [Label.var]
  · show t (.A i) ≠ 1 - t (.A i); omega
  · show t (.A i) ≠ 1 - t (.A i); omega

theorem canF_stepC {n : ℕ} {t : Var → ℕ} (hs : IsAssignment n t)
    (hv : ValidStates n t) (hr : t .C0 ≤ 1)
    (ht : Table5 n t .C0 (t .C0) (1 - t .C0)) : canF_Exec n t [.C0] := by
  refine canF_exec_one hs ?_ ht ?_ ?_ ?_ ?_ ?_
  · apply canF_valid_update hv; intro i' h1 h2 hnear
    simp [canF_near, Label.var] at hnear
  · trivial
  · show 1 - t .C0 < 2; omega
  · simp [Label.var]
  · show t .C0 ≠ 1 - t .C0; omega
  · show t .C0 ≠ 1 - t .C0; omega

theorem canF_stepD {n : ℕ} (i j : ℕ) (hi1 : 1 ≤ i) (hi : i < n) (hj : j < 3) {t : Var → ℕ}
    (hs : IsAssignment n t) (hv : ValidStates n t) (hr : t (.D i) = (j + 2) % 3)
    (hval1 : (j, t (.E i)) ∉ ([(0, 2), (1, 0), (1, 3), (2, 1), (2, 4)] : List (ℕ × ℕ)))
    (hval2 : j = 2 → t (.A i) = 0)
    (ht : Table5 n t (.D i) (t (.D i)) j) : canF_Exec n t [.D i j] := by
  refine canF_exec_one hs ?_ ht ?_ ?_ ?_ ?_ ?_
  · apply canF_valid_update hv; intro i' h1 h2 hnear
    simp only [canF_near, Label.var] at hnear; subst hnear
    have := hv i' h1 h2
    unfold canF_VL
    simp only [Label.var, update_apply, reduceCtorEq, if_false, if_true, ite_true, ite_false] at this ⊢
    simp only [canF_newVal]
    exact ⟨hval1, hval2, this.2.2.1, this.2.2.2⟩
  · exact ⟨hi1, hi⟩
  · show j < 3; exact hj
  · simp [Label.var]
  · show t (.D i) = (j + 2) % 3 ∧ j = j; exact ⟨hr, rfl⟩
  · show t (.D i) ≠ j; omega

theorem canF_stepE {n : ℕ} (i j : ℕ) (hi1 : 1 ≤ i) (hi : i < n) (hj : j < 5) {t : Var → ℕ}
    (hs : IsAssignment n t) (hv : ValidStates n t) (hr : t (.E i) = (j + 4) % 5)
    (hval1 : (t (.D i), j) ∉ ([(0, 2), (1, 0), (1, 3), (2, 1), (2, 4)] : List (ℕ × ℕ)))
    (hval2 : j = 2 → (t (.B (i - 1)), t (.B i)) ≠ (1, 0))
    (hval3 : j = 3 ∨ j = 4 → t (.B i) = 1)
    (hexc : (t (.E i), j) ∉ exceptionPairs)
    (ht : Table5 n t (.E i) (t (.E i)) j) : canF_Exec n t [.E i j] := by
  refine canF_exec_one hs ?_ ht ?_ ?_ ?_ ?_ ?_
  · apply canF_valid_update hv; intro i' h1 h2 hnear
    simp only [canF_near, Label.var] at hnear; subst hnear
    have := hv i' h1 h2
    unfold canF_VL
    simp only [Label.var, update_apply, reduceCtorEq, if_false, if_true, ite_true, ite_false] at this ⊢
    simp only [canF_newVal]
    exact ⟨hval1, this.2.1, hval2, hval3⟩
  · exact ⟨hi1, hi⟩
  · show j < 5; exact hj
  · rintro ⟨i', hi', hm⟩
    simp only [Label.var, Var.E.injEq] at hi'
    subst hi'
    exact hexc hm
  · show t (.E i) = (j + 4) % 5 ∧ j = j; exact ⟨hr, rfl⟩
  · show t (.E i) ≠ j; omega

theorem canF_stepB {n : ℕ} (i : ℕ) (hi : i < n) {t : Var → ℕ}
    (hs : IsAssignment n t) (hv : ValidStates n t) (hr : t (.B i) ≤ 1)
    (hval1 : 1 ≤ i → t (.E i) = 2 → (t (.B (i - 1)), 1 - t (.B i)) ≠ (1, 0))
    (hval2 : 1 ≤ i → t (.E i) = 3 ∨ t (.E i) = 4 → 1 - t (.B i) = 1)
    (hval3 : i + 1 < n → t (.E (i + 1)) = 2 → (1 - t (.B i), t (.B (i + 1))) ≠ (1, 0))
    (ht : Table5 n t (.B i) (t (.B i)) (1 - t (.B i))) : canF_Exec n t [.B i] := by
  refine canF_exec_one hs ?_ ht ?_ ?_ ?_ ?_ ?_
  · apply canF_valid_update hv; intro i' h1 h2 hnear
    simp only [canF_near, Label.var] at hnear
    rcases hnear with rfl | rfl
    · have := hv i' h1 h2
      unfold canF_VL
      have hne : (Var.B (i' - 1)) ≠ Var.B i' := by simp; omega
      simp only [Label.var, update_apply, reduceCtorEq, if_false, if_true, ite_true, ite_false, hne] at this ⊢
      simp only [canF_newVal]
      exact ⟨this.1, this.2.1, hval1 h1, hval2 h1⟩
    · exact canF_VL_updB _ i _ (hv _ h1 h2) (hval3 h2)
  · exact hi
  · show 1 - t (.B i) < 2; omega
  · simp [Label.var]
  · show t (.B i) ≠ 1 - t (.B i); omega
  · show t (.B i) ≠ 1 - t (.B i); omega

theorem canF_J1 (n : ℕ) (hn : 1 ≤ n) : canF_JP n 1 := by
  intro s hs hv hz hin
  have hA : s (.A 0) = 0 := hz _ (by simp [canF_lay])
  have hB : s (.B 0) = 0 := hz _ (by simp [canF_lay])
  have hC : s .C0 = 0 := hz _ (by simp [canF_lay])
  have hP : P 1 = [.A 0, .C0, .B 0] := rfl
  rw [hP]
  have e1 : canF_Exec n s [.A 0] := by
    refine canF_exec_one hs ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply canF_valid_update hv; intro i hi1 hi2 hnear
      simp [canF_near, Label.var] at hnear; omega
    · rcases hin with h | ⟨h, ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩⟩
      · simp [Label.var, canF_newVal, hA, Table5]; omega
      · simp [Label.var, canF_newVal, hA, Table5, h1, h3]; omega
      · simp [Label.var, canF_newVal, hA, Table5, h1, h3]; omega
    all_goals (simp [Label.var, canF_newVal, Var.Exists, Var.numValues, hA, Label.Changes,
      exceptionPairs]; try omega)
  obtain ⟨hs1, hv1⟩ := canF_exec_props e1 hs hv
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs1 hv1
  have e2 : canF_Exec n (canF_applyL s (.A 0)) [.C0] := by
    refine canF_exec_one hs1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply canF_valid_update hv1; intro i hi1 hi2 hnear
      simp [canF_near, Label.var] at hnear
    all_goals (simp [canF_applyL, Label.var, canF_newVal, Var.Exists, Var.numValues, hA, hC,
      Label.Changes, exceptionPairs, Table5, update_apply]; try omega)
  obtain ⟨hs2, hv2⟩ := canF_exec_props e2 hs1 hv1
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs2 hv2
  have e3 : canF_Exec n (canF_applyL (canF_applyL s (.A 0)) .C0) [.B 0] := by
    refine canF_exec_one hs2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply canF_valid_update hv2; intro i hi1 hi2 hnear
      simp [canF_near, Label.var] at hnear
      rcases hnear with rfl | rfl
      · omega
      refine canF_VL_updB _ 0 _ (hv2 1 (le_refl _) hi2) ?_
      rcases hin with h | ⟨h, ⟨-, -, -, h4⟩ | ⟨-, h2, -, -⟩⟩
      · omega
      · simp [canF_applyL, Label.var, canF_newVal, update_apply, h4]
      · simp [canF_applyL, Label.var, canF_newVal, update_apply, h2]
    all_goals (simp [canF_applyL, Label.var, canF_newVal, Var.Exists, Var.numValues, hA, hB, hC,
      Label.Changes, exceptionPairs, Table5, update_apply]; try omega)
  refine ⟨canF_exec_cons_of e1 (canF_exec_cons_of e2 e3), ?_⟩
  funext v
  cases v <;> simp [canF_applyAll, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply,
    hA, hB, hC]

theorem canF_K1 (n : ℕ) (hn : 1 ≤ n) : canF_KP n 1 := by
  intro s hs hv _ hst hin
  obtain ⟨hA, hB, hC⟩ := hst
  have hP : Q 1 = [.A 0, .C0, .B 0] := rfl
  rw [hP]
  have e1 : canF_Exec n s [.A 0] := by
    refine canF_exec_one hs ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply canF_valid_update hv; intro i hi1 hi2 hnear
      simp [canF_near, Label.var] at hnear; omega
    · rcases hin with ⟨h, ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩⟩
      · simp [Label.var, canF_newVal, hA, Table5, h1, h3]; omega
      · simp [Label.var, canF_newVal, hA, Table5, h1, h3]; omega
    all_goals (simp [Label.var, canF_newVal, Var.Exists, Var.numValues, hA, Label.Changes,
      exceptionPairs]; try omega)
  obtain ⟨hs1, hv1⟩ := canF_exec_props e1 hs hv
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs1 hv1
  have e2 : canF_Exec n (canF_applyL s (.A 0)) [.C0] := by
    refine canF_exec_one hs1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply canF_valid_update hv1; intro i hi1 hi2 hnear
      simp [canF_near, Label.var] at hnear
    all_goals (simp [canF_applyL, Label.var, canF_newVal, Var.Exists, Var.numValues, hA, hC,
      Label.Changes, exceptionPairs, Table5, update_apply]; try omega)
  obtain ⟨hs2, hv2⟩ := canF_exec_props e2 hs1 hv1
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs2 hv2
  have e3 : canF_Exec n (canF_applyL (canF_applyL s (.A 0)) .C0) [.B 0] := by
    refine canF_exec_one hs2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply canF_valid_update hv2; intro i hi1 hi2 hnear
      simp [canF_near, Label.var] at hnear
      rcases hnear with rfl | rfl
      · omega
      refine canF_VL_updB _ 0 _ (hv2 1 (le_refl _) hi2) ?_
      simp [canF_applyL, Label.var, canF_newVal, update_apply, hB]
    all_goals (simp [canF_applyL, Label.var, canF_newVal, Var.Exists, Var.numValues, hA, hB, hC,
      Label.Changes, exceptionPairs, Table5, update_apply]; try omega)
  refine ⟨canF_exec_cons_of e1 (canF_exec_cons_of e2 e3), ?_⟩
  funext v
  cases v <;> simp [canF_applyAll, canF_applyL, canF_KFin, Label.var, canF_newVal, update_apply,
    hA, hB, hC]

end TwoOptAllExp.TSP

namespace TwoOptAllExp.TSP
open Function

theorem canF_P2 : P 2 = .A 1 :: (P 1 ++ (.E 1 1 :: .D 1 1 :: (Q 1 ++ [.E 1 2, .B 1]))) := rfl
theorem canF_Q2 : Q 2 = P 1 ++ (.E 1 3 :: .D 1 0 :: .E 1 4 :: (Q 1 ++ [.E 1 0, .B 1])) := rfl

theorem canF_J2 (n : ℕ) (hn : 2 ≤ n) (ihJ : canF_JP n 1) (ihK : canF_KP n 1) : canF_JP n 2 := by
  intro s hs hv hz hin
  have z : ∀ v, canF_lay v < 2 → s v = 0 := hz
  have hA0 : s (.A 0) = 0 := z _ (by simp [canF_lay])
  have hB0 : s (.B 0) = 0 := z _ (by simp [canF_lay])
  have hC0 : s .C0 = 0 := z _ (by simp [canF_lay])
  have hA1 : s (.A 1) = 0 := z _ (by simp [canF_lay])
  have hB1 : s (.B 1) = 0 := z _ (by simp [canF_lay])
  have hD1 : s (.D 1) = 0 := z _ (by simp [canF_lay])
  have hE1 : s (.E 1) = 0 := z _ (by simp [canF_lay])
  -- step A1
  have e1 : canF_Exec n s [.A 1] := by
    refine canF_stepA 1 (by omega) hs hv (by omega) (by simp [hD1]) ?_
    rcases hin with h | ⟨h, ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩⟩
    · simp [hA1, Table5]; omega
    · simp [hA1, Table5, h1, h3]; omega
    · simp [hA1, Table5, h1, h3]; omega
  obtain ⟨hs1, hv1⟩ := canF_exec_props e1 hs hv
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs1 hv1
  obtain ⟨x1, y1⟩ := ihJ (canF_applyL s (.A 1)) hs1 hv1
    (by intro v hv'; cases v <;> simp_all [canF_lay, canF_applyL, Label.var, update_apply])
    (Or.inr ⟨by omega, Or.inl ⟨by simp [canF_applyL, Label.var, canF_newVal, hA1],
      by simp [canF_applyL, Label.var, hB1], by simp [canF_applyL, Label.var, hD1],
      by simp [canF_applyL, Label.var, hE1]⟩⟩)
  obtain ⟨hs2, hv2⟩ := canF_exec_props x1 hs1 hv1
  rw [y1] at hs2 hv2
  -- E1 1
  have e3 : canF_Exec n (canF_JFin 1 (canF_applyL s (.A 1))) [.E 1 1] := by
    refine canF_stepE 1 1 le_rfl (by omega) (by omega) hs2 hv2 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5, exceptionPairs,
        hA1, hB1, hD1, hE1]
  obtain ⟨hs3, hv3⟩ := canF_exec_props e3 hs2 hv2
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs3 hv3
  have e4 : canF_Exec n (canF_applyL (canF_JFin 1 (canF_applyL s (.A 1))) (.E 1 1)) [.D 1 1] := by
    refine canF_stepD 1 1 le_rfl (by omega) (by omega) hs3 hv3 ?_ ?_ ?_ ?_ <;>
      simp [canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5, exceptionPairs,
        hA1, hB1, hD1, hE1]
  obtain ⟨hs4, hv4⟩ := canF_exec_props e4 hs3 hv3
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs4 hv4
  obtain ⟨x2, y2⟩ := ihK _ hs4 hv4 (by intro v hv'; simp [canF_lay] at hv')
    (by simp [canF_KStart, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply])
    ⟨by omega, Or.inl (by simp [canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, hB1,
      hA1])⟩
  obtain ⟨hs5, hv5⟩ := canF_exec_props x2 hs4 hv4
  rw [y2] at hs5 hv5
  have e6 : canF_Exec n (canF_KFin 1 (canF_applyL (canF_applyL (canF_JFin 1 (canF_applyL s (.A 1)))
      (.E 1 1)) (.D 1 1))) [.E 1 2] := by
    refine canF_stepE 1 2 le_rfl (by omega) (by omega) hs5 hv5 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply, Table5,
        exceptionPairs, canF_prec1, hA1, hB1, hD1, hE1]
  obtain ⟨hs6, hv6⟩ := canF_exec_props e6 hs5 hv5
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs6 hv6
  have e7 : canF_Exec n (canF_applyL (canF_KFin 1 (canF_applyL (canF_applyL (canF_JFin 1
      (canF_applyL s (.A 1))) (.E 1 1)) (.D 1 1))) (.E 1 2)) [.B 1] := by
    have h3 : 1 + 1 < n → s (.E (1 + 1)) = 2 → (1 - 0, s (.B (1 + 1))) ≠ (1, 0) := by
      rcases hin with h | ⟨h, ⟨-, -, -, h4⟩ | ⟨-, h2, -, -⟩⟩
      · intro h'; omega
      · simp [h4]
      · simp [h2]
    refine canF_stepB 1 (by omega) hs6 hv6 ?_ ?_ ?_ ?_ ?_
    rotate_left 3
    · simpa [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply, hB1] using h3
    all_goals simp [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply,
      Table5, hA1, hB1, hD1, hE1]
  refine ⟨?_, ?_⟩
  · rw [canF_P2]
    refine canF_exec_cons_of e1 ((canF_exec_append _ _ _ _).2 ⟨x1, ?_⟩)
    rw [y1]
    refine canF_exec_cons_of e3 (canF_exec_cons_of e4 ((canF_exec_append _ _ _ _).2 ⟨x2, ?_⟩))
    rw [y2]
    exact canF_exec_cons_of e6 e7
  · rw [canF_P2, canF_applyAll_cons, canF_applyAll_append, y1, canF_applyAll_cons,
      canF_applyAll_cons, canF_applyAll_append, y2, canF_applyAll_cons, canF_applyAll_cons,
      canF_applyAll_nil]
    funext v
    cases v <;> simp [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply,
      hA0, hB0, hC0, hA1, hB1, hD1, hE1] <;> split_ifs <;> simp_all

theorem canF_K2 (n : ℕ) (hn : 2 ≤ n) (ihJ : canF_JP n 1) (ihK : canF_KP n 1) : canF_KP n 2 := by
  intro s hs hv hz hst hin
  have z : ∀ v, canF_lay v + 1 < 2 → s v = 0 := hz
  have hA0 : s (.A 0) = 0 := z _ (by simp [canF_lay])
  have hB0 : s (.B 0) = 0 := z _ (by simp [canF_lay])
  have hC0 : s .C0 = 0 := z _ (by simp [canF_lay])
  obtain ⟨hA1, hB1, hD1, hE1⟩ := hst
  obtain ⟨hn2, hin⟩ := hin
  obtain ⟨x1, y1⟩ := ihJ s hs hv
    (by intro v hv'; cases v <;> simp_all [canF_lay])
    (Or.inr ⟨by omega, Or.inr ⟨hA1, hB1, hD1, hE1⟩⟩)
  obtain ⟨hs1, hv1⟩ := canF_exec_props x1 hs hv
  rw [y1] at hs1 hv1
  have e2 : canF_Exec n (canF_JFin 1 s) [.E 1 3] := by
    refine canF_stepE 1 3 le_rfl (by omega) (by omega) hs1 hv1 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [canF_JFin, update_apply, Table5, exceptionPairs, canF_prec3, hA1, hB1, hD1, hE1]
  obtain ⟨hs2, hv2⟩ := canF_exec_props e2 hs1 hv1
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs2 hv2
  have e3 : canF_Exec n (canF_applyL (canF_JFin 1 s) (.E 1 3)) [.D 1 0] := by
    refine canF_stepD 1 0 le_rfl (by omega) (by omega) hs2 hv2 ?_ ?_ ?_ ?_ <;>
      simp [canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5, canF_prec2,
        hA1, hB1, hD1, hE1]
  obtain ⟨hs3, hv3⟩ := canF_exec_props e3 hs2 hv2
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs3 hv3
  have e4 : canF_Exec n (canF_applyL (canF_applyL (canF_JFin 1 s) (.E 1 3)) (.D 1 0)) [.E 1 4] := by
    refine canF_stepE 1 4 le_rfl (by omega) (by omega) hs3 hv3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5, exceptionPairs,
        canF_prec4, hA1, hB1, hD1, hE1]
  obtain ⟨hs4, hv4⟩ := canF_exec_props e4 hs3 hv3
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs4 hv4
  obtain ⟨x2, y2⟩ := ihK _ hs4 hv4 (by intro v hv'; simp [canF_lay] at hv')
    (by simp [canF_KStart, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply])
    ⟨by omega, Or.inr (by simp [canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply,
      hB1, hA1])⟩
  obtain ⟨hs5, hv5⟩ := canF_exec_props x2 hs4 hv4
  rw [y2] at hs5 hv5
  have e6 : canF_Exec n (canF_KFin 1 (canF_applyL (canF_applyL (canF_applyL (canF_JFin 1 s)
      (.E 1 3)) (.D 1 0)) (.E 1 4))) [.E 1 0] := by
    refine canF_stepE 1 0 le_rfl (by omega) (by omega) hs5 hv5 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply, Table5,
        exceptionPairs, canF_prec5, hA1, hB1, hD1, hE1]
  obtain ⟨hs6, hv6⟩ := canF_exec_props e6 hs5 hv5
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs6 hv6
  have e7 : canF_Exec n (canF_applyL (canF_KFin 1 (canF_applyL (canF_applyL (canF_applyL
      (canF_JFin 1 s) (.E 1 3)) (.D 1 0)) (.E 1 4))) (.E 1 0)) [.B 1] := by
    have h3 : 1 + 1 < n → s (.E (1 + 1)) = 2 → (1 - 1, s (.B (1 + 1))) ≠ (1, 0) := by
      intro _ _; simp
    refine canF_stepB 1 (by omega) hs6 hv6 ?_ ?_ ?_ ?_ ?_
    rotate_left 3
    · simpa [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply, hB1]
        using h3
    all_goals simp [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply,
      Table5, hA1, hB1, hD1, hE1]
  refine ⟨?_, ?_⟩
  · rw [canF_Q2]
    refine (canF_exec_append _ _ _ _).2 ⟨x1, ?_⟩
    rw [y1]
    refine canF_exec_cons_of e2 (canF_exec_cons_of e3 (canF_exec_cons_of e4
      ((canF_exec_append _ _ _ _).2 ⟨x2, ?_⟩)))
    rw [y2]
    exact canF_exec_cons_of e6 e7
  · rw [canF_Q2, canF_applyAll_append, y1, canF_applyAll_cons, canF_applyAll_cons,
      canF_applyAll_cons, canF_applyAll_append, y2, canF_applyAll_cons, canF_applyAll_cons,
      canF_applyAll_nil]
    funext v
    cases v <;> simp [canF_applyL, canF_JFin, canF_KFin, Label.var, canF_newVal, update_apply,
      hA0, hB0, hC0, hA1, hB1, hD1, hE1] <;> split_ifs <;> simp_all

theorem canF_P3 (j : ℕ) : P (j + 3) = .A (j + 2) :: (P (j + 2) ++ (.E (j + 2) 1 :: .D (j + 2) 1 ::
    .A (j + 1) :: .D (j + 1) 2 :: (Q (j + 2) ++ [.E (j + 2) 2, .B (j + 2)]))) := by
  simp [P, Q, traversals]

theorem canF_Q3 (j : ℕ) : Q (j + 3) = P (j + 2) ++ (.E (j + 2) 3 :: .D (j + 2) 0 :: .A (j + 1) ::
    .D (j + 1) 2 :: .E (j + 2) 4 :: (Q (j + 2) ++ [.E (j + 2) 0, .B (j + 2)])) := by
  simp [P, Q, traversals]

theorem canF_J3 (n j : ℕ) (hn : j + 3 ≤ n) (ihJ : canF_JP n (j + 2)) (ihK : canF_KP n (j + 2)) :
    canF_JP n (j + 3) := by
  intro s hs hv hz hin
  have hA1 : s (.A (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hB1 : s (.B (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hD1 : s (.D (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hE1 : s (.E (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hA2 : s (.A (j + 2)) = 0 := hz _ (by simp [canF_lay])
  have hB2 : s (.B (j + 2)) = 0 := hz _ (by simp [canF_lay])
  have hD2 : s (.D (j + 2)) = 0 := hz _ (by simp [canF_lay])
  have hE2 : s (.E (j + 2)) = 0 := hz _ (by simp [canF_lay])
  -- step A (j+2)
  have e1 : canF_Exec n s [.A (j + 2)] := by
    refine canF_stepA (j + 2) (by omega) hs hv (by omega) (by simp [hD2]) ?_
    rcases hin with h | ⟨h, ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩⟩
    · simp [hA2, Table5]; omega
    · simp [hA2, Table5, h1, h3]; omega
    · simp [hA2, Table5, h1, h3]; omega
  obtain ⟨hs1, hv1⟩ := canF_exec_props e1 hs hv
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs1 hv1
  set t1 := canF_applyL s (.A (j + 2)) with ht1
  obtain ⟨x1, y1⟩ := ihJ t1 hs1 hv1
    (by
      intro v hv'
      have hne : v ≠ .A (j + 2) := by rintro rfl; simp [canF_lay] at hv'
      show update s (.A (j + 2)) _ v = 0
      rw [update_of_ne hne]; exact hz v (by omega))
    (Or.inr ⟨by omega, Or.inl ⟨by simp [t1, canF_applyL, Label.var, canF_newVal, hA2],
      by simp [t1, canF_applyL, Label.var, hB2], by simp [t1, canF_applyL, Label.var, hD2],
      by simp [t1, canF_applyL, Label.var, hE2]⟩⟩)
  obtain ⟨hs2, hv2⟩ := canF_exec_props x1 hs1 hv1
  rw [y1] at hs2 hv2
  set t2 := canF_JFin (j + 2) t1 with ht2
  have e3 : canF_Exec n t2 [.E (j + 2) 1] := by
    refine canF_stepE (j + 2) 1 (by omega) (by omega) (by omega) hs2 hv2 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5,
        exceptionPairs, hA2, hB2, hD2, hE2]
  obtain ⟨hs3, hv3⟩ := canF_exec_props e3 hs2 hv2
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs3 hv3
  set t3 := canF_applyL t2 (.E (j + 2) 1) with ht3
  have e4 : canF_Exec n t3 [.D (j + 2) 1] := by
    refine canF_stepD (j + 2) 1 (by omega) (by omega) (by omega) hs3 hv3 ?_ ?_ ?_ ?_ <;>
      simp [t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5,
        hA2, hB2, hD2, hE2]
  obtain ⟨hs4, hv4⟩ := canF_exec_props e4 hs3 hv3
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs4 hv4
  set t4 := canF_applyL t3 (.D (j + 2) 1) with ht4
  have e5 : canF_Exec n t4 [.A (j + 1)] := by
    refine canF_stepA (j + 1) (by omega) hs4 hv4 ?_ ?_ ?_ <;>
      simp [t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5,
        hA2, hB2, hD2, hE2] <;> omega
  obtain ⟨hs5, hv5⟩ := canF_exec_props e5 hs4 hv4
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs5 hv5
  set t5 := canF_applyL t4 (.A (j + 1)) with ht5
  have e6 : canF_Exec n t5 [.D (j + 1) 2] := by
    refine canF_stepD (j + 1) 2 (by omega) (by omega) (by omega) hs5 hv5 ?_ ?_ ?_ ?_ <;>
      simp [t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply,
        Table5, canF_prec1, hA2, hB2, hD2, hE2]
  obtain ⟨hs6, hv6⟩ := canF_exec_props e6 hs5 hv5
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs6 hv6
  set t6 := canF_applyL t5 (.D (j + 1) 2) with ht6
  obtain ⟨x2, y2⟩ := ihK t6 hs6 hv6
    (by
      intro v hv'
      cases v <;> simp only [canF_lay] at hv' <;>
        simp [t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal,
          update_apply] <;> (try split_ifs) <;> (try intro _) <;> (try omega) <;>
        (apply hz; simp only [canF_lay]; omega))
    (by simp [canF_KStart, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal,
      update_apply])
    ⟨by omega, Or.inl (by simp [t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var,
      canF_newVal, update_apply, hA2, hB2])⟩
  obtain ⟨hs7, hv7⟩ := canF_exec_props x2 hs6 hv6
  rw [y2] at hs7 hv7
  set t7 := canF_KFin (j + 2) t6 with ht7
  have e8 : canF_Exec n t7 [.E (j + 2) 2] := by
    refine canF_stepE (j + 2) 2 (by omega) (by omega) (by omega) hs7 hv7 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
        canF_newVal, update_apply, Table5, exceptionPairs, canF_prec1, hA2, hB2, hD2, hE2]
  obtain ⟨hs8, hv8⟩ := canF_exec_props e8 hs7 hv7
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs8 hv8
  set t8 := canF_applyL t7 (.E (j + 2) 2) with ht8
  have e9 : canF_Exec n t8 [.B (j + 2)] := by
    have h3 : j + 2 + 1 < n → s (.E (j + 2 + 1)) = 2 → (1 - 0, s (.B (j + 2 + 1))) ≠ (1, 0) := by
      rcases hin with h | ⟨h, ⟨-, -, -, h4⟩ | ⟨-, h2, -, -⟩⟩
      · intro h'; omega
      · simp [h4]
      · simp [h2]
    refine canF_stepB (j + 2) (by omega) hs8 hv8 ?_ ?_ ?_ ?_ ?_
    rotate_left 3
    · simpa [t8, t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
        canF_newVal, update_apply, hB2] using h3
    all_goals simp [t8, t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
      canF_newVal, update_apply, Table5, hA2, hB2, hD2, hE2]
  refine ⟨?_, ?_⟩
  · rw [canF_P3]
    refine canF_exec_cons_of e1 ((canF_exec_append _ _ _ _).2 ⟨x1, ?_⟩)
    rw [y1]
    refine canF_exec_cons_of e3 (canF_exec_cons_of e4 (canF_exec_cons_of e5 (canF_exec_cons_of e6
      ((canF_exec_append _ _ _ _).2 ⟨x2, ?_⟩))))
    rw [y2]
    exact canF_exec_cons_of e8 e9
  · rw [canF_P3, canF_applyAll_cons, canF_applyAll_append, y1, canF_applyAll_cons,
      canF_applyAll_cons, canF_applyAll_cons, canF_applyAll_cons, canF_applyAll_append, y2,
      canF_applyAll_cons, canF_applyAll_cons, canF_applyAll_nil]
    funext v
    cases v <;> simp [t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
      canF_newVal, update_apply, hA2, hB2, hD2, hE2, hA1, hB1, hD1, hE1] <;> split_ifs <;> simp_all

theorem canF_K3 (n j : ℕ) (hn : j + 3 ≤ n) (ihJ : canF_JP n (j + 2)) (ihK : canF_KP n (j + 2)) :
    canF_KP n (j + 3) := by
  intro s hs hv hz hst hin
  have hA1 : s (.A (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hB1 : s (.B (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hD1 : s (.D (j + 1)) = 0 := hz _ (by simp [canF_lay])
  have hE1 : s (.E (j + 1)) = 0 := hz _ (by simp [canF_lay])
  obtain ⟨hA2, hB2, hD2, hE2⟩ := hst
  obtain ⟨hn3, hin⟩ := hin
  obtain ⟨x1, y1⟩ := ihJ s hs hv (by intro v hv'; exact hz v (by omega))
    (Or.inr ⟨by omega, Or.inr ⟨hA2, hB2, hD2, hE2⟩⟩)
  obtain ⟨hs1, hv1⟩ := canF_exec_props x1 hs hv
  rw [y1] at hs1 hv1
  set t1 := canF_JFin (j + 2) s with ht1
  have e2 : canF_Exec n t1 [.E (j + 2) 3] := by
    refine canF_stepE (j + 2) 3 (by omega) (by omega) (by omega) hs1 hv1 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [t1, canF_JFin, update_apply, Table5, exceptionPairs, canF_prec3, hA2, hB2, hD2, hE2]
  obtain ⟨hs2, hv2⟩ := canF_exec_props e2 hs1 hv1
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs2 hv2
  set t2 := canF_applyL t1 (.E (j + 2) 3) with ht2
  have e3 : canF_Exec n t2 [.D (j + 2) 0] := by
    refine canF_stepD (j + 2) 0 (by omega) (by omega) (by omega) hs2 hv2 ?_ ?_ ?_ ?_ <;>
      simp [t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5,
        canF_prec2, hA2, hB2, hD2, hE2]
  obtain ⟨hs3, hv3⟩ := canF_exec_props e3 hs2 hv2
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs3 hv3
  set t3 := canF_applyL t2 (.D (j + 2) 0) with ht3
  have e4 : canF_Exec n t3 [.A (j + 1)] := by
    refine canF_stepA (j + 1) (by omega) hs3 hv3 ?_ ?_ ?_ <;>
      simp [t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply, Table5,
        hA2, hB2, hD2, hE2] <;> omega
  obtain ⟨hs4, hv4⟩ := canF_exec_props e4 hs3 hv3
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs4 hv4
  set t4 := canF_applyL t3 (.A (j + 1)) with ht4
  have e5 : canF_Exec n t4 [.D (j + 1) 2] := by
    refine canF_stepD (j + 1) 2 (by omega) (by omega) (by omega) hs4 hv4 ?_ ?_ ?_ ?_ <;>
      simp [t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply,
        Table5, canF_prec1, hA2, hB2, hD2, hE2]
  obtain ⟨hs5, hv5⟩ := canF_exec_props e5 hs4 hv4
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs5 hv5
  set t5 := canF_applyL t4 (.D (j + 1) 2) with ht5
  have e6 : canF_Exec n t5 [.E (j + 2) 4] := by
    refine canF_stepE (j + 2) 4 (by omega) (by omega) (by omega) hs5 hv5 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal, update_apply,
        Table5, exceptionPairs, canF_prec4, hA2, hB2, hD2, hE2]
  obtain ⟨hs6, hv6⟩ := canF_exec_props e6 hs5 hv5
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs6 hv6
  set t6 := canF_applyL t5 (.E (j + 2) 4) with ht6
  obtain ⟨x2, y2⟩ := ihK t6 hs6 hv6
    (by
      intro v hv'
      cases v <;> simp only [canF_lay] at hv' <;>
        simp [t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal,
          update_apply] <;> (try split_ifs) <;> (try intro _) <;> (try omega) <;>
        (apply hz; simp only [canF_lay]; omega))
    (by simp [canF_KStart, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var, canF_newVal,
      update_apply])
    ⟨by omega, Or.inr (by simp [t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, Label.var,
      canF_newVal, update_apply, hA2, hB2])⟩
  obtain ⟨hs7, hv7⟩ := canF_exec_props x2 hs6 hv6
  rw [y2] at hs7 hv7
  set t7 := canF_KFin (j + 2) t6 with ht7
  have e8 : canF_Exec n t7 [.E (j + 2) 0] := by
    refine canF_stepE (j + 2) 0 (by omega) (by omega) (by omega) hs7 hv7 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
        canF_newVal, update_apply, Table5, exceptionPairs, canF_prec5, hA2, hB2, hD2, hE2]
  obtain ⟨hs8, hv8⟩ := canF_exec_props e8 hs7 hv7
  simp only [canF_applyAll_cons, canF_applyAll_nil] at hs8 hv8
  set t8 := canF_applyL t7 (.E (j + 2) 0) with ht8
  have e9 : canF_Exec n t8 [.B (j + 2)] := by
    have h3 : j + 2 + 1 < n → s (.E (j + 2 + 1)) = 2 → (1 - 1, s (.B (j + 2 + 1))) ≠ (1, 0) := by
      intro _ _; simp
    refine canF_stepB (j + 2) (by omega) hs8 hv8 ?_ ?_ ?_ ?_ ?_
    rotate_left 3
    · simpa [t8, t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
        canF_newVal, update_apply, hB2] using h3
    all_goals simp [t8, t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
      canF_newVal, update_apply, Table5, hA2, hB2, hD2, hE2]
  refine ⟨?_, ?_⟩
  · rw [canF_Q3]
    refine (canF_exec_append _ _ _ _).2 ⟨x1, ?_⟩
    rw [y1]
    refine canF_exec_cons_of e2 (canF_exec_cons_of e3 (canF_exec_cons_of e4 (canF_exec_cons_of e5
      (canF_exec_cons_of e6 ((canF_exec_append _ _ _ _).2 ⟨x2, ?_⟩)))))
    rw [y2]
    exact canF_exec_cons_of e8 e9
  · rw [canF_Q3, canF_applyAll_append, y1, canF_applyAll_cons,
      canF_applyAll_cons, canF_applyAll_cons, canF_applyAll_cons, canF_applyAll_cons,
      canF_applyAll_append, y2, canF_applyAll_cons, canF_applyAll_cons, canF_applyAll_nil]
    funext v
    cases v <;> simp [t7, t6, t5, t4, t3, t2, t1, canF_applyL, canF_JFin, canF_KFin, Label.var,
      canF_newVal, update_apply, hA2, hB2, hD2, hE2, hA1, hB1, hD1, hE1] <;> split_ifs <;> simp_all

theorem canF_JK (n : ℕ) : ∀ k, 1 ≤ k → k ≤ n → canF_JP n k ∧ canF_KP n k := by
  intro k hk hkn
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | j
    · exact ⟨canF_J1 n hkn, canF_K1 n hkn⟩
    · have h1 := ih (by omega) (by omega)
      exact ⟨canF_J2 n hkn h1.1 h1.2, canF_K2 n hkn h1.1 h1.2⟩
    · have h1 := ih (by omega) (by omega)
      exact ⟨canF_J3 n j hkn h1.1 h1.2, canF_K3 n j hkn h1.1 h1.2⟩

theorem canF_noPrec1 (r : ℕ) : ¬ Precedes [1, 2, 0] 0 r := by
  intro h; unfold Precedes at h; simp [List.sublist_cons_iff] at h

theorem canF_noPrec2 (r : ℕ) : ¬ Precedes [1, 3, 4, 0, 2] 2 r := by
  intro h; unfold Precedes at h; simp [List.sublist_cons_iff] at h

theorem canF_zero_assign (n : ℕ) : IsAssignment n zeroS := by
  intro v; cases v <;> simp [zeroS, Var.numValues]

theorem canF_zero_valid (n : ℕ) : ValidStates n zeroS := by
  intro i _ _; simp [zeroS]

theorem canF_dead (n : ℕ) (hn : 1 ≤ n) : ∀ s', ¬ AStep n (canF_JFin n zeroS) s' := by
  rintro s' ⟨hA, -, v, -, hne, -, ht⟩
  have hex : v.Exists n := by
    by_contra h
    have h0 := (hA v).2 h
    rw [h0] at hne
    apply hne
    rcases n with _ | _ | m
    · omega
    · cases v <;> simp_all [canF_JFin, zeroS, update_apply, Var.Exists]
    · cases v <;> simp_all [canF_JFin, zeroS, update_apply, Var.Exists] <;> omega
  have hr := (hA v).1 hex
  clear hA hne
  rcases n with _ | _ | m
  · omega
  · cases v <;> simp_all [canF_JFin, zeroS, update_apply, Var.Exists, Table5] <;> omega
  · cases v with
    | A i =>
      simp only [Var.Exists] at hex
      by_cases hi : i = m + 1
      · subst hi; simp [canF_JFin, zeroS, update_apply, Table5] at ht
      · simp [canF_JFin, zeroS, update_apply, Table5, hi] at ht
        split_ifs at ht <;> simp_all <;> omega
    | B i =>
      simp only [Var.Exists] at hex
      by_cases hi : i = m + 1
      · subst hi; simp [canF_JFin, zeroS, update_apply, Table5] at ht
      · simp [canF_JFin, zeroS, update_apply, Table5, hi] at ht
        try (split_ifs at ht <;> simp_all)
    | C0 => simp [canF_JFin, zeroS, update_apply, Table5] at ht
    | D i =>
      simp only [Var.Exists] at hex
      by_cases hi : i = m + 1
      · subst hi; simp [canF_JFin, zeroS, update_apply, Table5] at ht
      · simp [canF_JFin, zeroS, update_apply, Table5, hi, canF_noPrec1] at ht
    | E i =>
      simp only [Var.Exists] at hex
      by_cases hi : i = m + 1
      · subst hi; simp [canF_JFin, zeroS, update_apply, Table5, canF_noPrec2] at ht
      · have hi' : i - 1 ≠ m + 1 := by omega
        simp [canF_JFin, zeroS, update_apply, Table5, hi, hi', canF_noPrec1] at ht

/-- The canonical sequence `P_n` is an abstract improving sequence from the
all-zero assignment, realizing the labels of `P_n`, and it ends in a state without improving
change. -/
theorem abs_canonical (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℕ → Var → ℕ, f 0 = zeroS ∧
      (∀ j < (P n).length, AStep n (f j) (f (j + 1)) ∧
        ∀ l, (P n)[j]? = some l → LRealizes (f j) (f (j + 1)) l) ∧
      ∀ s', ¬ AStep n (f (P n).length) s' := by
  obtain ⟨hE, hF⟩ := (canF_JK n n hn le_rfl).1 zeroS (canF_zero_assign n) (canF_zero_valid n)
    (fun _ _ => rfl) (Or.inl rfl)
  refine ⟨fun j => canF_applyAll zeroS ((P n).take j), rfl, ?_, ?_⟩
  · intro j hj
    exact canF_exec_take n (P n) zeroS hE j hj
  · simp only [List.take_length]
    rw [hF]
    exact canF_dead n hn

theorem canF_len (j : ℕ) : (P (j + 2)).length = 9 * 2 ^ (j + 1) - 7 ∧
    (Q (j + 2)).length = 9 * 2 ^ (j + 1) - 7 := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    rw [show j + 1 + 2 = j + 3 by omega, canF_P3, canF_Q3]
    simp only [List.length_cons, List.length_append, ih.1, ih.2, List.length_nil]
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    constructor <;> omega

/-- The length of `P_n`. -/
theorem length_P (n : ℕ) (hn : 1 ≤ n) :
    (n = 1 → (P n).length = 3) ∧ (2 ≤ n → (P n).length = 9 * 2 ^ (n - 1) - 7) := by
  refine ⟨fun h => by subst h; rfl, fun h => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [(canF_len j).1]
  congr 2

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℕ → Var → ℕ, f 0 = zeroS ∧
      (∀ j < (P n).length, AStep n (f j) (f (j + 1)) ∧
        ∀ l, (P n)[j]? = some l → LRealizes (f j) (f (j + 1)) l) ∧
      ∀ s', ¬ AStep n (f (P n).length) s' := by
  apply TwoOptAllExp.TSP.abs_canonical <;> assumption
