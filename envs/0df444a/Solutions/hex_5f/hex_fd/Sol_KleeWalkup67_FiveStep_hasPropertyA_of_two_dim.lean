-- Prove2me | solution 1 for KleeWalkup67.FiveStep.hasPropertyA_of_two_dim
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:21:02.870727+00:00
-- url     : https://prove2.me/submissions/d5924f80-9431-4f3c-93b7-db4cf7a9b399

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_83.hex_1e.Thm_KleeWalkup67_FiveStep_facetsOfFace_Hpoly_eq
import Theorems.hex_69.hex_dc.Thm_KleeWalkup67_FiveStep_surroundedBy_Hpoly_eq
import Theorems.hex_ef.hex_e5.Thm_KleeWalkup67_FiveStep_faceOf_singleton_injective
import Theorems.hex_cb.hex_16.Thm_KleeWalkup67_FiveStep_encard_facetsOfFace
import Theorems.hex_6c.hex_99.Thm_KleeWalkup67_FiveStep_ncard_vertices_eq
import Theorems.hex_5e.hex_95.Thm_KleeWalkup67_FiveStep_adj_iff_common_tight
import Theorems.hex_b4.hex_b9.Thm_KleeWalkup67_FiveStep_tightSet_injOn_vertices
import Theorems.hex_4d.hex_bc.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_faceOf_row
import Theorems.hex_e5.hex_76.Thm_KleeWalkup67_FiveStep_extremePoints_faceOf_subset
import Theorems.hex_85.hex_da.Thm_Hirsch_face_connected

open scoped RealInnerProductSpace
open scoped BigOperators

namespace PairLemma

variable {n : ℕ}

/-- Two distinct pairs of rows are adjacent when they share a row. -/
def PAdj (S S' : Finset (Fin n)) : Prop := S ≠ S' ∧ (S ∩ S').Nonempty

/-- A sequence is a walk of length `k` inside the adjacency graph of pairs, staying
in the family `P`. -/
def IsWalk (P : Finset (Finset (Fin n))) (k : ℕ) (w : ℕ → Finset (Fin n)) : Prop :=
  (∀ i ≤ k, w i ∈ P) ∧ ∀ i < k, w i = w (i + 1) ∨ PAdj (w i) (w (i + 1))

def PWalk (P : Finset (Finset (Fin n))) (k : ℕ) (S S' : Finset (Fin n)) : Prop :=
  ∃ w : ℕ → Finset (Fin n), w 0 = S ∧ w k = S' ∧ IsWalk P k w

lemma IsWalk.tail {P : Finset (Finset (Fin n))} {k i : ℕ} {w : ℕ → Finset (Fin n)}
    (h : IsWalk P k w) (hi : i ≤ k) :
    IsWalk P (k - i) (fun t => w (min (t + i) k)) := by
  constructor
  · intro t ht
    exact h.1 _ (min_le_right _ _)
  · intro t ht
    have hlt : t + i < k := by omega
    have h1 : min (t + i) k = t + i := min_eq_left (by omega)
    have h2 : min (t + 1 + i) k = t + 1 + i := min_eq_left (by omega)
    simp only [h1, h2]
    have := h.2 (t + i) hlt
    rwa [show t + i + 1 = t + 1 + i by omega] at this

lemma IsWalk.snoc {P : Finset (Finset (Fin n))} {k : ℕ} {w : ℕ → Finset (Fin n)}
    (h : IsWalk P k w) (hk : w k ∈ P) :
    IsWalk P (k + 1) (fun t => if t ≤ k then w t else w k) := by
  constructor
  · intro t ht
    by_cases htk : t ≤ k
    · simp only [if_pos htk]
      exact h.1 t htk
    · simp only [if_neg htk]
      exact hk
  · intro t ht
    rcases lt_or_eq_of_le (show t ≤ k by omega) with hlt | heq
    · have h2 : t + 1 ≤ k := by omega
      simp only [if_pos hlt.le, if_pos h2]
      exact h.2 t hlt
    · subst heq
      simp only [if_pos le_rfl, if_neg (by omega : ¬ t + 1 ≤ t)]
      simp

/-- Cutting a loop out of a walk. -/
lemma IsWalk.cut_loop {P : Finset (Finset (Fin n))} {k i j : ℕ} {w : ℕ → Finset (Fin n)}
    (h : IsWalk P k w) (hij : i < j) (hj : j ≤ k) (heq : w i = w j) :
    IsWalk P (k - (j - i)) (fun t => if t ≤ i then w t else w (t + (j - i))) := by
  constructor
  · intro t ht
    by_cases hti : t ≤ i
    · simp only [if_pos hti]
      exact h.1 t (by omega)
    · simp only [if_neg hti]
      exact h.1 _ (by omega)
  · intro t ht
    have hlt : t < k - (j - i) := ht
    by_cases hti : t < i
    · have h1 : t ≤ i := hti.le
      have h2 : t + 1 ≤ i := by omega
      simp only [if_pos h1, if_pos h2]
      exact h.2 t (by omega)
    · rcases eq_or_lt_of_le (not_lt.mp hti) with heq2 | hgt
      · have h1 : t ≤ i := le_of_eq heq2.symm
        have h2 : ¬ (t + 1 ≤ i) := by omega
        simp only [if_pos h1, if_neg h2]
        have hjk : j < k := by omega
        have hjstep := h.2 j hjk
        have hidx : t + 1 + (j - i) = j + 1 := by omega
        rw [hidx]
        rcases hjstep with hj1 | hj1
        · left
          rw [← heq2, heq]
          exact hj1
        · right
          rw [← heq2, heq]
          exact hj1
      · have h1 : ¬ (t ≤ i) := by omega
        have h2 : ¬ (t + 1 ≤ i) := by omega
        simp only [if_neg h1, if_neg h2]
        have := h.2 (t + (j - i)) (by omega)
        rw [show t + (j - i) + 1 = t + 1 + (j - i) by omega] at this
        exact this

lemma PWalk.succ {P : Finset (Finset (Fin n))} {k : ℕ} {S S' : Finset (Fin n)}
    (h : PWalk P k S S') : PWalk P (k + 1) S S' := by
  obtain ⟨w, h0, hk, hwalk⟩ := h
  refine ⟨fun t => if t ≤ k then w t else w k, ?_, ?_, ?_⟩
  · simpa using h0
  · show (if k + 1 ≤ k then w (k + 1) else w k) = S'
    rw [if_neg (by omega)]
    exact hk
  · exact hwalk.snoc (hwalk.1 k le_rfl)

lemma PWalk.pad {P : Finset (Finset (Fin n))} {k : ℕ} {S S' : Finset (Fin n)}
    (h : PWalk P k S S') : ∀ m, k ≤ m → PWalk P m S S' := by
  intro m hm
  induction m with
  | zero => have : k = 0 := by omega
            rw [← this]; exact h
  | succ m ih =>
      rcases eq_or_lt_of_le hm with heq | hlt
      · rw [← heq]; exact h
      · exact PWalk.succ (ih (by omega))

lemma IsWalk.prefix {P : Finset (Finset (Fin n))} {k : ℕ} {w : ℕ → Finset (Fin n)}
    (h : IsWalk P k w) {i : ℕ} (hi : i ≤ k) : IsWalk P i w :=
  ⟨fun t ht => h.1 t (le_trans ht hi), fun t ht => h.2 t (lt_of_lt_of_le ht hi)⟩

lemma PWalk.cut_loop {P : Finset (Finset (Fin n))} {L : ℕ} {S S' : Finset (Fin n)}
    {w : ℕ → Finset (Fin n)} (hw0 : w 0 = S) (hwL : w L = S') (hwalk : IsWalk P L w)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L) (heq : w i = w j) :
    PWalk P (L - (j - i)) S S' := by
  refine ⟨fun t => if t ≤ i then w t else w (t + (j - i)), ?_, ?_, hwalk.cut_loop hij hj heq⟩
  · have h0i : (0 : ℕ) ≤ i := by omega
    simp only [if_pos h0i]
    exact hw0
  · show (if L - (j - i) ≤ i then w (L - (j - i)) else w (L - (j - i) + (j - i))) = S'
    by_cases hcase : L - (j - i) ≤ i
    · have hjL : j = L := by omega
      have hidx : L - (j - i) = i := by omega
      rw [if_pos hcase, hidx, heq, hjL, hwL]
    · have hidx : L - (j - i) + (j - i) = L := by omega
      rw [if_neg hcase, hidx, hwL]

theorem pair_coloring_lemma {n : ℕ} (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (P : Finset (Finset (Fin n)))
    (hP2 : ∀ S ∈ P, S.card = 2)
    (hrow : ∀ i : Fin n, (P.filter (fun S => i ∈ S)).card = 2)
    (hcard : P.card = n)
    (X Y : Finset (Fin n)) (hcover : ∀ i, i ∈ X ∨ i ∈ Y) (hdisj : Disjoint X Y)
    (hX3 : X.card ≤ 3) (hY3 : Y.card ≤ 3)
    (hconn : ∀ S ∈ P, ∀ S' ∈ P, ∃ k, PWalk P k S S')
    (hU : ∃ S ∈ P, S ⊆ X) (hW : ∃ S' ∈ P, S' ⊆ Y) :
    ∃ S ∈ P, S ⊆ X ∧ ∃ S' ∈ P, S' ⊆ Y ∧ PWalk P 2 S S' := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨S0, hS0P, hS0X⟩ := hU
  obtain ⟨S1, hS1P, hS1Y⟩ := hW
  obtain ⟨k0, hk0⟩ := hconn S0 hS0P S1 hS1P
  have hex : ∃ L : ℕ, ∃ S ∈ P, S ⊆ X ∧ ∃ S' ∈ P, S' ⊆ Y ∧ PWalk P L S S' :=
    ⟨k0, S0, hS0P, hS0X, S1, hS1P, hS1Y, hk0⟩
  let L := Nat.find hex
  have hLspec : ∃ S ∈ P, S ⊆ X ∧ ∃ S' ∈ P, S' ⊆ Y ∧ PWalk P L S S' := Nat.find_spec hex
  have hLmin : ∀ m < L, ¬ ∃ S ∈ P, S ⊆ X ∧ ∃ S' ∈ P, S' ⊆ Y ∧ PWalk P m S S' :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨S, hSP, hSX, S', hS'P, hS'Y, w, hw0, hwL, hwalk⟩ := hLspec
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hle : L ≤ 2 := by omega
    have hp : PWalk P 2 S S' := PWalk.pad ⟨w, hw0, hwL, hwalk⟩ 2 hle
    exact hno S hSP hSX S' hS'P hS'Y hp
  -- distinct vertices along a shortest walk
  have hdist : ∀ i j, i ≤ L → j ≤ L → w i = w j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hLmin _ (by omega) ⟨S, hSP, hSX, S', hS'P, hS'Y,
        PWalk.cut_loop hw0 hwL hwalk hlt hj heq⟩
    · exact hLmin _ (by omega) ⟨S, hSP, hSX, S', hS'P, hS'Y,
        PWalk.cut_loop hw0 hwL hwalk hlt hi heq.symm⟩
  have hne_step : ∀ k, 1 ≤ k → k ≤ L → w (k - 1) ≠ w k := by
    intro k hk1 hkL heq
    have hij : k - 1 < k := by omega
    exact hLmin _ (by omega) ⟨S, hSP, hSX, S', hS'P, hS'Y,
      PWalk.cut_loop hw0 hwL hwalk hij hkL heq⟩
  have hstep_adj : ∀ k, 1 ≤ k → k ≤ L → PAdj (w (k - 1)) (w k) := by
    intro k hk1 hkL
    have hstep := hwalk.2 (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hstep
    rcases hstep with heq | hadj
    · exact absurd heq (hne_step k hk1 hkL)
    · exact hadj
  have hr_exists : ∀ k, 1 ≤ k → k ≤ L → ∃ x : Fin n, x ∈ w (k - 1) ∩ w k :=
    fun k hk1 hkL => (hstep_adj k hk1 hkL).2
  let r : ℕ → Fin n := fun k =>
    if hk : 1 ≤ k ∧ k ≤ L then Classical.choose (hr_exists k hk.1 hk.2) else ⟨0, by omega⟩
  have hr_mem : ∀ k, ∀ (hk1 : 1 ≤ k) (hkL : k ≤ L), r k ∈ w (k - 1) ∩ w k := by
    intro k hk1 hkL
    have hk : 1 ≤ k ∧ k ≤ L := ⟨hk1, hkL⟩
    simp only [r]
    rw [dif_pos hk]
    exact Classical.choose_spec (hr_exists k hk.1 hk.2)

  -- any two distinct vertices containing a row are all of them
  have hpair_unique : ∀ (x : Fin n) (A B C : Finset (Fin n)), A ∈ P → B ∈ P → C ∈ P →
      x ∈ A → x ∈ B → x ∈ C → A ≠ B → C = A ∨ C = B := by
    intro x A B C hA hB hC hxA hxB hxC hAB
    have h1 : (P.filter (fun S => x ∈ S)).card = 2 := hrow x
    have hA' : A ∈ P.filter (fun S => x ∈ S) := Finset.mem_filter.mpr ⟨hA, hxA⟩
    have hB' : B ∈ P.filter (fun S => x ∈ S) := Finset.mem_filter.mpr ⟨hB, hxB⟩
    have hC' : C ∈ P.filter (fun S => x ∈ S) := Finset.mem_filter.mpr ⟨hC, hxC⟩
    have hsub : ({A, B} : Finset (Finset (Fin n))) ⊆ P.filter (fun S => x ∈ S) := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact hA'
      · exact hB'
    have hcard2 : ({A, B} : Finset (Finset (Fin n))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB]), Finset.card_singleton]
    have heq : ({A, B} : Finset (Finset (Fin n))) = P.filter (fun S => x ∈ S) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h1, hcard2])
    rw [← heq] at hC'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
    exact hC'
  -- the shared rows along a shortest walk are pairwise distinct
  have hr_dist_lt : ∀ i j, 1 ≤ i → i < j → j ≤ L → r i ≠ r j := by
    intro i j hi1 hij hjL heq
    set x : Fin n := r i with hx
    have hxi : x ∈ w (i - 1) ∩ w i := hr_mem i hi1 (by omega)
    have hxj : x ∈ w (j - 1) ∩ w j := by
      rw [heq]; exact hr_mem j (by omega) hjL
    have hmemi : x ∈ w (i - 1) := (Finset.mem_inter.mp hxi).1
    have hmi : x ∈ w i := (Finset.mem_inter.mp hxi).2
    have hmemj : x ∈ w (j - 1) := (Finset.mem_inter.mp hxj).1
    have hmj : x ∈ w j := (Finset.mem_inter.mp hxj).2
    have hne_ij : w (i - 1) ≠ w i := hne_step i hi1 (by omega)
    have hP1 : w (i - 1) ∈ P := hwalk.1 (i - 1) (by omega)
    have hP2' : w i ∈ P := hwalk.1 i (by omega)
    have hP3 : w (j - 1) ∈ P := hwalk.1 (j - 1) (by omega)
    have hP4 : w j ∈ P := hwalk.1 j (by omega)
    rcases hpair_unique x (w (i - 1)) (w i) (w (j - 1)) hP1 hP2' hP3 hmemi hmi hmemj hne_ij with h1 | h1
    · have := hdist (j - 1) (i - 1) (by omega) (by omega) h1
      omega
    · have hji : j = i + 1 := by
        have := hdist (j - 1) i (by omega) (by omega) h1
        omega
      rcases hpair_unique x (w (i - 1)) (w i) (w j) hP1 hP2' hP4 hmemi hmi hmj hne_ij with h2 | h2
      · have := hdist j (i - 1) (by omega) (by omega) h2
        omega
      · have := hdist j i (by omega) (by omega) h2
        omega
  -- interior vertices of a shortest walk are not surrounded
  have hnotU : ∀ k, 0 < k → k < L → ¬ (w k ⊆ X) := by
    intro k hk0 hk hsub
    have hq' : ∃ S ∈ P, S ⊆ X ∧ ∃ S' ∈ P, S' ⊆ Y ∧ PWalk P (L - k) S S' := by
      refine ⟨w k, hwalk.1 k (by omega), hsub, S', hS'P, hS'Y, ?_⟩
      refine ⟨fun t => w (min (t + k) L), ?_, ?_, hwalk.tail (by omega)⟩
      · have : min (0 + k) L = k := by
          rw [zero_add]
          exact Nat.min_eq_left (by omega)
        simp only [this, hw0]
      · have hidx : L - k + k = L := by omega
        have : min (L - k + k) L = L := by rw [hidx, min_self]
        simp only [this, hwL]
    exact hLmin (L - k) (by omega) hq'
  have hnotW : ∀ k, 0 < k → k < L → ¬ (w k ⊆ Y) := by
    intro k hk0 hk hsub
    have hq' : ∃ S ∈ P, S ⊆ X ∧ ∃ S' ∈ P, S' ⊆ Y ∧ PWalk P k S S' :=
      ⟨S, hSP, hSX, w k, hwalk.1 k (by omega), hsub,
        ⟨w, hw0, rfl, hwalk.prefix (by omega)⟩⟩
    exact hLmin k (by omega) hq'
  -- the shared rows alternate between the two classes
  have halt : ∀ k, 1 ≤ k → k ≤ L → (Odd k → r k ∈ X) ∧ (Even k → r k ∈ Y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkL
      constructor
      · intro hodd
        rcases eq_or_lt_of_le hk1 with hk | hk
        · subst hk
          have h := hr_mem 1 le_rfl hkL
          have h0 : r 1 ∈ w 0 := (Finset.mem_inter.mp h).1
          rw [hw0] at h0
          exact hSX h0
        · have hk'1 : 1 ≤ k - 1 := by omega
          have hprev := ih (k - 1) (by omega) hk'1 (by omega)
          have heven : Even (k - 1) := by
            obtain ⟨m, hm⟩ := hodd
            exact ⟨m, by omega⟩
          have hpmem : r (k - 1) ∈ Y := hprev.2 heven
          have hne : r (k - 1) ≠ r k := by
            intro h
            exact hr_dist_lt (k - 1) k hk'1 (by omega) hkL h
          have hwk : w (k - 1) ∈ P := hwalk.1 (k - 1) (by omega)
          have hm1 : r (k - 1) ∈ w (k - 1) := (Finset.mem_inter.mp (hr_mem (k - 1) hk'1 (by omega))).2
          have hm2 : r k ∈ w (k - 1) := (Finset.mem_inter.mp (hr_mem k hk1 hkL)).1
          have hweq : w (k - 1) = {r (k - 1), r k} := by
            have hsub : ({r (k - 1), r k} : Finset (Fin n)) ⊆ w (k - 1) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hm1
              · exact hm2
            have hcard2 : ({r (k - 1), r k} : Finset (Fin n)).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
            have := Finset.eq_of_subset_of_card_le hsub (by rw [hP2 _ hwk, hcard2])
            exact this.symm
          have hnot : ¬ (w (k - 1) ⊆ Y) := hnotW (k - 1) (by omega) (by omega)
          by_contra hnotX
          have hmemY : r k ∈ Y := by
            rcases hcover (r k) with h | h
            · exact absurd h hnotX
            · exact h
          refine hnot ?_
          rw [hweq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpmem
          · exact hmemY
      · intro heven
        rcases eq_or_lt_of_le hk1 with hk | hk
        · subst hk
          obtain ⟨m, hm⟩ := heven
          omega
        · have hk'1 : 1 ≤ k - 1 := by omega
          have hprev := ih (k - 1) (by omega) hk'1 (by omega)
          have hodd : Odd (k - 1) := by
            obtain ⟨m, hm⟩ := heven
            exact ⟨m - 1, by omega⟩
          have hpmem : r (k - 1) ∈ X := hprev.1 hodd
          have hne : r (k - 1) ≠ r k := by
            intro h
            exact hr_dist_lt (k - 1) k hk'1 (by omega) hkL h
          have hwk : w (k - 1) ∈ P := hwalk.1 (k - 1) (by omega)
          have hm1 : r (k - 1) ∈ w (k - 1) := (Finset.mem_inter.mp (hr_mem (k - 1) hk'1 (by omega))).2
          have hm2 : r k ∈ w (k - 1) := (Finset.mem_inter.mp (hr_mem k hk1 hkL)).1
          have hweq : w (k - 1) = {r (k - 1), r k} := by
            have hsub : ({r (k - 1), r k} : Finset (Fin n)) ⊆ w (k - 1) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hm1
              · exact hm2
            have hcard2 : ({r (k - 1), r k} : Finset (Fin n)).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
            have := Finset.eq_of_subset_of_card_le hsub (by rw [hP2 _ hwk, hcard2])
            exact this.symm
          have hnot : ¬ (w (k - 1) ⊆ X) := hnotU (k - 1) (by omega) (by omega)
          by_contra hnotY
          have hmemX : r k ∈ X := (hcover (r k)).resolve_right hnotY
          refine hnot ?_
          rw [hweq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpmem
          · exact hmemX

  -- L is even and the X-budget forces L = 4
  have hrow_three : ∀ (x : Fin n) (S1 S2 S3 : Finset (Fin n)), S1 ∈ P → S2 ∈ P → S3 ∈ P →
      x ∈ S1 → x ∈ S2 → x ∈ S3 → S1 ≠ S2 → S1 ≠ S3 → S2 ≠ S3 → False := by
    intro x S1 S2 S3 h1 h2 h3 hx1 hx2 hx3 h12 h13 h23
    have hcard := hrow x
    have hle : ({S1, S2, S3} : Finset (Finset (Fin n))).card ≤ (P.filter (fun S => x ∈ S)).card := by
      refine Finset.card_le_card ?_
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1, hx1⟩
      · exact Finset.mem_filter.mpr ⟨h2, hx2⟩
      · exact Finset.mem_filter.mpr ⟨h3, hx3⟩
    have h3card : ({S1, S2, S3} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    omega
  have hr_not_mem : ∀ k j, 1 ≤ k → k ≤ L → j ≤ L → j ≠ k - 1 → j ≠ k → r k ∉ w j := by
    intro k j hk1 hkL hjL hj1 hj2 hmem
    have hk : w (k - 1) ∈ P := hwalk.1 (k - 1) (by omega)
    have hk' : w k ∈ P := hwalk.1 k (by omega)
    have hj : w j ∈ P := hwalk.1 j hjL
    have h1 : r k ∈ w (k - 1) := (Finset.mem_inter.mp (hr_mem k hk1 hkL)).1
    have h2 : r k ∈ w k := (Finset.mem_inter.mp (hr_mem k hk1 hkL)).2
    exact hrow_three (r k) (w (k - 1)) (w k) (w j) hk hk' hj h1 h2 hmem
      (hne_step k hk1 hkL)
      (fun h => hj1 (hdist (k - 1) j (by omega) hjL h).symm)
      (fun h => hj2 (hdist k j (by omega) hjL h).symm)
  have hevenL : Even L := by
    rcases Nat.even_or_odd L with hev | hodd
    · exact hev
    · exfalso
      have hLX : r L ∈ X := (halt L (by omega) le_rfl).1 hodd
      have hLY : r L ∈ Y := by
        have hm := hr_mem L (by omega) le_rfl
        have hmem : r L ∈ w L := (Finset.mem_inter.mp hm).2
        rw [hwL] at hmem
        exact hS'Y hmem
      exact Finset.disjoint_left.mp hdisj hLX hLY
  obtain ⟨t, ht⟩ := hevenL
  have hw0card : (w 0).card = 2 := hP2 _ (hwalk.1 0 (by omega))
  have hr1mem : r 1 ∈ w 0 := (Finset.mem_inter.mp (hr_mem 1 le_rfl (by omega))).1
  obtain ⟨e0, he0mem, he0ne⟩ := Finset.exists_mem_ne (by omega : 1 < (w 0).card) (r 1)
  have he0X : e0 ∈ X := hSX (by rwa [hw0] at he0mem)
  have hBcard : ((Finset.Icc 1 L).filter (fun k => Odd k)).card = t := by
    have hset : (Finset.Icc 1 L).filter (fun k => Odd k) =
        (Finset.range t).image (fun m => 2 * m + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hkL⟩, m, hm⟩
        refine ⟨m, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨by omega, by omega⟩, m, by omega⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h => by omega)]
    simp
  have he0_notin : e0 ∉ ((Finset.Icc 1 L).filter (fun k => Odd k)).image r := by
    intro h
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at h
    obtain ⟨k, ⟨⟨hk1, hkL⟩, _⟩, hrk⟩ := h
    rcases eq_or_lt_of_le hk1 with hk1' | hk1'
    · apply he0ne
      rw [← hrk, hk1']
    · have hmem0 : r k ∈ w 0 := by rw [hrk]; exact he0mem
      exact hr_not_mem k 0 (by omega) (by omega) (by omega) (by omega) (by omega) hmem0
  have hCcard : (insert e0 (((Finset.Icc 1 L).filter (fun k => Odd k)).image r)).card = t + 1 := by
    rw [Finset.card_insert_of_notMem he0_notin]
    have himg : (((Finset.Icc 1 L).filter (fun k => Odd k)).image r).card =
        ((Finset.Icc 1 L).filter (fun k => Odd k)).card := by
      refine Finset.card_image_of_injOn ?_
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (hr_dist_lt a b ha.1.1 h (by omega))
      · exact h
      · exact absurd hab.symm (hr_dist_lt b a hb.1.1 h (by omega))
    rw [himg, hBcard]
  have hCsub : insert e0 (((Finset.Icc 1 L).filter (fun k => Odd k)).image r) ⊆ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with rfl | ⟨k, ⟨⟨hk1, hkL⟩, hodd⟩, rfl⟩
    · exact he0X
    · exact (halt k hk1 hkL).1 hodd
  have hle : t + 1 ≤ X.card := by
    rw [← hCcard]
    exact Finset.card_le_card hCsub
  have ht2 : t = 2 := by omega
  have hL4 : L = 4 := by omega
  have hXcard3 : X.card = 3 := by omega
  -- structure of the four steps
  have hweq : ∀ k, 1 ≤ k → k < L → w k = {r k, r (k + 1)} := by
    intro k hk1 hkL
    have hkP : w k ∈ P := hwalk.1 k (by omega)
    have hm1 : r k ∈ w k := (Finset.mem_inter.mp (hr_mem k hk1 (by omega))).2
    have hm2 : r (k + 1) ∈ w k := (Finset.mem_inter.mp (hr_mem (k + 1) (by omega) (by omega))).1
    have hne : r k ≠ r (k + 1) := hr_dist_lt k (k + 1) hk1 (by omega) (by omega)
    have hsub : ({r k, r (k + 1)} : Finset (Fin n)) ⊆ w k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm1
      · exact hm2
    have hcard2 : ({r k, r (k + 1)} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hP2 _ hkP, hcard2])).symm
  have hw0eq : w 0 = {r 1, e0} := by
    have hsub : ({r 1, e0} : Finset (Fin n)) ⊆ w 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr1mem
      · exact he0mem
    have hcard2 : ({r 1, e0} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [he0ne.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hw0card, hcard2])).symm
  -- the other row of w 4
  have hw4card : (w 4).card = 2 := hP2 _ (hwalk.1 4 (by omega))
  have hr4mem : r 4 ∈ w 4 := (Finset.mem_inter.mp (hr_mem 4 (by omega) (by omega))).2
  obtain ⟨e4, he4mem, he4ne⟩ := Finset.exists_mem_ne (by omega : 1 < (w 4).card) (r 4)
  have he4Y : e4 ∈ Y := by
    have h : e4 ∈ S' := by rw [← hwL, hL4]; exact he4mem
    exact hS'Y h
  have hw4eq : w 4 = {r 4, e4} := by
    have hsub : ({r 4, e4} : Finset (Fin n)) ⊆ w 4 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr4mem
      · exact he4mem
    have hcard2 : ({r 4, e4} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [he4ne.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hw4card, hcard2])).symm
  have he0_ne_e4 : e0 ≠ e4 := by
    intro h
    exact Finset.disjoint_left.mp hdisj he0X (h ▸ he4Y)
  -- e0 does not lie in w 1, w 2, w 3
  have he0_not_w1 : e0 ∉ w 1 := by
    rw [hweq 1 (by omega) (by omega)]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact he0ne h
    · exact hr_not_mem 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he0mem)
  have he0_not_w2 : e0 ∉ w 2 := by
    rw [hweq 2 (by omega) (by omega)]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact hr_not_mem 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he0mem)
    · exact hr_not_mem 3 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he0mem)
  have he0_not_w3 : e0 ∉ w 3 := by
    rw [hweq 3 (by omega) (by omega)]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact hr_not_mem 3 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he0mem)
    · exact hr_not_mem 4 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he0mem)
  have he0_not_w4 : e0 ∉ w 4 := by
    rw [hw4eq]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact hr_not_mem 4 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he0mem)
    · exact he0_ne_e4 h
  -- the Y-budget
  have hr2Y : r 2 ∈ Y := (halt 2 (by omega) (by omega)).2 ⟨1, by omega⟩
  have hr4Y : r 4 ∈ Y := (halt 4 (by omega) (by omega)).2 ⟨2, by omega⟩
  have he4_ne_r2 : e4 ≠ r 2 := by
    intro h
    have := hr_not_mem 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← h]; exact he4mem)
    exact this
  have hYcard3 : Y.card = 3 := by
    have hsub : ({e4, r 2, r 4} : Finset (Fin n)) ⊆ Y := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact he4Y
      · exact hr2Y
      · exact hr4Y
    have hcard3 : ({e4, r 2, r 4} : Finset (Fin n)).card = 3 := by
      have h24 : r 2 ≠ r 4 := hr_dist_lt 2 4 (by omega) (by omega) (by omega)
      have h42 : r 4 ≠ r 2 := fun h => h24 h.symm
      rw [Finset.card_insert_of_notMem (by simp [he4_ne_r2, he4ne]),
          Finset.card_insert_of_notMem (by simp [h24]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega
  have hn6 : n = 6 := by
    have hunion : X ∪ Y = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      exact hcover i
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
    omega
  -- the unique remaining vertex
  have hP5sub : ({w 0, w 1, w 2, w 3, w 4} : Finset (Finset (Fin n))) ⊆ P := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact hwalk.1 0 (by omega)
    · exact hwalk.1 1 (by omega)
    · exact hwalk.1 2 (by omega)
    · exact hwalk.1 3 (by omega)
    · exact hwalk.1 4 (by omega)
  have hP5card : ({w 0, w 1, w 2, w 3, w 4} : Finset (Finset (Fin n))).card = 5 := by
    have hset : ({w 0, w 1, w 2, w 3, w 4} : Finset (Finset (Fin n))) =
        (Finset.range 5).image w := by
      ext S
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by norm_num, rfl⟩
        · exact ⟨1, by norm_num, rfl⟩
        · exact ⟨2, by norm_num, rfl⟩
        · exact ⟨3, by norm_num, rfl⟩
        · exact ⟨4, by norm_num, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        interval_cases k <;> simp
    rw [hset]
    have := Finset.card_image_of_injOn (s := Finset.range 5) (f := w) ?_
    · rw [this]; simp
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      exact hdist a b (by omega) (by omega) hab
  have hcomp : (P \ {w 0, w 1, w 2, w 3, w 4}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP5sub, hcard, hP5card]
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcomp
  have hzP : z ∈ P := by
    have h : z ∈ P \ {w 0, w 1, w 2, w 3, w 4} := by rw [hz]; simp
    exact (Finset.mem_sdiff.mp h).1
  have htemp : ∀ T, T ∈ P → e0 ∈ T → T = w 0 ∨ T = z := by
    intro T hTP hT
    by_cases hTW : T = w 0
    · exact Or.inl hTW
    · right
      have hnotP5 : T ∉ ({w 0, w 1, w 2, w 3, w 4} : Finset (Finset (Fin n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h)
        · exact hTW h
        · exact he0_not_w1 (h ▸ hT)
        · exact he0_not_w2 (h ▸ hT)
        · exact he0_not_w3 (h ▸ hT)
        · exact he0_not_w4 (h ▸ hT)
      have hmem : T ∈ P \ {w 0, w 1, w 2, w 3, w 4} := Finset.mem_sdiff.mpr ⟨hTP, hnotP5⟩
      rw [hz] at hmem
      simpa using hmem
  have hze0 : e0 ∈ z := by
    obtain ⟨T, hT, hTne⟩ := Finset.exists_mem_ne
      (by rw [hrow e0]; norm_num : 1 < (P.filter (fun S => e0 ∈ S)).card) (w 0)
    have hTP : T ∈ P := (Finset.mem_filter.mp hT).1
    have hTe0 : e0 ∈ T := (Finset.mem_filter.mp hT).2
    have hTz : T = z := by
      rcases htemp T hTP hTe0 with h | h
      · exact absurd h hTne
      · exact h
    rw [← hTz]
    exact hTe0
  have he4_not_w0 : e4 ∉ w 0 := by
    rw [hw0eq]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h] at he4Y
      have hr1X : r 1 ∈ X := (halt 1 le_rfl (by omega)).1 ⟨0, by omega⟩
      exact Finset.disjoint_left.mp hdisj hr1X he4Y
    · exact he0_ne_e4 h.symm
  have he4_not_w1 : e4 ∉ w 1 := by
    rw [hweq 1 (by omega) (by omega)]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h] at he4Y
      have hr1X : r 1 ∈ X := (halt 1 le_rfl (by omega)).1 ⟨0, by omega⟩
      exact Finset.disjoint_left.mp hdisj hr1X he4Y
    · exact he4_ne_r2 h
  have he4_not_w2 : e4 ∉ w 2 := by
    rw [hweq 2 (by omega) (by omega)]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact he4_ne_r2 h
    · have := hr_not_mem 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [← h]; exact he4mem)
      exact this
  have he4_not_w3 : e4 ∉ w 3 := by
    rw [hweq 3 (by omega) (by omega)]
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · have := hr_not_mem 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [← h]; exact he4mem)
      exact this
    · exact he4ne h
  have hze4 : e4 ∈ z := by
    obtain ⟨T, hT, hTne⟩ := Finset.exists_mem_ne
      (by rw [hrow e4]; norm_num : 1 < (P.filter (fun S => e4 ∈ S)).card) (w 4)
    have hTP : T ∈ P := (Finset.mem_filter.mp hT).1
    have hTe4 : e4 ∈ T := (Finset.mem_filter.mp hT).2
    have hTz : T = z := by
      by_cases h4 : T = w 4
      · exact absurd h4 hTne
      · -- T is neither w 4 nor any of w 0..w 3, so T = z
        have hmem : T ∈ P \ {w 0, w 1, w 2, w 3, w 4} := by
          refine Finset.mem_sdiff.mpr ⟨hTP, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h)
          · exact he4_not_w0 (h ▸ hTe4)
          · exact he4_not_w1 (h ▸ hTe4)
          · exact he4_not_w2 (h ▸ hTe4)
          · exact he4_not_w3 (h ▸ hTe4)
          · exact h4 h
        rw [hz] at hmem
        simpa using hmem
    rw [← hTz]
    exact hTe4
  have hpadj1 : PAdj (w 0) z := by
    refine ⟨fun h => he4_not_w0 (h ▸ hze4), ?_⟩
    exact ⟨e0, Finset.mem_inter.mpr ⟨he0mem, hze0⟩⟩
  have hpadj2 : PAdj z (w 4) := by
    refine ⟨fun h => he0_not_w4 (h ▸ hze0), ?_⟩
    exact ⟨e4, Finset.mem_inter.mpr ⟨hze4, he4mem⟩⟩
  have hwalk2 : PWalk P 2 (w 0) (w 4) := by
    refine ⟨fun t => if t = 0 then w 0 else if t = 1 then z else w 4, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i hi
      have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcase with rfl | rfl | rfl
      · simpa using hwalk.1 0 (by omega)
      · simpa using hzP
      · simpa using hwalk.1 4 (by omega)
    · intro i hi
      have hcase : i = 0 ∨ i = 1 := by omega
      rcases hcase with rfl | rfl
      · right
        simpa using hpadj1
      · right
        simpa using hpadj2
  exact hno (w 0) (hwalk.1 0 (by omega)) (by rw [hw0]; exact hSX)
    (w 4) (hwalk.1 4 (by omega)) (by rw [← hL4, hwL]; exact hS'Y) hwalk2

end PairLemma

namespace PairLemma2

/-- Endpoints of an edge are vertices: if `[x,y]` is an extreme subset of the polyhedron
and `x ≠ y`, then `x` is an extreme point. -/
lemma adj_mem_extremePoints {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (h : Hirsch.Adj (Hirsch.Hpoly c e) x y) :
    x ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := by
  obtain ⟨hxy, hext⟩ := h
  have hsub : segment ℝ x y ⊆ Hirsch.Hpoly c e := hext.subset
  have hxP : x ∈ Hirsch.Hpoly c e := hsub (left_mem_segment ℝ x y)
  refine ⟨hxP, ?_⟩
  intro a ha b hb hopen
  have hxseg : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have haS : a ∈ segment ℝ x y := hext.left_mem_of_mem_openSegment ha hb hxseg hopen
  have hbS : b ∈ segment ℝ x y := hext.right_mem_of_mem_openSegment ha hb hxseg hopen
  obtain ⟨p, q, hp0, hq0, hpq, hpa⟩ := haS
  obtain ⟨r, s, hr0, hs0, hrs, hrb⟩ := hbS
  obtain ⟨σ, τ, hσ, hτ, hστ, hστab⟩ := hopen
  -- expand x = σ a + τ b in the basis x, y
  have hxid : σ • (p • x + q • y) + τ • (r • x + s • y) = x := by
    rw [hpa, hrb]
    exact hστab
  have hcoef : (σ * p + τ * r) • x + (σ * q + τ * s) • y = x := by
    have h : (σ * p + τ * r) • x + (σ * q + τ * s) • y
        = σ • (p • x + q • y) + τ • (r • x + s • y) := by
      have hL : (σ * p + τ * r) • x + (σ * q + τ * s) • y
          = ((σ * p) • x + (τ * r) • x) + ((σ * q) • y + (τ * s) • y) := by
        rw [add_smul, add_smul]
      have hR : σ • (p • x + q • y) + τ • (r • x + s • y)
          = (σ • (p • x) + σ • (q • y)) + (τ • (r • x) + τ • (s • y)) := by
        rw [smul_add, smul_add]
      have hss : ((σ * p) • x + (τ * r) • x) + ((σ * q) • y + (τ * s) • y)
          = (σ • (p • x) + σ • (q • y)) + (τ • (r • x) + τ • (s • y)) := by
        simp only [smul_smul]
        abel
      rw [hL, hR, hss]
    rw [h, hxid]
  have hsum : (σ * p + τ * r) + (σ * q + τ * s) = 1 := by
    nlinarith [hpq, hrs, hστ]
  have hdiff : (σ * q + τ * s) • (y - x) = 0 := by
    have h : (σ * q + τ * s) • (y - x) =
        (σ * p + τ * r) • x + (σ * q + τ * s) • y - x := by
      have hA : (σ * p + τ * r) = 1 - (σ * q + τ * s) := by linarith
      rw [hA]
      module
    rw [h, hcoef, sub_self]
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hB : σ * q + τ * s = 0 := by
    rcases smul_eq_zero.mp hdiff with h | h
    · exact h
    · exact absurd h hyx
  have hq0' : q = 0 := by nlinarith
  have hp1 : p = 1 := by linarith
  rw [hp1, hq0', one_smul, zero_smul, add_zero] at hpa
  exact hpa.symm

end PairLemma2

namespace KleeWalkup67.FiveStep

lemma dim_Hpoly_eq_two {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) : dim (Hirsch.Hpoly c e) = 2 := by
  have hconv : Convex ℝ (Hirsch.Hpoly c e) := by
    intro x hx y hy s t hs ht hst i
    have h1 : ⟪c i, x⟫ ≤ e i := hx i
    have h2 : ⟪c i, y⟫ ≤ e i := hy i
    have hcalc : ⟪c i, s • x + t • y⟫ = s * ⟪c i, x⟫ + t * ⟪c i, y⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hcalc]
    have h1 : s * ⟪c i, x⟫ ≤ s * e i := mul_le_mul_of_nonneg_left h1 hs
    have h2 : t * ⟪c i, y⟫ ≤ t * e i := mul_le_mul_of_nonneg_left h2 ht
    have h3 : s * e i + t * e i = e i := by rw [← add_mul, hst, one_mul]
    linarith
  have hspan : affineSpan ℝ (Hirsch.Hpoly c e) = ⊤ :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).mp hf.1
  unfold dim
  rw [hspan, AffineSubspace.direction_top, finrank_top]
  simp

lemma adj_comm' {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    {x y : EuclideanSpace ℝ (Fin 2)} (h : Hirsch.Adj (Hirsch.Hpoly c e) x y) :
    Hirsch.Adj (Hirsch.Hpoly c e) y x :=
  ⟨h.1.symm, by rw [← segment_symm]; exact h.2⟩

theorem reach_two_aux {n : ℕ} (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (hs : IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    (𝔛 𝔜 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (hunion : 𝔛 ∪ 𝔜 = facetsOfFace c e (Hirsch.Hpoly c e))
    (hdisj : Disjoint 𝔛 𝔜)
    (hXc : 𝔛.encard ≤ 3) (hYc : 𝔜.encard ≤ 3)
    (hU : (surroundedBy c e (Hirsch.Hpoly c e) 𝔛).Nonempty)
    (hW : (surroundedBy c e (Hirsch.Hpoly c e) 𝔜).Nonempty) :
    ∃ u ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔛,
      ∃ v ∈ surroundedBy c e (Hirsch.Hpoly c e) 𝔜, Hirsch.Reach (Hirsch.Hpoly c e) 2 u v := by
  classical
  have hinj : Function.Injective (fun i : Fin n => faceOf c e {i}) := faceOf_singleton_injective c e hf hb
  have hrange : facetsOfFace c e (Hirsch.Hpoly c e) = Set.range (fun i : Fin n => faceOf c e {i}) := by
    rw [facetsOfFace_Hpoly_eq c e hf hb]
    ext K
    simp only [Set.mem_setOf_eq, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  let X : Finset (Fin n) := Finset.univ.filter (fun i => (fun i : Fin n => faceOf c e {i}) i ∈ 𝔛)
  let Y : Finset (Fin n) := Finset.univ.filter (fun i => (fun i : Fin n => faceOf c e {i}) i ∈ 𝔜)
  have hXmem : ∀ i, i ∈ X ↔ (fun i : Fin n => faceOf c e {i}) i ∈ 𝔛 := by intro i; simp [X]
  have hYmem : ∀ i, i ∈ Y ↔ (fun i : Fin n => faceOf c e {i}) i ∈ 𝔜 := by intro i; simp [Y]
  have hcover : ∀ i, i ∈ X ∨ i ∈ Y := by
    intro i
    have hfacet : (fun i : Fin n => faceOf c e {i}) i ∈ facetsOfFace c e (Hirsch.Hpoly c e) := by rw [hrange]; exact ⟨i, rfl⟩
    have hmem : (fun i : Fin n => faceOf c e {i}) i ∈ 𝔛 ∪ 𝔜 := by rw [hunion]; exact hfacet
    simp only [Set.mem_union] at hmem
    rcases hmem with h | h
    · exact Or.inl ((hXmem i).mpr h)
    · exact Or.inr ((hYmem i).mpr h)
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro i hXi hYi
    exact Set.disjoint_left.mp hdisj ((hXmem i).mp hXi) ((hYmem i).mp hYi)
  have hX3 : X.card ≤ 3 := by
    have hfin : 𝔛.Finite := Set.finite_of_encard_le_coe hXc
    have himage : X.image (fun i : Fin n => faceOf c e {i}) = hfin.toFinset := by
      ext K
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hfin.mem_toFinset.mpr ((hXmem i).mp hi)
      · intro hK
        have hK' : K ∈ 𝔛 := hfin.mem_toFinset.mp hK
        have hKfacet : K ∈ facetsOfFace c e (Hirsch.Hpoly c e) := by
          rw [← hunion]
          exact Or.inl hK'
        rw [hrange] at hKfacet
        obtain ⟨i, hi⟩ := hKfacet
        exact ⟨i, (hXmem i).mpr (by rw [hi]; exact hK'), hi⟩
    have hcardX : X.card = (hfin.toFinset).card := by
      rw [← himage]
      exact (Finset.card_image_of_injOn (fun a _ b _ hab => hinj hab)).symm
    have hc := hfin.encard_eq_coe_toFinset_card
    have hle : ((hfin.toFinset).card : ℕ∞) ≤ (3 : ℕ∞) := by rw [← hc]; exact hXc
    rw [hcardX]
    exact_mod_cast hle
  have hY3 : Y.card ≤ 3 := by
    have hfin : 𝔜.Finite := Set.finite_of_encard_le_coe hYc
    have himage : Y.image (fun i : Fin n => faceOf c e {i}) = hfin.toFinset := by
      ext K
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hfin.mem_toFinset.mpr ((hYmem i).mp hi)
      · intro hK
        have hK' : K ∈ 𝔜 := hfin.mem_toFinset.mp hK
        have hKfacet : K ∈ facetsOfFace c e (Hirsch.Hpoly c e) := by
          rw [← hunion]
          exact Or.inr hK'
        rw [hrange] at hKfacet
        obtain ⟨i, hi⟩ := hKfacet
        exact ⟨i, (hYmem i).mpr (by rw [hi]; exact hK'), hi⟩
    have hcardY : Y.card = (hfin.toFinset).card := by
      rw [← himage]
      exact (Finset.card_image_of_injOn (fun a _ b _ hab => hinj hab)).symm
    have hc := hfin.encard_eq_coe_toFinset_card
    have hle : ((hfin.toFinset).card : ℕ∞) ≤ (3 : ℕ∞) := by rw [← hc]; exact hYc
    rw [hcardY]
    exact_mod_cast hle
  -- vertices and pairs
  have hVn : (Set.extremePoints ℝ (Hirsch.Hpoly c e)).ncard = n := ncard_vertices_eq c e hf hs hb
  have hVfin : (Set.extremePoints ℝ (Hirsch.Hpoly c e)).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  let VF : Finset (EuclideanSpace ℝ (Fin 2)) := hVfin.toFinset
  have hVFmem : ∀ v, v ∈ VF ↔ v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := fun v => hVfin.mem_toFinset
  have hVFcard : VF.card = n := by
    rw [← hVn]
    exact (Set.ncard_eq_toFinset_card _ hVfin).symm
  let pv : EuclideanSpace ℝ (Fin 2) → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun i => i ∈ TightSet c e v)
  have hpv_mem : ∀ v i, i ∈ pv v ↔ i ∈ TightSet c e v := by intro v i; simp [pv]
  have hpv_inj : ∀ v ∈ VF, ∀ w ∈ VF, pv v = pv w → v = w := by
    intro v hv w hw h
    refine tightSet_injOn_vertices c e ((hVFmem v).mp hv) ((hVFmem w).mp hw) ?_
    ext i
    rw [← hpv_mem v i, ← hpv_mem w i, h]
  let P : Finset (Finset (Fin n)) := VF.image pv
  have hPmem : ∀ S, S ∈ P ↔ ∃ v ∈ VF, pv v = S := by intro S; simp [P]
  have hPcard : P.card = n := by
    have h1 : P.card = VF.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hpv_inj a ha b hb hab)
    rw [h1, hVFcard]
  have hP2 : ∀ S ∈ P, S.card = 2 := by
    intro S hS
    obtain ⟨v, hv, rfl⟩ := (hPmem S).mp hS
    have hvV : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := (hVFmem v).mp hv
    have h2 : (TightSet c e v).ncard = 2 := hs.2 v hvV
    have hset : ((pv v : Finset (Fin n)) : Set (Fin n)) = TightSet c e v := by
      ext i
      simp [hpv_mem]
    rw [← Set.ncard_coe_finset, hset]
    exact h2
  have hrow : ∀ i : Fin n, (P.filter (fun S => i ∈ S)).card = 2 := by
    intro i
    have hseteq : (P.filter (fun S => i ∈ S)) =
        (VF.filter (fun v => i ∈ TightSet c e v)).image pv := by
      ext S
      constructor
      · intro h
        rw [Finset.mem_filter] at h
        obtain ⟨hSP, hi⟩ := h
        obtain ⟨v, hv, rfl⟩ := (hPmem S).mp hSP
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, (hpv_mem v i).mp hi⟩, rfl⟩
      · intro h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        have hti := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr
          ⟨(hPmem _).mpr ⟨v, (Finset.mem_filter.mp hv).1, rfl⟩, (hpv_mem v i).mpr hti⟩
    rw [hseteq, Finset.card_image_of_injOn (fun a ha b hb hab =>
      hpv_inj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)]
    have hveq : (VF.filter (fun v => i ∈ TightSet c e v) : Set (EuclideanSpace ℝ (Fin 2)))
        = Set.extremePoints ℝ (faceOf c e {i}) := by
      ext v
      simp only [Finset.mem_coe, Finset.mem_filter, hVFmem]
      constructor
      · rintro ⟨hv, hti⟩
        have hmem : v ∈ faceOf c e {i} := by
          refine ⟨extremePoints_subset hv, ?_⟩
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact hti
        exact (inter_extremePoints_subset_extremePoints_of_subset (fun y hy => hy.1)) ⟨hmem, hv⟩
      · intro hv
        exact ⟨extremePoints_faceOf_subset c e {i} hv, hv.1.2 i (Finset.mem_singleton_self i)⟩
    rw [← Set.ncard_coe_finset, hveq]
    exact (ncard_extremePoints_faceOf_row c e hf hb i).1
  have hconn : ∀ S ∈ P, ∀ S' ∈ P, ∃ k, PairLemma.PWalk P k S S' := by
    intro S hS S' hS'
    obtain ⟨v, hv, rfl⟩ := (hPmem S).mp hS
    obtain ⟨w, hw, rfl⟩ := (hPmem S').mp hS'
    have hvV : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := (hVFmem v).mp hv
    have hwV : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := (hVFmem w).mp hw
    obtain ⟨L, γ, hγ0, hγL, hγstep, _⟩ := Hirsch.face_connected 2 n c e hb v w hvV hwV
    have hγV : ∀ k, k ≤ L → γ k ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := by
      intro k
      induction k with
      | zero => intro _; rw [hγ0]; exact hvV
      | succ k ih =>
        intro hk
        rcases hγstep k (by omega) with heq | hadj
        · rw [← heq]
          exact ih (by omega)
        · exact PairLemma2.adj_mem_extremePoints c e (adj_comm' c e hadj)
    refine ⟨L, fun k => pv (γ k), ?_, ?_, ?_, ?_⟩
    · simp [hγ0]
    · simp [hγL]
    · intro k hk
      exact Finset.mem_image.mpr ⟨γ k, (hVFmem _).mpr (hγV k hk), rfl⟩
    · intro k hk
      rcases hγstep k hk with heq | hadj
      · left
        simp [heq]
      · right
        have hxv : γ k ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := hγV k (by omega)
        have hyv : γ (k + 1) ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := hγV (k + 1) (by omega)
        refine ⟨?_, ?_⟩
        · intro h
          have : γ k = γ (k + 1) :=
            hpv_inj (γ k) ((hVFmem _).mpr hxv) (γ (k + 1)) ((hVFmem _).mpr hyv) h
          exact hadj.1 this
        · obtain ⟨i, hi⟩ := (adj_iff_common_tight c e hf hb hxv hyv hadj.1).mp hadj
          exact ⟨i, Finset.mem_inter.mpr ⟨(hpv_mem _ i).mpr hi.1, (hpv_mem _ i).mpr hi.2⟩⟩
  -- the two surrounded sets give pairs
  have hU' : ∃ S ∈ P, S ⊆ X := by
    obtain ⟨u, hu⟩ := hU
    rw [surroundedBy_Hpoly_eq c e hf hb 𝔛] at hu
    have huV : u ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := hu.1
    refine ⟨pv u, (hPmem _).mpr ⟨u, (hVFmem u).mpr huV, rfl⟩, ?_⟩
    intro i hi
    exact (hXmem i).mpr (hu.2 i ((hpv_mem u i).mp hi))
  have hW' : ∃ S ∈ P, S ⊆ Y := by
    obtain ⟨u, hu⟩ := hW
    rw [surroundedBy_Hpoly_eq c e hf hb 𝔜] at hu
    have huV : u ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := hu.1
    refine ⟨pv u, (hPmem _).mpr ⟨u, (hVFmem u).mpr huV, rfl⟩, ?_⟩
    intro i hi
    exact (hYmem i).mpr (hu.2 i ((hpv_mem u i).mp hi))
  -- apply the combinatorial lemma
  obtain ⟨S, hSP, hSX, S', hS'P, hS'Y, hwalk⟩ :=
    PairLemma.pair_coloring_lemma hn4 hn6 P hP2 hrow hPcard X Y hcover hdisjXY hX3 hY3 hconn hU' hW'
  obtain ⟨w, hw0, hw2, hwP, hwstep⟩ := hwalk
  -- vertices along the walk
  have hvP : ∀ k ≤ 2, w k ∈ P := hwP
  -- choose a vertex for each pair
  have hchoice : ∀ k : ℕ, w k ∈ P → ∃ v ∈ VF, pv v = w k := fun k hk => (hPmem _).mp hk
  let vtx : ℕ → EuclideanSpace ℝ (Fin 2) := fun k =>
    if hk : w k ∈ P then Classical.choose (hchoice k hk) else 0
  have hvtx_mem : ∀ k, ∀ (hk : w k ∈ P), vtx k = Classical.choose (hchoice k hk) ∧
      vtx k ∈ VF ∧ pv (vtx k) = w k := by
    intro k hk
    have : vtx k = Classical.choose (hchoice k hk) := by
      simp only [vtx]; rw [dif_pos hk]
    refine ⟨this, ?_, ?_⟩
    · rw [this]; exact (Classical.choose_spec (hchoice k hk)).1
    · rw [this]; exact (Classical.choose_spec (hchoice k hk)).2
  have hre : Hirsch.Reach (Hirsch.Hpoly c e) 2 (vtx 0) (vtx 2) := by
    refine ⟨vtx, rfl, rfl, ?_⟩
    intro i hi
    have h0 : w i ∈ P := hvP i (by omega)
    have h1 : w (i + 1) ∈ P := hvP (i + 1) (by omega)
    have hpi : pv (vtx i) = w i := (hvtx_mem i h0).2.2
    have hp1 : pv (vtx (i + 1)) = w (i + 1) := (hvtx_mem (i + 1) h1).2.2
    have hvi : vtx i ∈ VF := (hvtx_mem i h0).2.1
    have hv1 : vtx (i + 1) ∈ VF := (hvtx_mem (i + 1) h1).2.1
    rcases hwstep i hi with heq | hadj
    · left
      exact hpv_inj (vtx i) hvi (vtx (i + 1)) hv1 (by rw [hpi, hp1, heq])
    · right
      have hne : vtx i ≠ vtx (i + 1) := by
        intro h
        apply hadj.1
        rw [← hpi, ← hp1, h]
      have hxv : vtx i ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := (hVFmem _).mp hvi
      have hyv : vtx (i + 1) ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) := (hVFmem _).mp hv1
      obtain ⟨r, hr⟩ := hadj.2
      have hr1 : r ∈ pv (vtx i) := by rw [hpi]; exact (Finset.mem_inter.mp hr).1
      have hr2 : r ∈ pv (vtx (i + 1)) := by rw [hp1]; exact (Finset.mem_inter.mp hr).2
      exact (adj_iff_common_tight c e hf hb hxv hyv hne).mpr
        ⟨r, (hpv_mem _ r).mp hr1, (hpv_mem _ r).mp hr2⟩
  refine ⟨vtx 0, ?_, vtx 2, ?_, hre⟩
  · rw [surroundedBy_Hpoly_eq c e hf hb 𝔛]
    refine ⟨(hVFmem _).mp (hvtx_mem 0 (hvP 0 (by omega))).2.1, ?_⟩
    intro i hti
    have h1 : pv (vtx 0) = S := by rw [(hvtx_mem 0 (hvP 0 (by omega))).2.2, hw0]
    have hmem : i ∈ S := by rw [← h1]; exact (hpv_mem _ i).mpr hti
    exact (hXmem i).mp (hSX hmem)
  · rw [surroundedBy_Hpoly_eq c e hf hb 𝔜]
    refine ⟨(hVFmem _).mp (hvtx_mem 2 (hvP 2 (by omega))).2.1, ?_⟩
    intro i hti
    have h1 : pv (vtx 2) = S' := by rw [(hvtx_mem 2 (hvP 2 (by omega))).2.2, hw2]
    have hmem : i ∈ S' := by rw [← h1]; exact (hpv_mem _ i).mpr hti
    exact (hYmem i).mp (hS'Y hmem)

/-- **Property A for a simple polygon with 4, 5 or 6 sides.** -/
theorem hasPropertyA_of_two_dim {n : ℕ} (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (hs : IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    HasPropertyA c e (Hirsch.Hpoly c e) := by
  classical
  have hdim : dim (Hirsch.Hpoly c e) = 2 := dim_Hpoly_eq_two c e hf
  have hface : IsFace c e (Hirsch.Hpoly c e) := by
    refine ⟨?_, ∅, ?_⟩
    · obtain ⟨x, hx⟩ := hf.1
      exact ⟨x, interior_subset hx⟩
    · ext x
      simp [faceOf]
  refine ⟨hface, hb, ?_, ?_, ?_⟩
  · rw [hdim, encard_facetsOfFace c e hf hb]
    have h4 : (4 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hn4
    simpa using h4
  · rw [hdim, encard_facetsOfFace c e hf hb]
    have h6 : (n : ℕ∞) ≤ (6 : ℕ∞) := by exact_mod_cast hn6
    simpa using h6
  · intro 𝔛 𝔜 hunion hdisj hX hY hU hW
    have hXc : 𝔛.encard ≤ 3 := by
      rw [hdim] at hX
      simpa using hX
    have hYc : 𝔜.encard ≤ 3 := by
      rw [hdim] at hY
      simpa using hY
    obtain ⟨u, hu, v, hv, hreach⟩ :=
      reach_two_aux hn4 hn6 c e hf hs hb 𝔛 𝔜 hunion hdisj hXc hYc hU hW
    refine ⟨u, hu, v, hv, ?_⟩
    rwa [hdim]

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Property A for a simple polygon with 4, 5 or 6 sides.**  A simple bounded
2-dimensional facet presentation with `n` rows, `4 ≤ n ≤ 6`, has property A of
Klee-Walkup. -/
theorem solution {n : ℕ} (hn4 : 4 ≤ n) (hn6 : n ≤ 6)
    (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hs : KleeWalkup67.FiveStep.IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    KleeWalkup67.FiveStep.HasPropertyA c e (Hirsch.Hpoly c e) :=
  KleeWalkup67.FiveStep.hasPropertyA_of_two_dim hn4 hn6 c e hf hs hb
