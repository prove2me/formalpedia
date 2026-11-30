-- Prove2me | solution 1 for ArcKayles192.PSPACE.schaefer_qbf_to_posCNF
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:51:14.484878+00:00
-- url     : https://prove2.me/submissions/944defff-1b61-45b7-b64f-2a72ae60837b

import Mathlib
import Definitions.hex_34.hex_40.Def_QBFBackdoor_encCNF
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete

section

namespace Lax689614.PositiveCNF

structure Formula where
  nvars : ℕ
  clauses : List (Finset (Fin nvars))

def Satisfied (φ : Formula) (T : Finset (Fin φ.nvars)) : Prop :=
  ∀ C ∈ φ.clauses, ∃ x ∈ C, x ∈ T

def TrueWins (φ : Formula) (U T : Finset (Fin φ.nvars)) (trueTurn : Bool) : Prop :=
  if U = ∅ then Satisfied φ T
  else if trueTurn then
    ∃ x : U, TrueWins φ (U.erase x.val) (insert x.val T) false
  else
    ∀ x : U, TrueWins φ (U.erase x.val) T true
termination_by U.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem x.property

def FirstWins (φ : Formula) : Prop := TrueWins φ Finset.univ ∅ true

end Lax689614.PositiveCNF

namespace Lax689614Proofs

open Lax689614 PositiveCNF

theorem satisfied_mono (φ : Formula) {T T' : Finset (Fin φ.nvars)}
    (h : T ⊆ T') (hs : Satisfied φ T) : Satisfied φ T' := by
  intro C hC
  obtain ⟨x, hx, ht⟩ := hs C hC
  exact ⟨x, hx, h ht⟩

theorem cnf_empty (φ : Formula) (T : Finset (Fin φ.nvars)) (turn : Bool) :
    PositiveCNF.TrueWins φ ∅ T turn ↔ Satisfied φ T := by
  rw [PositiveCNF.TrueWins]
  simp

theorem cnf_true (φ : Formula) (U T : Finset (Fin φ.nvars)) (hne : U ≠ ∅) :
    PositiveCNF.TrueWins φ U T true ↔
      ∃ x ∈ U, PositiveCNF.TrueWins φ (U.erase x) (insert x T) false := by
  rw [PositiveCNF.TrueWins]
  simp [hne]

theorem cnf_false (φ : Formula) (U T : Finset (Fin φ.nvars)) (hne : U ≠ ∅) :
    PositiveCNF.TrueWins φ U T false ↔
      ∀ x ∈ U, PositiveCNF.TrueWins φ (U.erase x) T true := by
  rw [PositiveCNF.TrueWins]
  simp [hne]

theorem cnf_of_satisfied (φ : Formula) (U T : Finset (Fin φ.nvars))
    (turn : Bool) (hs : Satisfied φ T) : PositiveCNF.TrueWins φ U T turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T turn with
  | h n ih =>
    by_cases he : U = ∅
    · subst U
      exact (cnf_empty φ T turn).mpr hs
    · cases turn
      · apply (cnf_false φ U T he).mpr
        intro x hx
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ hs rfl
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
        apply (cnf_true φ U T he).mpr
        refine ⟨x, hx, ?_⟩
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _
          (satisfied_mono φ (Finset.subset_insert _ _) hs) rfl

theorem cnf_mono (φ : Formula) (U T T' : Finset (Fin φ.nvars))
    (turn : Bool) (hTT : T ⊆ T')
    (hw : PositiveCNF.TrueWins φ U T turn) : PositiveCNF.TrueWins φ U T' turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T T' turn with
  | h n ih =>
    by_cases he : U = ∅
    · subst U
      exact (cnf_empty φ T' turn).mpr (satisfied_mono φ hTT ((cnf_empty φ T turn).mp hw))
    · cases turn
      · apply (cnf_false φ U T' he).mpr
        intro x hx
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ _ hTT
          ((cnf_false φ U T he).mp hw x hx) rfl
      · obtain ⟨x, hx, hw⟩ := (cnf_true φ U T he).mp hw
        apply (cnf_true φ U T' he).mpr
        refine ⟨x, hx, ?_⟩
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ _
          (Finset.insert_subset_insert x hTT) hw rfl

theorem cnf_strategy_stealing (φ : Formula) (U T : Finset (Fin φ.nvars)) :
    (∀ x ∈ U, ∀ turn : Bool, PositiveCNF.TrueWins φ U T turn →
      PositiveCNF.TrueWins φ (U.erase x) (insert x T) turn) ∧
    (∀ x ∈ U, ∀ turn : Bool, PositiveCNF.TrueWins φ (U.erase x) T turn →
      PositiveCNF.TrueWins φ U T turn) ∧
    (PositiveCNF.TrueWins φ U T false → PositiveCNF.TrueWins φ U T true) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T with
  | h n ih =>
    have smaller (x : Fin φ.nvars) (hx : x ∈ U) (T' : Finset (Fin φ.nvars)) :=
      ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) (U.erase x) T' rfl
    have giveTrue : ∀ x ∈ U, ∀ turn : Bool, PositiveCNF.TrueWins φ U T turn →
        PositiveCNF.TrueWins φ (U.erase x) (insert x T) turn := by
      intro x hx turn hw
      have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      cases turn
      · by_cases he : U.erase x = ∅
        · have hchild := (cnf_false φ U T hne).mp hw x hx
          rw [he] at hchild ⊢
          exact (cnf_empty φ _ false).mpr
            (satisfied_mono φ (Finset.subset_insert _ _) ((cnf_empty φ _ true).mp hchild))
        · apply (cnf_false φ (U.erase x) (insert x T) he).mpr
          intro y hy
          obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
          have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
          have hchild := (cnf_false φ U T hne).mp hw y hyU
          have hwin := (smaller y hyU T).1 x hx' true hchild
          simpa only [Finset.erase_right_comm] using hwin
      · obtain ⟨y, hy, hw⟩ := (cnf_true φ U T hne).mp hw
        by_cases hyx : y = x
        · subst y
          exact (smaller x hx (insert x T)).2.2 hw
        · have hy' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
          have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
          have he : U.erase x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨y, hy'⟩
          apply (cnf_true φ (U.erase x) (insert x T) he).mpr
          refine ⟨y, hy', ?_⟩
          have hwin := (smaller y hy (insert y T)).1 x hx' false hw
          simpa only [Finset.erase_right_comm, Finset.insert_comm] using hwin
    have giveFalse : ∀ x ∈ U, ∀ turn : Bool, PositiveCNF.TrueWins φ (U.erase x) T turn →
        PositiveCNF.TrueWins φ U T turn := by
      intro x hx turn hw
      have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      by_cases he : U.erase x = ∅
      · rw [he] at hw
        exact cnf_of_satisfied φ U T turn ((cnf_empty φ T turn).mp hw)
      · cases turn
        · apply (cnf_false φ U T hne).mpr
          intro y hy
          by_cases hyx : y = x
          · subst y
            exact (smaller x hx T).2.2 hw
          · have hy' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
            have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
            have hchild := (cnf_false φ (U.erase x) T he).mp hw y hy'
            apply (smaller y hy T).2.1 x hx' true
            simpa only [Finset.erase_right_comm] using hchild
        · obtain ⟨y, hy, hchild⟩ := (cnf_true φ (U.erase x) T he).mp hw
          obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
          have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
          apply (cnf_true φ U T hne).mpr
          refine ⟨y, hyU, ?_⟩
          apply (smaller y hyU (insert y T)).2.1 x hx' false
          simpa only [Finset.erase_right_comm] using hchild
    refine ⟨giveTrue, giveFalse, ?_⟩
    intro hw
    by_cases he : U = ∅
    · subst U
      exact (cnf_empty φ T true).mpr ((cnf_empty φ T false).mp hw)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact (cnf_true φ U T he).mpr ⟨x, hx, giveTrue x hx false hw⟩

end Lax689614Proofs

namespace Lax689614Proofs
open Lax689614 PositiveCNF
theorem cnf_possible (φ : Formula) (U T : Finset (Fin φ.nvars)) (turn : Bool)
    (hw : PositiveCNF.TrueWins φ U T turn) : Satisfied φ (T ∪ U) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T turn with
  | h n ih =>
    by_cases he : U = ∅
    · subst U
      simpa using (cnf_empty φ T turn).mp hw
    · cases turn
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hchild := (cnf_false φ U T he).mp hw i hi
        have hs := ih _ (hn ▸ Finset.card_erase_lt_of_mem hi) _ _ _ hchild rfl
        apply satisfied_mono φ _ hs
        exact Finset.union_subset_union_right (Finset.erase_subset _ _)
      · obtain ⟨i, hi, hchild⟩ := (cnf_true φ U T he).mp hw
        have hs := ih _ (hn ▸ Finset.card_erase_lt_of_mem hi) _ _ _ hchild rfl
        apply satisfied_mono φ _ hs
        intro j hj
        simp only [Finset.mem_union, Finset.mem_insert] at hj ⊢
        rcases hj with (rfl | hj) | hj
        · exact Or.inr hi
        · exact Or.inl hj
        · exact Or.inr (Finset.mem_of_mem_erase hj)

end Lax689614Proofs

namespace Lax689614Proofs

open Lax689614 PositiveCNF

def ClauseThreat (φ : Formula) (U T R : Finset (Fin φ.nvars)) : Prop :=
  ∃ C ∈ φ.clauses, Disjoint C T ∧ C ∩ U = R

theorem ClauseThreat.subset {φ : Formula} {U T R : Finset (Fin φ.nvars)}
    (h : ClauseThreat φ U T R) : R ⊆ U := by
  obtain ⟨C, _, _, rfl⟩ := h
  exact Finset.inter_subset_right

theorem ClauseThreat.assignFalse {φ : Formula} {U T R : Finset (Fin φ.nvars)}
    (h : ClauseThreat φ U T R) (x : Fin φ.nvars) :
    ClauseThreat φ (U.erase x) T (R.erase x) := by
  obtain ⟨C, hc, ht, rfl⟩ := h
  refine ⟨C, hc, ht, ?_⟩
  ext i; simp [and_comm, and_left_comm, and_assoc]

theorem ClauseThreat.assignTrue {φ : Formula} {U T R : Finset (Fin φ.nvars)}
    (h : ClauseThreat φ U T R) (x : Fin φ.nvars) (hx : x ∈ U) (hr : x ∉ R) :
    ClauseThreat φ (U.erase x) (insert x T) R := by
  obtain ⟨C, hc, ht, hR⟩ := h
  have hxC : x ∉ C := by intro hm; exact hr (hR ▸ Finset.mem_inter.mpr ⟨hm, hx⟩)
  refine ⟨C, hc, ?_, ?_⟩
  · rw [Finset.disjoint_insert_right]
    exact ⟨hxC, ht⟩
  · rw [← hR]
    ext i; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hi, _, hu⟩; exact ⟨hi, hu⟩
    · rintro ⟨hi, hu⟩; exact ⟨hi, (fun he => hxC (he ▸ hi)), hu⟩

theorem ClauseThreat.empty_loses {φ : Formula} {U T : Finset (Fin φ.nvars)}
    (h : ClauseThreat φ U T ∅) (turn : Bool) : ¬TrueWins φ U T turn := by
  intro hw
  obtain ⟨C, hC, hT, hU⟩ := h
  obtain ⟨i, hiC, hi⟩ := cnf_possible φ U T turn hw C hC
  rcases Finset.mem_union.mp hi with hi | hi
  · exact Finset.disjoint_left.mp hT hiC hi
  · have hh := Finset.mem_inter.mpr ⟨hiC, hi⟩
    rw [hU] at hh
    exact Finset.notMem_empty i hh

theorem ClauseThreat.singleton_false_loses {φ : Formula} {U T : Finset (Fin φ.nvars)}
    {x : Fin φ.nvars} (h : ClauseThreat φ U T {x}) : ¬TrueWins φ U T false := by
  have hx : x ∈ U := h.subset (Finset.mem_singleton_self x)
  intro hw
  have child := (cnf_false φ U T (Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩)).mp hw x hx
  have he : ClauseThreat φ (U.erase x) T ∅ := by simpa using h.assignFalse x
  exact he.empty_loses true child

theorem ClauseThreat.forced_true {φ : Formula} {U T : Finset (Fin φ.nvars)}
    {x : Fin φ.nvars} (h : ClauseThreat φ U T {x}) :
    TrueWins φ U T true ↔ TrueWins φ (U.erase x) (insert x T) false := by
  have hx : x ∈ U := h.subset (Finset.mem_singleton_self x)
  rw [cnf_true φ U T (Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩)]
  constructor
  · rintro ⟨y, hy, hw⟩
    by_cases he : y = x
    · simpa [he] using hw
    · exact ((h.assignTrue y hy (by simpa using he)).singleton_false_loses hw).elim
  · intro hw; exact ⟨x, hx, hw⟩

theorem two_singletons_lose {φ : Formula} {U T : Finset (Fin φ.nvars)}
    {x y : Fin φ.nvars} (hx : ClauseThreat φ U T {x}) (hy : ClauseThreat φ U T {y})
    (hne : x ≠ y) : ¬TrueWins φ U T true := by
  intro hw
  have hu : x ∈ U := hx.subset (Finset.mem_singleton_self x)
  have child := hx.forced_true.mp hw
  exact (hy.assignTrue x hu (by simpa using hne)).singleton_false_loses child

theorem common_vertex_forced_false (φ : Formula) (U T : Finset (Fin φ.nvars))
    (x : Fin φ.nvars) (hx : x ∈ U)
    (hcommon : ∀ C ∈ φ.clauses, (∃ i ∈ C, i ∈ T) ∨ x ∈ C) :
    TrueWins φ U T false ↔ TrueWins φ (U.erase x) T true := by
  rw [cnf_false φ U T (Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩)]
  refine ⟨fun h => h x hx, ?_⟩
  intro hw y hy
  by_cases he : y = x
  · simpa [he] using hw
  · have hx' : x ∈ U.erase y := Finset.mem_erase.mpr ⟨Ne.symm he, hx⟩
    apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨x, hx'⟩)).mpr
    refine ⟨x, hx', cnf_of_satisfied φ _ _ false ?_⟩
    intro C hC
    rcases hcommon C hC with ⟨i, hi, ht⟩ | hxC
    · exact ⟨i, hi, Finset.mem_insert_of_mem ht⟩
    · exact ⟨x, hxC, Finset.mem_insert_self _ _⟩

end Lax689614Proofs

namespace Lax689614Proofs

open Lax689614 PositiveCNF

theorem cnf_payoff_mono (φ : Formula) (U T T' : Finset (Fin φ.nvars)) (turn : Bool)
    (h : ∀ S, Satisfied φ (T ∪ S) → Satisfied φ (T' ∪ S)) :
    TrueWins φ U T turn → TrueWins φ U T' turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T T' turn with
  | h n ih =>
    intro hw
    by_cases he : U = ∅
    · subst U
      rw [cnf_empty] at hw ⊢
      simpa using h ∅ (by simpa using hw)
    · cases turn
      · apply (cnf_false φ U T' he).mpr
        intro x hx
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ true h rfl
          ((cnf_false φ U T he).mp hw x hx)
      · obtain ⟨x, hx, hw⟩ := (cnf_true φ U T he).mp hw
        apply (cnf_true φ U T' he).mpr
        refine ⟨x, hx, ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ false ?_ rfl hw⟩
        intro S hs
        simpa only [Finset.union_insert, Finset.insert_union] using
          h (insert x S) (by simpa only [Finset.union_insert, Finset.insert_union] using hs)

theorem cnf_pair_lift (φ : Formula) (U T : Finset (Fin φ.nvars)) (q r : Fin φ.nvars)
    (hqr : q ≠ r) (hq : q ∉ U) (hr : r ∉ U) (turn : Bool)
    (hdom : ∀ S, Satisfied φ (insert r (T ∪ S)) → Satisfied φ (insert q (T ∪ S)))
    (hw : TrueWins φ U (insert r T) turn) :
    TrueWins φ (insert q (insert r U)) T turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T turn with
  | h n ih =>
    have smaller (x : Fin φ.nvars) (hx : x ∈ U) :=
      ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) (U.erase x)
    have hne : insert q (insert r U) ≠ ∅ := Finset.insert_ne_empty _ _
    cases turn
    · apply (cnf_false φ _ T hne).mpr
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hx
      · subst x
        have hr' : r ∈ (insert q (insert r U)).erase q := by simp [hqr, Ne.symm hqr]
        apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨r, hr'⟩)).mpr
        refine ⟨r, hr', ?_⟩
        simpa [hq, hr, hqr, Ne.symm hqr] using hw
      · rcases Finset.mem_insert.mp hx with he | hx
        · subst x
          have hq' : q ∈ (insert q (insert r U)).erase r := by simp [hqr]
          apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨q, hq'⟩)).mpr
          refine ⟨q, hq', ?_⟩
          have hwin := cnf_payoff_mono φ U (insert r T) (insert q T) false
            (fun S hs => by simpa only [Finset.insert_union] using hdom S (by
              simpa only [Finset.insert_union] using hs)) hw
          simpa [Finset.erase_insert_of_ne, hq, hr, hqr, Ne.symm hqr] using hwin
        · have hxq : x ≠ q := fun he => hq (he ▸ hx)
          have hxr : x ≠ r := fun he => hr (he ▸ hx)
          have hw' := (cnf_false φ U (insert r T) (Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩)).mp hw x hx
          have hlift := smaller x hx T (by simp [hq]) (by simp [hr]) true hdom hw' rfl
          simpa [Finset.erase_insert_of_ne, hxq, hxr, Ne.symm hxq, Ne.symm hxr] using hlift
    · by_cases hu : U = ∅
      · subst U
        have hs : Satisfied φ (insert q T) := by
          have hh := (cnf_empty φ (insert r T) true).mp hw
          simpa using hdom ∅ (by simpa using hh)
        apply (cnf_true φ _ _ hne).mpr
        exact ⟨q, Finset.mem_insert_self _ _, cnf_of_satisfied φ _ _ false hs⟩
      · obtain ⟨x, hx, hw'⟩ := (cnf_true φ U (insert r T) hu).mp hw
        have hxq : x ≠ q := fun he => hq (he ▸ hx)
        have hxr : x ≠ r := fun he => hr (he ▸ hx)
        apply (cnf_true φ _ _ hne).mpr
        refine ⟨x, by simp [hx], ?_⟩
        have hd : ∀ S, Satisfied φ (insert r (insert x T ∪ S)) →
            Satisfied φ (insert q (insert x T ∪ S)) := by
          intro S hs
          simpa only [Finset.insert_union, Finset.union_insert] using
            hdom (insert x S) (by simpa only [Finset.insert_union, Finset.union_insert] using hs)
        have hlift := smaller x hx (insert x T) (by simp [hq]) (by simp [hr]) false hd
          (by simpa only [Finset.insert_comm] using hw') rfl
        simpa [Finset.erase_insert_of_ne, hxq, hxr, Ne.symm hxq, Ne.symm hxr] using hlift

theorem two_hitting_vertices (φ : Formula) (U T : Finset (Fin φ.nvars))
    (q r : Fin φ.nvars) (hqr : q ≠ r) (hq : q ∈ U) (hr : r ∈ U)
    (hsq : Satisfied φ (insert q T)) (hsr : Satisfied φ (insert r T)) :
    TrueWins φ U T false := by
  apply (cnf_false φ U T (Finset.nonempty_iff_ne_empty.mp ⟨q, hq⟩)).mpr
  intro x hx
  by_cases he : x = q
  · subst x
    have hr' : r ∈ U.erase q := by simp [hr, Ne.symm hqr]
    apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨r, hr'⟩)).mpr
    exact ⟨r, hr', cnf_of_satisfied φ _ _ false hsr⟩
  · have hq' : q ∈ U.erase x := by simp [hq, Ne.symm he]
    apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨q, hq'⟩)).mpr
    exact ⟨q, hq', cnf_of_satisfied φ _ _ false hsq⟩

theorem reply_with_two_choices (φ : Formula) (U T : Finset (Fin φ.nvars))
    (q r u z : Fin φ.nvars) (hqr : q ≠ r) (hqu : q ≠ u) (hru : r ≠ u)
    (hq : q ∈ U) (hr : r ∈ U) (hu : u ∈ U)
    (hzq : z ≠ q) (hzr : z ≠ r) (hzu : z ≠ u)
    (hsq : Satisfied φ (insert q (insert u T)))
    (hsr : Satisfied φ (insert r (insert u T))) :
    TrueWins φ (U.erase z) T true := by
  have hu' : u ∈ U.erase z := by simp [hu, Ne.symm hzu]
  apply (cnf_true φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨u, hu'⟩)).mpr
  refine ⟨u, hu', two_hitting_vertices φ _ _ q r hqr ?_ ?_ hsq hsr⟩
  · simp [hq, hqu, Ne.symm hzq]
  · simp [hr, hru, Ne.symm hzr]

end Lax689614Proofs

namespace Lax689614Proofs

open Lax689614 PositiveCNF

def PayoffIrrelevant (φ : Formula) (T : Finset (Fin φ.nvars)) (d : Fin φ.nvars) : Prop :=
  ∀ S, Satisfied φ (insert d (T ∪ S)) ↔ Satisfied φ (T ∪ S)

theorem PayoffIrrelevant.after_insert {φ : Formula} {T : Finset (Fin φ.nvars)} {d : Fin φ.nvars}
    (h : PayoffIrrelevant φ T d) (x : Fin φ.nvars) : PayoffIrrelevant φ (insert x T) d := by
  intro S
  simpa only [Finset.insert_union, Finset.union_insert] using h (insert x S)

theorem PayoffIrrelevant.assigned {φ : Formula} {T : Finset (Fin φ.nvars)} {d : Fin φ.nvars}
    (h : PayoffIrrelevant φ T d) (U : Finset (Fin φ.nvars)) (turn : Bool) :
    TrueWins φ U (insert d T) turn ↔ TrueWins φ U T turn := by
  constructor
  · exact cnf_payoff_mono φ U (insert d T) T turn (fun S hs => (h S).mp (by
      simpa only [Finset.insert_union] using hs))
  · exact cnf_mono φ U T (insert d T) turn (Finset.subset_insert _ _)

theorem cnf_ignore_inert (φ : Formula) (U T : Finset (Fin φ.nvars)) (d : Fin φ.nvars)
    (hd : d ∉ U) (h : PayoffIrrelevant φ T d) (turn : Bool) :
    TrueWins φ (insert d U) T turn ↔ TrueWins φ U T turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T turn with
  | h n ih =>
    have smaller (x : Fin φ.nvars) (hx : x ∈ U) :=
      ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) (U.erase x)
    have hne : insert d U ≠ ∅ := Finset.insert_ne_empty _ _
    by_cases he : U = ∅
    · subst U
      rw [cnf_empty]
      cases turn
      · rw [cnf_false φ _ T hne]
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false, forall_eq, Finset.erase_singleton]
        rw [Finset.erase_insert (by simp)]
        exact cnf_empty φ T true
      · rw [cnf_true φ _ T hne]
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false, exists_eq_left, Finset.erase_singleton]
        rw [Finset.erase_insert (by simp), cnf_empty]
        simpa using h ∅
    · cases turn
      · rw [cnf_false φ _ T hne, cnf_false φ U T he]
        constructor
        · intro hw x hx
          have hxd : x ≠ d := fun hh => hd (hh ▸ hx)
          have ht := hw x (Finset.mem_insert_of_mem hx)
          rw [Finset.erase_insert_of_ne (Ne.symm hxd)] at ht
          exact (smaller x hx T (by simp [hd]) h true rfl).mp ht
        · intro hw x hx
          rcases Finset.mem_insert.mp hx with hxd | hx
          · subst x
            rw [Finset.erase_insert hd]
            exact (cnf_strategy_stealing φ U T).2.2 ((cnf_false φ U T he).mpr hw)
          · have hxd : x ≠ d := fun hh => hd (hh ▸ hx)
            rw [Finset.erase_insert_of_ne (Ne.symm hxd)]
            exact (smaller x hx T (by simp [hd]) h true rfl).mpr (hw x hx)
      · rw [cnf_true φ _ T hne, cnf_true φ U T he]
        constructor
        · rintro ⟨x, hx, hw⟩
          rcases Finset.mem_insert.mp hx with hxd | hx
          · subst x
            rw [Finset.erase_insert hd] at hw
            have hh := (h.assigned U false).mp hw
            exact (cnf_true φ U T he).mp ((cnf_strategy_stealing φ U T).2.2 hh)
          · have hxd : x ≠ d := fun hh => hd (hh ▸ hx)
            rw [Finset.erase_insert_of_ne (Ne.symm hxd)] at hw
            exact ⟨x, hx, (smaller x hx (insert x T) (by simp [hd]) (h.after_insert x) false rfl).mp hw⟩
        · rintro ⟨x, hx, hw⟩
          have hxd : x ≠ d := fun hh => hd (hh ▸ hx)
          refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
          rw [Finset.erase_insert_of_ne (Ne.symm hxd)]
          exact (smaller x hx (insert x T) (by simp [hd]) (h.after_insert x) false rfl).mpr hw

theorem irrelevant_of_hit_clauses (φ : Formula) (T : Finset (Fin φ.nvars)) (d : Fin φ.nvars)
    (h : ∀ C ∈ φ.clauses, d ∈ C → ∃ x ∈ C, x ∈ T) : PayoffIrrelevant φ T d := by
  intro S
  constructor
  · intro hs C hC
    obtain ⟨x, hx, ht⟩ := hs C hC
    rcases Finset.mem_insert.mp ht with rfl | ht
    · obtain ⟨y, hy, hyT⟩ := h C hC hx
      exact ⟨y, hy, Finset.mem_union_left _ hyT⟩
    · exact ⟨x, hx, ht⟩
  · exact satisfied_mono φ (Finset.subset_insert _ _)

end Lax689614Proofs

namespace Lax689614Proofs

open Lax689614 PositiveCNF

theorem cnf_pair_eliminate_false (φ : Formula) (U T : Finset (Fin φ.nvars)) (q r : Fin φ.nvars)
    (hqr : q ≠ r) (hq : q ∉ U) (hr : r ∉ U)
    (ht : ClauseThreat φ (insert q (insert r U)) T {q, r})
    (hdom : ∀ S, Satisfied φ (insert r (T ∪ S)) → Satisfied φ (insert q (T ∪ S))) :
    TrueWins φ (insert q (insert r U)) T false ↔ TrueWins φ U (insert r T) false := by
  refine ⟨?_, cnf_pair_lift φ U T q r hqr hq hr false hdom⟩
  intro hw
  have hq' : q ∈ insert q (insert r U) := Finset.mem_insert_self _ _
  have child := (cnf_false φ _ T (Finset.insert_ne_empty _ _)).mp hw q hq'
  have hs : ClauseThreat φ ((insert q (insert r U)).erase q) T {r} := by
    simpa [hqr, Ne.symm hqr] using ht.assignFalse q
  have hnext := hs.forced_true.mp child
  simpa [hq, hr, hqr, Ne.symm hqr] using hnext

theorem dominates_of_clauses (φ : Formula) (T : Finset (Fin φ.nvars)) (q r : Fin φ.nvars)
    (h : ∀ C ∈ φ.clauses, r ∈ C → q ∈ C ∨ ∃ i ∈ C, i ∈ T) :
    ∀ S, Satisfied φ (insert r (T ∪ S)) → Satisfied φ (insert q (T ∪ S)) := by
  intro S hs C hC
  obtain ⟨i, hi, ht⟩ := hs C hC
  rcases Finset.mem_insert.mp ht with he | ht
  · subst i
    rcases h C hC hi with hq | ⟨j, hj, hjT⟩
    · exact ⟨q, hq, Finset.mem_insert_self _ _⟩
    · exact ⟨j, hj, Finset.mem_insert_of_mem (Finset.mem_union_left _ hjT)⟩
  · exact ⟨i, hi, Finset.mem_insert_of_mem ht⟩

theorem restore_two {α : Type} [DecidableEq α] (U : Finset α) (q r : α)
    (hq : q ∈ U) (hr : r ∈ U) : insert q (insert r ((U.erase q).erase r)) = U := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hxq : x = q <;> by_cases hxr : x = r <;> aesop

theorem cnf_pair_eliminate (φ : Formula) (U T : Finset (Fin φ.nvars)) (q r : Fin φ.nvars)
    (hqr : q ≠ r) (hq : q ∈ U) (hr : r ∈ U) (ht : ClauseThreat φ U T {q, r})
    (hdom : ∀ S, Satisfied φ (insert r (T ∪ S)) → Satisfied φ (insert q (T ∪ S))) :
    TrueWins φ U T false ↔ TrueWins φ ((U.erase q).erase r) (insert r T) false := by
  have he := restore_two U q r hq hr
  have hpair := cnf_pair_eliminate_false φ ((U.erase q).erase r) T q r hqr
    (by simp) (by simp) (by simpa only [he] using ht) hdom
  simpa only [he] using hpair

theorem three_pairs_choice (φ : Formula) (U T : Finset (Fin φ.nvars))
    (q r qp rp : Fin φ.nvars) (hqr : q ≠ r) (hqqp : q ≠ qp)
    (hrrp : r ≠ rp) (hqprp : qp ≠ rp)
    (h₁ : ClauseThreat φ U T {q, r}) (h₂ : ClauseThreat φ U T {q, rp})
    (h₃ : ClauseThreat φ U T {qp, r}) :
    TrueWins φ U T true ↔
      TrueWins φ (U.erase q) (insert q T) false ∨
      TrueWins φ (U.erase r) (insert r T) false := by
  have hq : q ∈ U := h₁.subset (by simp)
  have hr : r ∈ U := h₁.subset (by simp)
  rw [cnf_true φ U T (Finset.nonempty_iff_ne_empty.mp ⟨q, hq⟩)]
  constructor
  · rintro ⟨x, hx, hw⟩
    by_cases hxq : x = q
    · exact Or.inl (by simpa [hxq] using hw)
    by_cases hxr : x = r
    · exact Or.inr (by simpa [hxr] using hw)
    by_cases hxrp : x = rp
    · have ha := h₁.assignTrue x hx (by simp [hxq, hxr])
      have hb := h₃.assignTrue x hx (by simp [hxrp, Ne.symm hqprp, Ne.symm hrrp])
      have hr' : r ∈ U.erase x := by simp [hr, Ne.symm hxr]
      have child := (cnf_false φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨r, hr'⟩)).mp hw r hr'
      have ha' : ClauseThreat φ ((U.erase x).erase r) (insert x T) {q} := by
        simpa [Finset.erase_insert_of_ne, hqr, Ne.symm hqr] using ha.assignFalse r
      have hb' : ClauseThreat φ ((U.erase x).erase r) (insert x T) {qp} := by
        have hqp : qp ≠ r := by
          intro he
          subst qp
          have hex : ClauseThreat φ (U.erase x) (insert x T) {r} := by simpa using hb
          exact hex.singleton_false_loses hw
        simpa [Finset.erase_insert_of_ne, hqp, Ne.symm hqp] using hb.assignFalse r
      exact (two_singletons_lose ha' hb' hqqp child).elim
    · have ha := h₁.assignTrue x hx (by simp [hxq, hxr])
      have hb := h₂.assignTrue x hx (by simp [hxq, hxrp])
      have hq' : q ∈ U.erase x := by simp [hq, Ne.symm hxq]
      have child := (cnf_false φ _ _ (Finset.nonempty_iff_ne_empty.mp ⟨q, hq'⟩)).mp hw q hq'
      have ha' : ClauseThreat φ ((U.erase x).erase q) (insert x T) {r} := by
        simpa [hqr, Ne.symm hqr] using ha.assignFalse q
      have hb' : ClauseThreat φ ((U.erase x).erase q) (insert x T) {rp} := by
        have hrp : rp ≠ q := by
          intro he
          subst rp
          have hex : ClauseThreat φ (U.erase x) (insert x T) {q} := by simpa using hb
          exact hex.singleton_false_loses hw
        simpa [hrp, Ne.symm hrp] using hb.assignFalse q
      exact (two_singletons_lose ha' hb' hrrp child).elim
  · rintro (hw | hw)
    · exact ⟨q, hq, hw⟩
    · exact ⟨r, hr, hw⟩

end Lax689614Proofs

namespace Lax689614Proofs

open Lax689614 PositiveCNF

theorem cnf_payoff_congr_on (n : ℕ) (cs ds : List (Finset (Fin n)))
    (U T T' : Finset (Fin n)) (turn : Bool)
    (h : ∀ S ⊆ U, Satisfied ⟨n, cs⟩ (T ∪ S) ↔ Satisfied ⟨n, ds⟩ (T' ∪ S)) :
    TrueWins ⟨n, cs⟩ U T turn ↔ TrueWins ⟨n, ds⟩ U T' turn := by
  induction hn : U.card using Nat.strong_induction_on generalizing U T T' turn with
  | h m ih =>
    by_cases he : U = ∅
    · subst U
      rw [cnf_empty, cnf_empty]
      simpa using h ∅ (Finset.empty_subset _)
    · cases turn
      · rw [cnf_false _ _ _ he, cnf_false _ _ _ he]
        apply forall_congr'; intro x
        apply forall_congr'; intro hx
        exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ true
          (fun S hS => h S (hS.trans (Finset.erase_subset _ _))) rfl
      · rw [cnf_true _ _ _ he, cnf_true _ _ _ he]
        apply exists_congr; intro x
        apply and_congr_right; intro hx
        apply ih _ (hn ▸ Finset.card_erase_lt_of_mem hx) _ _ _ false ?_ rfl
        intro S hS
        have hi : insert x S ⊆ U := Finset.insert_subset hx (hS.trans (Finset.erase_subset _ _))
        simpa only [Finset.insert_union, Finset.union_insert] using h (insert x S) hi

end Lax689614Proofs

end

section

set_option backward.isDefEq.respectTransparency false

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

inductive Vertex where
  | x (value : Bool)
  | u
  | up
  | e
  | y (value : Bool)
  | yp (value : Bool)
  deriving DecidableEq, Fintype

def Vertex.isLiteral : Vertex → Bool
  | Vertex.x _ | Vertex.y _ => true
  | _ => false

def localClauses : List (Finset Vertex) :=
  [{Vertex.x false, Vertex.x true}, {Vertex.x false, Vertex.u, Vertex.up}, {Vertex.x true, Vertex.u, Vertex.up},
    {Vertex.x false, Vertex.u, Vertex.e, Vertex.y false, Vertex.y true}, {Vertex.x true, Vertex.u, Vertex.e, Vertex.y false, Vertex.y true},
    {Vertex.x false, Vertex.u, Vertex.e, Vertex.y false, Vertex.yp true}, {Vertex.x true, Vertex.u, Vertex.e, Vertex.y false, Vertex.yp true},
    {Vertex.x false, Vertex.u, Vertex.e, Vertex.yp false, Vertex.y true}, {Vertex.x true, Vertex.u, Vertex.e, Vertex.yp false, Vertex.y true}]

structure RoundData (n : ℕ) where
  label : Vertex → Fin n
  injective : Function.Injective label
  tail : List (Finset (Fin n))
  tail_literals : ∀ C ∈ tail, ∀ v, label v ∈ C → v.isLiteral = true

def RoundData.formula {n : ℕ} (d : RoundData n) : Formula :=
  ⟨n, localClauses.map (Finset.image d.label) ++
    d.tail.map (fun C => insert (d.label Vertex.u) (insert (d.label Vertex.e) C))⟩

def RoundData.remaining {n : ℕ} (d : RoundData n) (U : Finset (Fin n)) (P : Finset Vertex) :
    Finset (Fin n) := U \ P.image d.label

def RoundData.claimed {n : ℕ} (d : RoundData n) (T : Finset (Fin n)) (Q : Finset Vertex) :
    Finset (Fin n) := T ∪ Q.image d.label

def RoundData.Win {n : ℕ} (d : RoundData n) (U T : Finset (Fin n)) (P Q : Finset Vertex)
    (turn : Bool) : Prop := TrueWins d.formula (d.remaining U P) (d.claimed T Q) turn

theorem RoundData.label_eq {n : ℕ} (d : RoundData n) (v w : Vertex) :
    d.label v = d.label w ↔ v = w := d.injective.eq_iff

theorem RoundData.mem_image {n : ℕ} (d : RoundData n) (C : Finset Vertex) (v : Vertex) :
    d.label v ∈ C.image d.label ↔ v ∈ C := by
  simp [Finset.mem_image, d.injective.eq_iff]

theorem RoundData.remaining_mem {n : ℕ} (d : RoundData n) (U : Finset (Fin n))
    (P : Finset Vertex) (v : Vertex) (hv : d.label v ∈ U) :
    d.label v ∈ d.remaining U P ↔ v ∉ P := by
  simp [RoundData.remaining, hv, Finset.mem_image, d.injective.eq_iff]

theorem RoundData.claimed_mem {n : ℕ} (d : RoundData n) (T : Finset (Fin n))
    (Q : Finset Vertex) (v : Vertex) (hv : d.label v ∉ T) :
    d.label v ∈ d.claimed T Q ↔ v ∈ Q := by
  simp [RoundData.claimed, hv, Finset.mem_image, d.injective.eq_iff]

theorem RoundData.remaining_erase {n : ℕ} (d : RoundData n) (U : Finset (Fin n))
    (P : Finset Vertex) (v : Vertex) :
    (d.remaining U P).erase (d.label v) = d.remaining U (insert v P) := by
  ext i; simp [RoundData.remaining, and_comm, and_left_comm, and_assoc]

theorem RoundData.claimed_insert {n : ℕ} (d : RoundData n) (T : Finset (Fin n))
    (Q : Finset Vertex) (v : Vertex) :
    insert (d.label v) (d.claimed T Q) = d.claimed T (insert v Q) := by
  ext i; simp [RoundData.claimed, or_comm, or_left_comm, or_assoc]

theorem RoundData.local_mem {n : ℕ} (d : RoundData n) (C : Finset Vertex) (hC : C ∈ localClauses) :
    C.image d.label ∈ d.formula.clauses := by
  simp only [RoundData.formula, List.mem_append, List.mem_map]
  exact Or.inl ⟨C, hC, rfl⟩

theorem RoundData.local_threat {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (P Q C : Finset Vertex) (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T)
    (hC : C ∈ localClauses) (hCQ : Disjoint C Q) :
    ClauseThreat d.formula (d.remaining U P) (d.claimed T Q) ((C \ P).image d.label) := by
  refine ⟨C.image d.label, d.local_mem C hC, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hq := (d.claimed_mem T Q v (hT v)).mp ht
    exact Finset.disjoint_left.mp hCQ hv hq
  · ext i
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hp⟩
      exact ⟨v, ⟨hv, (d.remaining_mem U P v (hU v)).mp hp⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hp⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, (d.remaining_mem U P v (hU v)).mpr hp⟩

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

theorem RoundData.control_not_tail {n : ℕ} (d : RoundData n) (C : Finset (Fin n))
    (hC : C ∈ d.tail) (v : Vertex) (hv : v.isLiteral = false) : d.label v ∉ C := by
  intro h
  have hh := d.tail_literals C hC v h
  simp [hv] at hh

theorem RoundData.prime_implies_opposite {n : ℕ} (d : RoundData n) (b : Bool)
    (C : Finset (Fin n)) (hC : C ∈ d.formula.clauses) (hp : d.label (Vertex.yp b) ∈ C) :
    d.label (Vertex.y (!b)) ∈ C := by
  have hlocal : ∀ K ∈ localClauses, Vertex.yp b ∈ K → Vertex.y (!b) ∈ K := by
    cases b <;> simp [localClauses]
  rcases List.mem_append.mp hC with hC | hC
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    exact (d.mem_image K _).mpr (hlocal K hK ((d.mem_image K _).mp hp))
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    have hk : d.label (Vertex.yp b) ∈ K := by
      simpa [Finset.mem_insert, d.label_eq] using hp
    exact (d.control_not_tail K hK (Vertex.yp b) rfl hk).elim

theorem RoundData.prime_dominance {n : ℕ} (d : RoundData n) (T : Finset (Fin n)) (b : Bool) :
    ∀ S, Satisfied d.formula (insert (d.label (Vertex.yp b)) (T ∪ S)) →
      Satisfied d.formula (insert (d.label (Vertex.y (!b))) (T ∪ S)) :=
  dominates_of_clauses d.formula T _ _ (fun C hC hp => Or.inl (d.prime_implies_opposite b C hC hp))

theorem RoundData.unused_prime_irrelevant {n : ℕ} (d : RoundData n) (T : Finset (Fin n))
    (b : Bool) (hb : d.label (Vertex.y b) ∈ T) : PayoffIrrelevant d.formula T (d.label (Vertex.yp (!b))) := by
  apply irrelevant_of_hit_clauses
  intro C hC hp
  have hy := d.prime_implies_opposite (!b) C hC hp
  simp only [Bool.not_not] at hy
  exact ⟨d.label (Vertex.y b), hy, hb⟩

theorem RoundData.common_from_local {n : ℕ} (d : RoundData n) (T : Finset (Fin n))
    (Q : Finset Vertex) (v : Vertex) (hv : v = Vertex.u ∨ v = Vertex.e)
    (hlocal : ∀ C ∈ localClauses, (∃ j ∈ C, j ∈ Q) ∨ v ∈ C) :
    ∀ C ∈ d.formula.clauses, (∃ i ∈ C, i ∈ d.claimed T Q) ∨ d.label v ∈ C := by
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    rcases hlocal K hK with ⟨j, hj, hQ⟩ | hvK
    · exact Or.inl ⟨d.label j, (d.mem_image K j).mpr hj,
        Finset.mem_union_right T ((d.mem_image Q j).mpr hQ)⟩
    · exact Or.inr ((d.mem_image K v).mpr hvK)
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    rcases hv with rfl | rfl <;> exact Or.inr (by simp)

theorem RoundData.win_true_move {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (P Q : Finset Vertex) (v : Vertex) (hU : d.label v ∈ U) (hv : v ∉ P)
    (hw : d.Win U T (insert v P) (insert v Q) false) : d.Win U T P Q true := by
  have hm := (d.remaining_mem U P v hU).mpr hv
  apply (cnf_true d.formula _ _ (Finset.nonempty_iff_ne_empty.mp ⟨d.label v, hm⟩)).mpr
  refine ⟨d.label v, hm, ?_⟩
  rw [d.remaining_erase, d.claimed_insert]
  exact hw

theorem RoundData.win_false_move {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (P Q : Finset Vertex) (v : Vertex) (hU : d.label v ∈ U) (hv : v ∉ P)
    (hw : d.Win U T P Q false) : d.Win U T (insert v P) Q true := by
  have hm := (d.remaining_mem U P v hU).mpr hv
  have hc := (cnf_false d.formula _ _ (Finset.nonempty_iff_ne_empty.mp ⟨d.label v, hm⟩)).mp hw _ hm
  rwa [d.remaining_erase] at hc

theorem RoundData.win_forced_true {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (P Q : Finset Vertex) (v : Vertex)
    (ht : ClauseThreat d.formula (d.remaining U P) (d.claimed T Q) {d.label v}) :
    d.Win U T P Q true ↔ d.Win U T (insert v P) (insert v Q) false := by
  change TrueWins d.formula _ _ true ↔ _
  rw [ht.forced_true, d.remaining_erase, d.claimed_insert]
  rfl

theorem RoundData.win_common_false {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (P Q : Finset Vertex) (v : Vertex) (hU : d.label v ∈ U) (hv : v ∉ P)
    (hc : ∀ C ∈ d.formula.clauses, (∃ i ∈ C, i ∈ d.claimed T Q) ∨ d.label v ∈ C) :
    d.Win U T P Q false ↔ d.Win U T (insert v P) Q true := by
  change TrueWins d.formula _ _ false ↔ _
  rw [common_vertex_forced_false d.formula _ _ (d.label v)
    ((d.remaining_mem U P v hU).mpr hv) hc, d.remaining_erase]
  rfl

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

def xPlayed : Finset Vertex := {Vertex.x false, Vertex.x true}
def beforeUp : Finset Vertex := insert Vertex.u xPlayed
def beforeE : Finset Vertex := insert Vertex.up beforeUp
def beforeY : Finset Vertex := insert Vertex.e beforeE
def trueBeforeY (b : Bool) : Finset Vertex := {Vertex.x b, Vertex.up}

theorem RoundData.x_response {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) (b : Bool) :
    d.Win U T {Vertex.x (!b)} ∅ true ↔ d.Win U T xPlayed {Vertex.x b} false := by
  have ht := d.local_threat U T {Vertex.x (!b)} ∅ {Vertex.x false, Vertex.x true} hU hT
    (by decide) (by simp)
  have he : (({Vertex.x false, Vertex.x true} : Finset Vertex) \ {Vertex.x (!b)}) = {Vertex.x b} := by cases b <;> decide
  rw [he] at ht
  simp only [Finset.image_singleton] at ht
  have hh := d.win_forced_true U T _ _ _ ht
  have hp : insert (Vertex.x b) {Vertex.x (!b)} = xPlayed := by cases b <;> decide
  simpa only [hp, Finset.insert_empty] using hh

theorem RoundData.normal_after_x {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) (b : Bool) :
    d.Win U T xPlayed {Vertex.x b} false ↔ d.Win U T beforeY (trueBeforeY b) true := by
  have hu := d.win_common_false U T xPlayed {Vertex.x b} Vertex.u (hU Vertex.u) (by decide)
    (d.common_from_local T {Vertex.x b} Vertex.u (Or.inl rfl) (by cases b <;> simp [localClauses]))
  have ht := d.local_threat U T beforeUp {Vertex.x b} {Vertex.x (!b), Vertex.u, Vertex.up} hU hT
    (by cases b <;> decide) (by cases b <;> decide)
  have hdiff : ({Vertex.x (!b), Vertex.u, Vertex.up} \ beforeUp) = {Vertex.up} := by cases b <;> decide
  rw [hdiff] at ht
  simp only [Finset.image_singleton] at ht
  have hup := d.win_forced_true U T _ _ _ ht
  have hQ : insert Vertex.up {Vertex.x b} = trueBeforeY b := by ext v; simp [trueBeforeY, or_comm]
  rw [hQ] at hup
  have he := d.win_common_false U T beforeE (trueBeforeY b) Vertex.e (hU Vertex.e) (by decide)
    (d.common_from_local T (trueBeforeY b) Vertex.e (Or.inr rfl)
      (by cases b <;> simp [localClauses, trueBeforeY]))
  exact hu.trans (hup.trans he)

theorem RoundData.y_choice {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) (b : Bool) :
    d.Win U T beforeY (trueBeforeY b) true ↔
      ∃ c : Bool, d.Win U T (insert (Vertex.y c) beforeY) (insert (Vertex.y c) (trueBeforeY b)) false := by
  have h₁ := d.local_threat U T beforeY (trueBeforeY b)
    {Vertex.x (!b), Vertex.u, Vertex.e, Vertex.y false, Vertex.y true} hU hT
    (by cases b <;> decide) (by cases b <;> decide)
  have h₂ := d.local_threat U T beforeY (trueBeforeY b)
    {Vertex.x (!b), Vertex.u, Vertex.e, Vertex.y false, Vertex.yp true} hU hT
    (by cases b <;> decide) (by cases b <;> decide)
  have h₃ := d.local_threat U T beforeY (trueBeforeY b)
    {Vertex.x (!b), Vertex.u, Vertex.e, Vertex.yp false, Vertex.y true} hU hT
    (by cases b <;> decide) (by cases b <;> decide)
  have hd₁ : ({Vertex.x (!b), Vertex.u, Vertex.e, Vertex.y false, Vertex.y true} \ beforeY) = {Vertex.y false, Vertex.y true} := by cases b <;> decide
  have hd₂ : ({Vertex.x (!b), Vertex.u, Vertex.e, Vertex.y false, Vertex.yp true} \ beforeY) = {Vertex.y false, Vertex.yp true} := by cases b <;> decide
  have hd₃ : ({Vertex.x (!b), Vertex.u, Vertex.e, Vertex.yp false, Vertex.y true} \ beforeY) = {Vertex.yp false, Vertex.y true} := by cases b <;> decide
  rw [hd₁] at h₁
  rw [hd₂] at h₂
  rw [hd₃] at h₃
  simp only [Finset.image_insert, Finset.image_singleton] at h₁ h₂ h₃
  have hh := three_pairs_choice d.formula _ _ _ _ _ _
    (by simp [d.label_eq]) (by simp [d.label_eq]) (by simp [d.label_eq]) (by simp [d.label_eq]) h₁ h₂ h₃
  simp only [d.remaining_erase, d.claimed_insert] at hh
  exact hh.trans (by simp only [Bool.exists_bool]; rfl)

theorem RoundData.y_response_pair {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) (b c : Bool) :
    d.Win U T (insert (Vertex.y c) beforeY) (insert (Vertex.y c) (trueBeforeY b)) false ↔
      d.Win U T (insert (Vertex.yp c) (insert (Vertex.y (!c)) (insert (Vertex.y c) beforeY)))
        (insert (Vertex.yp c) (insert (Vertex.y c) (trueBeforeY b))) false := by
  let P := insert (Vertex.y c) beforeY
  let Q := insert (Vertex.y c) (trueBeforeY b)
  have ht := d.local_threat U T P Q {Vertex.x (!b), Vertex.u, Vertex.e, Vertex.yp c, Vertex.y (!c)} hU hT
    (by cases b <;> cases c <;> decide) (by cases b <;> cases c <;> decide)
  have hdiff : ({Vertex.x (!b), Vertex.u, Vertex.e, Vertex.yp c, Vertex.y (!c)} \ P) = {Vertex.y (!c), Vertex.yp c} := by
    cases b <;> cases c <;> decide
  rw [hdiff] at ht
  simp only [Finset.image_insert, Finset.image_singleton] at ht
  have hq := (d.remaining_mem U P (Vertex.y (!c)) (hU _)).mpr (by cases c <;> decide)
  have hr := (d.remaining_mem U P (Vertex.yp c) (hU _)).mpr (by cases c <;> decide)
  have hh := cnf_pair_eliminate d.formula _ _ _ _ (by simp [d.label_eq]) hq hr ht
    (d.prime_dominance (d.claimed T Q) c)
  simpa only [d.remaining_erase, d.claimed_insert, RoundData.Win, P, Q] using hh

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

theorem RoundData.satisfied_from_named {n : ℕ} (d : RoundData n) (T : Finset (Fin n))
    (Q : Finset Vertex) (hc : Vertex.u ∈ Q ∨ Vertex.e ∈ Q)
    (hl : ∀ C ∈ localClauses, ∃ v ∈ C, v ∈ Q) : Satisfied d.formula (d.claimed T Q) := by
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    obtain ⟨v, hv, hQ⟩ := hl K hK
    exact ⟨d.label v, (d.mem_image K v).mpr hv,
      Finset.mem_union_right T ((d.mem_image Q v).mpr hQ)⟩
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    rcases hc with hu | he
    · exact ⟨d.label Vertex.u, by simp, Finset.mem_union_right T ((d.mem_image Q Vertex.u).mpr hu)⟩
    · exact ⟨d.label Vertex.e, by simp, Finset.mem_union_right T ((d.mem_image Q Vertex.e).mpr he)⟩

theorem RoundData.up_dominance {n : ℕ} (d : RoundData n) (T : Finset (Fin n)) (b : Bool) :
    ∀ S, Satisfied d.formula (insert (d.label Vertex.up) (d.claimed T {Vertex.x b} ∪ S)) →
      Satisfied d.formula (insert (d.label (Vertex.x (!b))) (d.claimed T {Vertex.x b} ∪ S)) := by
  apply dominates_of_clauses
  intro C hC hup
  rcases List.mem_append.mp hC with hC | hC
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    have hv := (d.mem_image K Vertex.up).mp hup
    have hl : ∀ C ∈ localClauses, Vertex.up ∈ C → Vertex.x (!b) ∈ C ∨ Vertex.x b ∈ C := by
      cases b <;> simp [localClauses]
    rcases hl K hK hv with hq | hx
    · exact Or.inl ((d.mem_image K _).mpr hq)
    · exact Or.inr ⟨d.label (Vertex.x b), (d.mem_image K _).mpr hx,
        Finset.mem_union_right T (by simp)⟩
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    have hk : d.label Vertex.up ∈ K := by simpa [d.label_eq] using hup
    exact (d.control_not_tail K hK Vertex.up rfl hk).elim

theorem RoundData.win_pair_lift {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (P Q : Finset Vertex) (q r : Vertex) (turn : Bool) (hqr : q ≠ r)
    (hqU : d.label q ∈ U) (hrU : d.label r ∈ U) (hqP : q ∉ P) (hrP : r ∉ P)
    (hdom : ∀ S, Satisfied d.formula (insert (d.label r) (d.claimed T Q ∪ S)) →
      Satisfied d.formula (insert (d.label q) (d.claimed T Q ∪ S)))
    (hw : d.Win U T (insert r (insert q P)) (insert r Q) turn) : d.Win U T P Q turn := by
  have hq := (d.remaining_mem U P q hqU).mpr hqP
  have hr := (d.remaining_mem U P r hrU).mpr hrP
  let core := ((d.remaining U P).erase (d.label q)).erase (d.label r)
  have hh : TrueWins d.formula core (insert (d.label r) (d.claimed T Q)) turn := by
    simpa only [core, d.remaining_erase, d.claimed_insert, RoundData.Win] using hw
  have hlift := cnf_pair_lift d.formula core (d.claimed T Q) (d.label q) (d.label r)
    (by simpa [d.label_eq] using hqr) (by simp [core]) (by simp [core]) turn hdom hh
  simpa only [core, restore_two _ _ _ hq hr, RoundData.Win] using hlift

theorem RoundData.opening_outside_loses {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (z : Fin n)
    (hz₀ : z ≠ d.label (Vertex.x false)) (hz₁ : z ≠ d.label (Vertex.x true)) (hzu : z ≠ d.label Vertex.u) :
    TrueWins d.formula (U.erase z) T true := by
  apply reply_with_two_choices d.formula U T (d.label (Vertex.x false)) (d.label (Vertex.x true)) (d.label Vertex.u) z
    (by simp [d.label_eq]) (by simp [d.label_eq]) (by simp [d.label_eq])
    (hU _) (hU _) (hU _) hz₀ hz₁ hzu
  all_goals
    have he : T = d.claimed T ∅ := by simp [RoundData.claimed]
    rw [he, d.claimed_insert, d.claimed_insert]
    apply d.satisfied_from_named
    · simp
    · simp [localClauses]

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

theorem RoundData.both_x_before_y {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (b : Bool) (hw : d.Win U T beforeY (trueBeforeY b) true) : d.Win U T beforeY xPlayed true := by
  have hin : d.claimed T (trueBeforeY b) = insert (d.label Vertex.up) (d.claimed T {Vertex.x b}) := by
    rw [d.claimed_insert]
    congr 1; ext v; simp [trueBeforeY, or_comm]
  have hout : d.claimed T xPlayed = insert (d.label (Vertex.x (!b))) (d.claimed T {Vertex.x b}) := by
    rw [d.claimed_insert]
    congr 1; cases b <;> decide
  change TrueWins d.formula (d.remaining U beforeY) _ true at hw ⊢
  rw [hin] at hw
  rw [hout]
  apply cnf_payoff_mono d.formula _ _ _ true ?_ hw
  intro S hs
  simpa only [Finset.insert_union] using d.up_dominance T b S (by
    simpa only [Finset.insert_union] using hs)

theorem RoundData.u_then_x {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) (b : Bool)
    (hY : d.Win U T beforeY (trueBeforeY b) true) : d.Win U T {Vertex.u, Vertex.x b} {Vertex.x b} false := by
  let P : Finset Vertex := {Vertex.u, Vertex.x b}
  let Q : Finset Vertex := {Vertex.x b}
  have hq : d.label (Vertex.x (!b)) ∈ d.remaining U P :=
    (d.remaining_mem U P _ (hU _)).mpr (by cases b <;> decide)
  have hup : d.label Vertex.up ∈ d.remaining U P := (d.remaining_mem U P _ (hU _)).mpr (by simp [P])
  have he : d.label Vertex.e ∈ d.remaining U P := (d.remaining_mem U P _ (hU _)).mpr (by simp [P])
  apply (cnf_false d.formula _ _ (Finset.nonempty_iff_ne_empty.mp ⟨d.label Vertex.e, he⟩)).mpr
  intro z hz
  by_cases hzq : z = d.label (Vertex.x (!b))
  · subst z
    rw [d.remaining_erase]
    have hp : insert (Vertex.x (!b)) P = beforeUp := by cases b <;> decide
    rw [hp]
    have hnormal := (d.normal_after_x U T hU hT b).mpr hY
    exact d.win_false_move U T xPlayed {Vertex.x b} Vertex.u (hU _) (by decide) hnormal
  by_cases hzup : z = d.label Vertex.up
  · subst z
    rw [d.remaining_erase]
    have hboth := d.both_x_before_y U T b hY
    have hcommon := d.win_common_false U T beforeE xPlayed Vertex.e (hU _) (by decide)
      (d.common_from_local T xPlayed Vertex.e (Or.inr rfl) (by simp [localClauses, xPlayed]))
    have hwin := hcommon.mpr hboth
    have hp : insert (Vertex.x (!b)) (insert Vertex.up P) = beforeE := by cases b <;> decide
    have hQ : insert (Vertex.x (!b)) Q = xPlayed := by cases b <;> decide
    apply d.win_true_move U T (insert Vertex.up P) Q (Vertex.x (!b)) (hU _) (by cases b <;> decide)
    simpa only [hp, hQ] using hwin
  by_cases hze : z = d.label Vertex.e
  · subst z
    rw [d.remaining_erase]
    have hp : insert Vertex.up (insert (Vertex.x (!b)) (insert Vertex.e P)) = beforeY := by cases b <;> decide
    have hQ : insert Vertex.up Q = trueBeforeY b := by ext v; simp [Q, trueBeforeY, or_comm]
    apply d.win_pair_lift U T (insert Vertex.e P) Q (Vertex.x (!b)) Vertex.up true (by simp)
      (hU _) (hU _) (by cases b <;> decide) (by simp [P]) (d.up_dominance T b)
    simpa only [hp, hQ] using hY
  · apply reply_with_two_choices d.formula (d.remaining U P) (d.claimed T Q)
      (d.label (Vertex.x (!b))) (d.label Vertex.up) (d.label Vertex.e) z
      (by simp [d.label_eq]) (by simp [d.label_eq]) (by simp [d.label_eq]) hq hup he hzq hzup hze
    all_goals
      rw [d.claimed_insert, d.claimed_insert]
      apply d.satisfied_from_named
      · simp
      · cases b <;> simp [localClauses, Q]

theorem RoundData.u_opening {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T)
    (hY : d.Win U T beforeY (trueBeforeY false) true) : d.Win U T {Vertex.u} ∅ true := by
  apply d.win_true_move U T {Vertex.u} ∅ (Vertex.x false) (hU _) (by decide)
  have hw := d.u_then_x U T hU hT false hY
  simpa only [Finset.insert_empty, Finset.pair_comm] using hw

theorem RoundData.opening_iff {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) :
    d.Win U T ∅ ∅ false ↔ ∀ b : Bool, d.Win U T beforeY (trueBeforeY b) true := by
  constructor
  · intro hw b
    have hx := d.win_false_move U T ∅ ∅ (Vertex.x (!b)) (hU _) (by simp) hw
    exact (d.normal_after_x U T hU hT b).mp ((d.x_response U T hU hT b).mp hx)
  · intro h
    have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨d.label Vertex.u, hU Vertex.u⟩
    have hh : TrueWins d.formula U T false := by
      apply (cnf_false d.formula U T hne).mpr
      intro z hz
      by_cases h₀ : z = d.label (Vertex.x false)
      · subst z
        have hw := (d.x_response U T hU hT true).mpr ((d.normal_after_x U T hU hT true).mpr (h true))
        simpa [RoundData.Win, RoundData.remaining, RoundData.claimed, Finset.sdiff_singleton_eq_erase] using hw
      by_cases h₁ : z = d.label (Vertex.x true)
      · subst z
        have hw := (d.x_response U T hU hT false).mpr ((d.normal_after_x U T hU hT false).mpr (h false))
        simpa [RoundData.Win, RoundData.remaining, RoundData.claimed, Finset.sdiff_singleton_eq_erase] using hw
      by_cases hu : z = d.label Vertex.u
      · subst z
        simpa [RoundData.Win, RoundData.remaining, RoundData.claimed, Finset.sdiff_singleton_eq_erase] using
          d.u_opening U T hU hT (h false)
      · exact d.opening_outside_loses U T hU z h₀ h₁ hu
    simpa [RoundData.Win, RoundData.remaining, RoundData.claimed] using hh

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

def donePlayed (c : Bool) : Finset Vertex :=
  insert (Vertex.yp c) (insert (Vertex.y (!c)) (insert (Vertex.y c) beforeY))

def doneTrue (b c : Bool) : Finset Vertex :=
  insert (Vertex.yp c) (insert (Vertex.y c) (trueBeforeY b))

def literalsOf (Q : Finset Vertex) : Finset Vertex := Q.filter (fun v => v.isLiteral = true)

theorem RoundData.tail_hit {n : ℕ} (d : RoundData n) (B : Finset (Fin n)) (Q : Finset Vertex)
    (C : Finset (Fin n)) (hC : C ∈ d.tail) :
    (∃ i ∈ C, i ∈ d.claimed B Q) ↔ ∃ i ∈ C, i ∈ d.claimed B (literalsOf Q) := by
  constructor
  · rintro ⟨i, hi, hQ⟩
    rcases Finset.mem_union.mp hQ with hiB | hiQ
    · exact ⟨i, hi, Finset.mem_union_left _ hiB⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hiQ
      have hl := d.tail_literals C hC v hi
      exact ⟨d.label v, hi, Finset.mem_union_right B
        ((d.mem_image (literalsOf Q) v).mpr (Finset.mem_filter.mpr ⟨hv, hl⟩))⟩
  · rintro ⟨i, hi, hQ⟩
    refine ⟨i, hi, ?_⟩
    exact Finset.union_subset_union_right (Finset.image_mono d.label (Finset.filter_subset _ _)) hQ

theorem RoundData.terminal_tail {n : ℕ} (d : RoundData n) (B : Finset (Fin n)) (Q : Finset Vertex)
    (huB : d.label Vertex.u ∉ B) (heB : d.label Vertex.e ∉ B) (huQ : Vertex.u ∉ Q) (heQ : Vertex.e ∉ Q)
    (hl : ∀ C ∈ localClauses, ∃ v ∈ C, v ∈ Q) :
    Satisfied d.formula (d.claimed B Q) ↔ Satisfied ⟨n, d.tail⟩ (d.claimed B (literalsOf Q)) := by
  have hu : d.label Vertex.u ∉ d.claimed B Q := by simpa [d.claimed_mem B Q Vertex.u huB] using huQ
  have he : d.label Vertex.e ∉ d.claimed B Q := by simpa [d.claimed_mem B Q Vertex.e heB] using heQ
  constructor
  · intro hs C hC
    have hm : insert (d.label Vertex.u) (insert (d.label Vertex.e) C) ∈ d.formula.clauses :=
      List.mem_append_right _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
    obtain ⟨i, hi, hT⟩ := hs _ hm
    have hiC : i ∈ C := by
      rcases Finset.mem_insert.mp hi with hiu | hi
      · exact (hu (hiu ▸ hT)).elim
      · rcases Finset.mem_insert.mp hi with hie | hiC
        · exact (he (hie ▸ hT)).elim
        · exact hiC
    exact (d.tail_hit B Q C hC).mp ⟨i, hiC, hT⟩
  · intro hs C hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
      obtain ⟨v, hv, hQ⟩ := hl K hK
      exact ⟨d.label v, (d.mem_image K v).mpr hv, Finset.mem_union_right B ((d.mem_image Q v).mpr hQ)⟩
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
      obtain ⟨i, hi, hT⟩ := (d.tail_hit B Q K hK).mpr (hs K hK)
      exact ⟨i, by simp [hi], hT⟩

theorem RoundData.named_not_remaining_all {n : ℕ} (d : RoundData n) (U : Finset (Fin n))
    (v : Vertex) : d.label v ∉ d.remaining U Finset.univ := by
  intro hv
  exact (Finset.mem_sdiff.mp hv).2 ((d.mem_image Finset.univ v).mpr (Finset.mem_univ _))

theorem RoundData.finished_tail {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) (b c : Bool) :
    d.Win U T (donePlayed c) (doneTrue b c) false ↔
      TrueWins ⟨n, d.tail⟩ (d.remaining U Finset.univ) (d.claimed T {Vertex.x b, Vertex.y c}) false := by
  have hinert := d.unused_prime_irrelevant (d.claimed T (doneTrue b c)) c
    ((d.claimed_mem T (doneTrue b c) (Vertex.y c) (hT _)).mpr (by simp [doneTrue]))
  have he : insert (Vertex.yp (!c)) (donePlayed c) = Finset.univ := by cases c <;> decide
  have hav : d.label (Vertex.yp (!c)) ∈ d.remaining U (donePlayed c) :=
    (d.remaining_mem U (donePlayed c) _ (hU _)).mpr (by cases c <;> decide)
  have hboard : insert (d.label (Vertex.yp (!c))) (d.remaining U Finset.univ) = d.remaining U (donePlayed c) := by
    rw [← he, ← d.remaining_erase]
    exact Finset.insert_erase hav
  have hi := cnf_ignore_inert d.formula (d.remaining U Finset.univ) (d.claimed T (doneTrue b c))
    (d.label (Vertex.yp (!c))) (d.named_not_remaining_all U _) hinert false
  rw [hboard] at hi
  change TrueWins d.formula _ _ false ↔ _
  apply hi.trans
  apply cnf_payoff_congr_on n d.formula.clauses d.tail
  intro S hS
  have hB : ∀ v, d.label v ∉ T ∪ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hT v hv
    · exact d.named_not_remaining_all U v (hS hv)
  have hf : literalsOf (doneTrue b c) = {Vertex.x b, Vertex.y c} := by cases b <;> cases c <;> decide
  have ht := d.terminal_tail (T ∪ S) (doneTrue b c) (hB Vertex.u) (hB Vertex.e)
    (by cases b <;> cases c <;> decide) (by cases b <;> cases c <;> decide)
    (by cases b <;> cases c <;> simp [localClauses, doneTrue, trueBeforeY])
  rw [hf] at ht
  simpa [RoundData.formula, RoundData.claimed, Finset.union_assoc,
    Finset.union_left_comm, Finset.union_comm] using ht

theorem RoundData.round_correct {n : ℕ} (d : RoundData n) (U T : Finset (Fin n))
    (hU : ∀ v, d.label v ∈ U) (hT : ∀ v, d.label v ∉ T) :
    d.Win U T ∅ ∅ false ↔ ∀ b : Bool, ∃ c : Bool,
      TrueWins ⟨n, d.tail⟩ (d.remaining U Finset.univ) (d.claimed T {Vertex.x b, Vertex.y c}) false := by
  rw [d.opening_iff U T hU hT]
  apply forall_congr'; intro b
  rw [d.y_choice U T hU hT b]
  apply exists_congr; intro c
  rw [d.y_response_pair U T hU hT b c]
  exact d.finished_tail U T hU hT b c

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

def Vertex.index : Vertex → ℕ
  | Vertex.x false => 0
  | Vertex.x true => 1
  | Vertex.u => 2
  | Vertex.up => 3
  | Vertex.e => 4
  | Vertex.y false => 5
  | Vertex.y true => 6
  | Vertex.yp false => 7
  | Vertex.yp true => 8

theorem Vertex.index_lt (v : Vertex) : v.index < 9 := by cases v <;> simp_all [Vertex.index] <;> split <;> decide

theorem Vertex.index_injective : Function.Injective Vertex.index := by decide

def node {r : ℕ} (i : Fin r) (v : Vertex) : Fin (9 * r + 1) :=
  ⟨9 * i.val + v.index, by have := i.isLt; have := v.index_lt; omega⟩

theorem node_eq {r : ℕ} (i j : Fin r) (v w : Vertex) :
    node i v = node j w ↔ i = j ∧ v = w := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change 9 * i.val + v.index = 9 * j.val + w.index at he
    have hv := v.index_lt
    have hw := w.index_lt
    have hij : i.val = j.val := by omega
    refine ⟨Fin.ext hij, Vertex.index_injective (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

def board {r : ℕ} (js : List (Fin r)) : Finset (Fin (9 * r + 1)) :=
  js.toFinset.biUnion (fun i => Finset.univ.image (node i))

theorem node_mem_board {r : ℕ} (js : List (Fin r)) (i : Fin r) (v : Vertex) :
    node i v ∈ board js ↔ i ∈ js := by
  simp [board, Finset.mem_biUnion, Finset.mem_image, node_eq, eq_comm]

theorem board_cons {r : ℕ} (i : Fin r) (js : List (Fin r)) :
    board (i :: js) = Finset.univ.image (node i) ∪ board js := by
  simp [board]

theorem round_disjoint_board {r : ℕ} (i : Fin r) (js : List (Fin r)) (hi : i ∉ js) :
    Disjoint (Finset.univ.image (node i)) (board js) := by
  apply Finset.disjoint_left.mpr
  intro x hx hb
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  exact hi ((node_mem_board js i v).mp hb)

theorem board_remove_round {r : ℕ} (i : Fin r) (js : List (Fin r)) (hi : i ∉ js) :
    board (i :: js) \ Finset.univ.image (node i) = board js := by
  rw [board_cons]
  ext x
  have hd := Finset.disjoint_left.mp (round_disjoint_board i js hi)
  simp only [Finset.mem_sdiff, Finset.mem_union]
  aesop

def BaseLiteralOnly {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) : Prop :=
  ∀ C ∈ base, ∀ i v, node i v ∈ C → v.isLiteral = true

def layers {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) : List (Fin r) → List (Finset (Fin (9 * r + 1)))
  | [] => base
  | i :: js => localClauses.map (Finset.image (node i)) ++
      (layers base js).map (fun C => insert (node i Vertex.u) (insert (node i Vertex.e) C))

theorem layers_support {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) (hb : BaseLiteralOnly base)
    (js : List (Fin r)) (C : Finset (Fin (9 * r + 1))) (hC : C ∈ layers base js)
    (i : Fin r) (v : Vertex) (hv : node i v ∈ C) : v.isLiteral = true ∨ i ∈ js := by
  induction js generalizing C with
  | nil => exact Or.inl (hb C hC i v hv)
  | cons j js ih =>
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
      obtain ⟨w, _, he⟩ := Finset.mem_image.mp hv
      have hij := ((node_eq j i w v).mp he).1
      exact Or.inr (by simp [hij])
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
      rcases Finset.mem_insert.mp hv with he | hv
      · have hij := ((node_eq i j v Vertex.u).mp he).1
        exact Or.inr (by simp [hij])
      · rcases Finset.mem_insert.mp hv with he | hv
        · have hij := ((node_eq i j v Vertex.e).mp he).1
          exact Or.inr (by simp [hij])
        · rcases ih K hK hv with hv | hi
          · exact Or.inl hv
          · exact Or.inr (List.mem_cons_of_mem _ hi)

def layerData {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) (hb : BaseLiteralOnly base)
    (i : Fin r) (js : List (Fin r)) (hi : i ∉ js) : RoundData (9 * r + 1) where
  label := node i
  injective := fun v w h => ((node_eq i i v w).mp h).2
  tail := layers base js
  tail_literals := by
    intro C hC v hv
    exact (layers_support base hb js C hC i v hv).resolve_right hi

def AlternatingPlay {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) :
    List (Fin r) → Finset (Fin (9 * r + 1)) → Prop
  | [], T => Satisfied ⟨9 * r + 1, base⟩ T
  | i :: js, T => ∀ b : Bool, ∃ c : Bool,
      AlternatingPlay base js (insert (node i (Vertex.x b)) (insert (node i (Vertex.y c)) T))

theorem layers_correct {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) (hb : BaseLiteralOnly base)
    (js : List (Fin r)) (hjs : js.Nodup) (T : Finset (Fin (9 * r + 1))) (hT : Disjoint (board js) T) :
    TrueWins ⟨9 * r + 1, layers base js⟩ (board js) T false ↔ AlternatingPlay base js T := by
  induction js generalizing T with
  | nil => simpa [board, layers, AlternatingPlay] using cnf_empty ⟨9 * r + 1, base⟩ T false
  | cons i js ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp hjs
    let d := layerData base hb i js hi
    have hU : ∀ v, d.label v ∈ board (i :: js) := by intro v; exact (node_mem_board _ i v).mpr (by simp)
    have ht : ∀ v, d.label v ∉ T := fun v hv => Finset.disjoint_left.mp hT (hU v) hv
    have hh := d.round_correct (board (i :: js)) T hU ht
    have hrem : d.remaining (board (i :: js)) Finset.univ = board js := board_remove_round i js hi
    have hclaim (b c : Bool) : d.claimed T {Vertex.x b, Vertex.y c} =
        insert (node i (Vertex.x b)) (insert (node i (Vertex.y c)) T) := by simp [RoundData.claimed, d, layerData]
    rw [hrem] at hh
    simp only [hclaim] at hh
    have hstart : d.Win (board (i :: js)) T ∅ ∅ false ↔
        TrueWins ⟨9 * r + 1, layers base (i :: js)⟩ (board (i :: js)) T false := by
      simp [RoundData.Win, RoundData.remaining, RoundData.claimed, RoundData.formula, d, layerData, layers]
    apply hstart.symm.trans
    apply hh.trans
    apply forall_congr'; intro b
    apply exists_congr; intro c
    apply ih hj
    apply Finset.disjoint_insert_right.mpr
    refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨?_, ?_⟩⟩
    · simpa [node_mem_board] using hi
    · simpa [node_mem_board] using hi
    · exact hT.mono_left (by rw [board_cons]; exact Finset.subset_union_right)

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

structure SignedLiteral (r : ℕ) where
  round : Fin r
  existential : Bool
  positive : Bool
  deriving DecidableEq, Fintype

abbrev SignedCNF (r : ℕ) := List (Finset (SignedLiteral r))
abbrev Assignment (r : ℕ) := Fin r → Bool × Bool

def SignedLiteral.vertex {r : ℕ} (l : SignedLiteral r) : Vertex :=
  if l.existential then Vertex.y l.positive else Vertex.x l.positive

def SignedLiteral.node {r : ℕ} (l : SignedLiteral r) : Fin (9 * r + 1) := Byskov.node l.round l.vertex

def SignedLiteral.value {r : ℕ} (l : SignedLiteral r) (a : Assignment r) : Bool :=
  let b := if l.existential then (a l.round).2 else (a l.round).1
  decide (b = l.positive)

def SignedCNF.Satisfied {r : ℕ} (F : SignedCNF r) (a : Assignment r) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, l.value a = true

def SignedCNF.TruthFrom {r : ℕ} (F : SignedCNF r) : List (Fin r) → Assignment r → Prop
  | [], a => F.Satisfied a
  | i :: js, a => ∀ b : Bool, ∃ c : Bool, SignedCNF.TruthFrom F js (Function.update a i (b, c))

def SignedCNF.True {r : ℕ} (F : SignedCNF r) : Prop :=
  F.TruthFrom (List.finRange r) (fun _ => (false, false))

def literalClauses {r : ℕ} (F : SignedCNF r) : List (Finset (Fin (9 * r + 1))) :=
  F.map (Finset.image SignedLiteral.node)

theorem literalClauses_support {r : ℕ} (F : SignedCNF r) : BaseLiteralOnly (literalClauses F) := by
  intro C hC i v hv
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
  obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hv
  have heq := (node_eq l.round i l.vertex v).mp he
  rw [← heq.2]
  cases hk : l.existential <;> simp [SignedLiteral.vertex, hk, Vertex.isLiteral]

def claims {r : ℕ} (done : Finset (Fin r)) (a : Assignment r) : Finset (Fin (9 * r + 1)) :=
  done.biUnion fun i => {node i (Vertex.x (a i).1), node i (Vertex.y (a i).2)}

theorem literal_mem_claims {r : ℕ} (l : SignedLiteral r) (done : Finset (Fin r)) (a : Assignment r) :
    l.node ∈ claims done a ↔ l.round ∈ done ∧ l.value a = true := by
  cases l with
  | mk i kind sign =>
    cases kind <;>
      simp [claims, SignedLiteral.node, SignedLiteral.vertex, SignedLiteral.value,
        Finset.mem_biUnion, node_eq, eq_comm, and_assoc]

theorem clauses_satisfied_claims {r : ℕ} (F : SignedCNF r) (a : Assignment r) :
    Satisfied ⟨9 * r + 1, literalClauses F⟩ (claims Finset.univ a) ↔ F.Satisfied a := by
  simp only [Satisfied, literalClauses, List.forall_mem_map, SignedCNF.Satisfied]
  apply forall_congr'; intro C
  apply forall_congr'; intro hC
  constructor
  · rintro ⟨i, hi, hT⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨l, hl, ((literal_mem_claims l Finset.univ a).mp hT).2⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l.node, Finset.mem_image.mpr ⟨l, hl, rfl⟩,
      (literal_mem_claims l Finset.univ a).mpr ⟨Finset.mem_univ _, hv⟩⟩

theorem claims_insert_update {r : ℕ} (done : Finset (Fin r)) (a : Assignment r)
    (i : Fin r) (hi : i ∉ done) (b c : Bool) :
    claims (insert i done) (Function.update a i (b, c)) =
      insert (node i (Vertex.x b)) (insert (node i (Vertex.y c)) (claims done a)) := by
  have he : done.biUnion (fun j => {node j (Vertex.x (Function.update a i (b, c) j).1),
      node j (Vertex.y (Function.update a i (b, c) j).2)}) = claims done a := by
    apply Finset.biUnion_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [Function.update_of_ne hji]
  simp only [claims, Finset.biUnion_insert, Function.update_self, Finset.insert_union, Finset.empty_union]
  rw [he]
  simp [claims]

theorem complement_cons {r : ℕ} (i : Fin r) (js : List (Fin r)) (hi : i ∉ js) :
    Finset.univ \ js.toFinset = insert i (Finset.univ \ (i :: js).toFinset) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj, Ne.symm hj]

theorem alternatingPlay_truth {r : ℕ} (F : SignedCNF r) (js : List (Fin r)) (hjs : js.Nodup)
    (a : Assignment r) :
    AlternatingPlay (literalClauses F) js (claims (Finset.univ \ js.toFinset) a) ↔ F.TruthFrom js a := by
  induction js generalizing a with
  | nil => simpa [AlternatingPlay, SignedCNF.TruthFrom] using clauses_satisfied_claims F a
  | cons i js ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp hjs
    simp only [AlternatingPlay, SignedCNF.TruthFrom]
    apply forall_congr'; intro b
    apply exists_congr; intro c
    have he : claims (Finset.univ \ js.toFinset) (Function.update a i (b, c)) =
        insert (node i (Vertex.x b)) (insert (node i (Vertex.y c)) (claims (Finset.univ \ (i :: js).toFinset) a)) := by
      rw [complement_cons i js hi, claims_insert_update _ _ _ (by simp)]
    rw [← he]
    exact ih hj _

theorem signedCNF_maker_first {r : ℕ} (F : SignedCNF r) :
    TrueWins ⟨9 * r + 1, layers (literalClauses F) (List.finRange r)⟩
      (board (List.finRange r)) ∅ false ↔ F.True := by
  rw [layers_correct (literalClauses F) (literalClauses_support F) _ (List.nodup_finRange r) ∅ (by simp)]
  have h := alternatingPlay_truth F (List.finRange r) (List.nodup_finRange r) (fun _ => (false, false))
  simpa [SignedCNF.True, claims] using h

end Lax689614Proofs.Byskov

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Lax689614Proofs.Byskov

open Lax689614 PositiveCNF

def dummy (r : ℕ) : Fin (9 * r + 1) := ⟨9 * r, by omega⟩

theorem node_ne_dummy {r : ℕ} (i : Fin r) (v : Vertex) : node i v ≠ dummy r := by
  intro he
  have hh := congrArg Fin.val he
  have hi := i.isLt
  have hv := v.index_lt
  simp only [node, dummy] at hh
  omega

theorem Vertex.index_surjective (j : ℕ) (hj : j < 9) : ∃ v : Vertex, v.index = j := by
  interval_cases j <;>
    first | exact ⟨.x false, rfl⟩ | exact ⟨.x true, rfl⟩ | exact ⟨.u, rfl⟩ |
      exact ⟨.up, rfl⟩ | exact ⟨.e, rfl⟩ | exact ⟨.y false, rfl⟩ |
      exact ⟨.y true, rfl⟩ | exact ⟨.yp false, rfl⟩ | exact ⟨.yp true, rfl⟩

theorem node_of_ne_dummy {r : ℕ} (x : Fin (9 * r + 1)) (hx : x ≠ dummy r) :
    ∃ i v, node i v = x := by
  have hval : x.val ≠ 9 * r := by intro h; exact hx (Fin.ext h)
  have hlt : x.val < 9 * r := by have := x.isLt; omega
  have hi : x.val / 9 < r := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  obtain ⟨v, hv⟩ := Vertex.index_surjective (x.val % 9) (Nat.mod_lt _ (by decide))
  refine ⟨⟨x.val / 9, hi⟩, v, ?_⟩
  apply Fin.ext
  change 9 * (x.val / 9) + v.index = x.val
  rw [hv]
  exact Nat.div_add_mod x.val 9

theorem board_all (r : ℕ) : board (List.finRange r) = Finset.univ.erase (dummy r) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact node_ne_dummy i v
  · intro hx
    obtain ⟨i, v, rfl⟩ := node_of_ne_dummy x hx
    exact (node_mem_board _ i v).mpr (List.mem_finRange i)

theorem layers_no_dummy {r : ℕ} (F : SignedCNF r) (js : List (Fin r)) :
    ∀ C ∈ layers (literalClauses F) js, dummy r ∉ C := by
  induction js with
  | nil =>
    intro C hC hx
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hx
    exact node_ne_dummy l.round l.vertex he
  | cons i js ih =>
    intro C hC hx
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx
      exact node_ne_dummy i v he
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hC
      rcases Finset.mem_insert.mp hx with he | hx
      · exact node_ne_dummy i Vertex.u he.symm
      · rcases Finset.mem_insert.mp hx with he | hx
        · exact node_ne_dummy i Vertex.e he.symm
        · exact ih K hK hx

def positiveFormula {r : ℕ} (F : SignedCNF r) : Formula :=
  ⟨9 * r + 1, {dummy r} :: layers (literalClauses F) (List.finRange r)⟩

theorem prepend_singleton_payoff (n : ℕ) (cs : List (Finset (Fin n))) (d : Fin n)
    (hd : ∀ C ∈ cs, d ∉ C) (S : Finset (Fin n)) :
    Satisfied ⟨n, {d} :: cs⟩ (insert d S) ↔ Satisfied ⟨n, cs⟩ S := by
  constructor
  · intro hs C hC
    obtain ⟨i, hi, ht⟩ := hs C (List.mem_cons_of_mem _ hC)
    rcases Finset.mem_insert.mp ht with he | ht
    · exact (hd C hC (he ▸ hi)).elim
    · exact ⟨i, hi, ht⟩
  · intro hs C hC
    rcases List.mem_cons.mp hC with he | hC
    · subst C; exact ⟨d, by simp, by simp⟩
    · obtain ⟨i, hi, ht⟩ := hs C hC
      exact ⟨i, hi, Finset.mem_insert_of_mem ht⟩

theorem positiveFormula_correct {r : ℕ} (F : SignedCNF r) : FirstWins (positiveFormula F) ↔ F.True := by
  have ht : ClauseThreat (positiveFormula F) Finset.univ ∅ {dummy r} :=
    ⟨{dummy r}, by simp [positiveFormula], by simp, by simp⟩
  change TrueWins (positiveFormula F) Finset.univ ∅ true ↔ _
  rw [ht.forced_true, ← board_all]
  have hc := cnf_payoff_congr_on (9 * r + 1) (positiveFormula F).clauses
    (layers (literalClauses F) (List.finRange r)) (board (List.finRange r)) {dummy r} ∅ false
    (fun S _ => by
      simpa [positiveFormula] using prepend_singleton_payoff (9 * r + 1)
        (layers (literalClauses F) (List.finRange r)) (dummy r) (layers_no_dummy F _) S)
  apply Iff.trans ?_ (signedCNF_maker_first F)
  simpa [positiveFormula] using hc

theorem layers_length {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) (js : List (Fin r)) :
    (layers base js).length = 9 * js.length + base.length := by
  induction js with
  | nil => simp [layers]
  | cons i js ih => simp [layers, localClauses, ih] <;> omega

theorem positiveFormula_clause_count {r : ℕ} (F : SignedCNF r) :
    (positiveFormula F).clauses.length = 9 * r + F.length + 1 := by
  simp [positiveFormula, layers_length, literalClauses]

end Lax689614Proofs.Byskov

end

section

namespace ArcKayles192.PSPACE.Schaefer

open Lax689614Proofs.Byskov MDPComplexity.PartiallyObserved

abbrev toPos (φ : Lax689614.PositiveCNF.Formula) : PosCNF :=
  ⟨φ.nvars, φ.clauses.length, fun j => φ.clauses.get j⟩

theorem trueWins_toPos (φ : Lax689614.PositiveCNF.Formula) :
    ∀ (k : ℕ) (T F : Finset (Fin φ.nvars)) (turn : Bool),
      (Finset.univ \ (T ∪ F)).card = k →
      (PosCNF.TrueWins (toPos φ) T F turn ↔
        Lax689614.PositiveCNF.TrueWins φ (Finset.univ \ (T ∪ F)) T turn) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T F turn hk
  rw [PosCNF.TrueWins, Lax689614.PositiveCNF.TrueWins]
  have hsat : PosCNF.AllSatisfied (toPos φ) T ↔ Lax689614.PositiveCNF.Satisfied φ T := by
    simp only [PosCNF.AllSatisfied, Lax689614.PositiveCNF.Satisfied, toPos]
    constructor
    · intro h C hC
      obtain ⟨j, hj⟩ := List.get_of_mem hC
      obtain ⟨x, hx, hT⟩ := h j
      exact ⟨x, by rw [← hj]; exact hx, hT⟩
    · intro h j
      exact h _ (List.get_mem _ _)
  have hU : (Finset.univ \ (T ∪ F) = ∅) ↔ T ∪ F = Finset.univ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x),
      fun h => h ▸ Finset.Subset.refl _⟩
  by_cases hfull : T ∪ F = Finset.univ
  · rw [if_pos hfull, if_pos (hU.mpr hfull)]
    exact hsat
  rw [if_neg hfull, if_neg (fun h => hfull (hU.mp h))]
  have hcard : ∀ x, x ∉ T ∪ F → ∀ T' F' : Finset (Fin φ.nvars), T' ∪ F' = insert x (T ∪ F) →
      (Finset.univ \ (T' ∪ F')).card < k := by
    intro x hx T' F' h
    rw [← hk]
    exact PosCNF.card_unclaimed_lt hx T' F' h
  have herase : ∀ x, ∀ T' F' : Finset (Fin φ.nvars), T' ∪ F' = insert x (T ∪ F) →
      (Finset.univ \ (T ∪ F)).erase x = Finset.univ \ (T' ∪ F') := by
    intro x T' F' h
    rw [h]; ext y; simp [Finset.mem_erase]
  cases turn
  · simp only [Bool.false_eq_true, if_false]
    constructor
    · intro h ⟨x, hx⟩
      have hx' : x ∉ T ∪ F := by simpa using hx
      have e := herase x T (insert x F) (by rw [Finset.union_insert])
      rw [e]
      exact (ih _ (hcard x hx' T (insert x F) (by rw [Finset.union_insert])) T (insert x F) true
        rfl).mp (h x hx')
    · intro h x hx
      have e := herase x T (insert x F) (by rw [Finset.union_insert])
      have := h ⟨x, by simpa using hx⟩
      simp only at this
      rw [e] at this
      exact (ih _ (hcard x hx T (insert x F) (by rw [Finset.union_insert])) T (insert x F) true
        rfl).mpr this
  · simp only [if_true]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨⟨x, by simpa using hx⟩, ?_⟩
      have e := herase x (insert x T) F (by rw [Finset.insert_union])
      simp only
      rw [e]
      exact (ih _ (hcard x hx (insert x T) F (by rw [Finset.insert_union])) (insert x T) F false
        rfl).mp h
    · rintro ⟨⟨x, hx⟩, h⟩
      have hx' : x ∉ T ∪ F := by simpa using hx
      refine ⟨x, hx', ?_⟩
      have e := herase x (insert x T) F (by rw [Finset.insert_union])
      simp only at h
      rw [e] at h
      exact (ih _ (hcard x hx' (insert x T) F (by rw [Finset.insert_union])) (insert x T) F false
        rfl).mpr h

theorem posCNF_toPos (φ : Lax689614.PositiveCNF.Formula) :
    posCNF (toPos φ) ↔ Lax689614.PositiveCNF.FirstWins φ := by
  unfold posCNF Lax689614.PositiveCNF.FirstWins
  exact (trueWins_toPos φ _ ∅ ∅ true rfl).trans (by simp)

def signLit (I : QBFBackdoor.CNFInst) (l : Fin I.n × Bool) : SignedLiteral I.n :=
  ⟨l.1, I.φ.q l.1, l.2⟩

def signed (I : QBFBackdoor.CNFInst) : SignedCNF I.n :=
  List.ofFn fun i => (I.φ.clause i).image (signLit I)

def red (I : QBFBackdoor.CNFInst) : PosCNF := toPos (positiveFormula (signed I))

def selected (I : QBFBackdoor.CNFInst) (a : Assignment I.n) : Fin I.n → Bool :=
  fun j => if I.φ.q j then (a j).2 else (a j).1

theorem signed_satisfied (I : QBFBackdoor.CNFInst) (a : Assignment I.n) :
    (signed I).Satisfied a ↔ I.φ.Sat (selected I a) := by
  simp only [SignedCNF.Satisfied, signed, QBF.Sat, List.mem_ofFn]
  constructor
  · intro h i
    obtain ⟨l, hl, hv⟩ := h _ ⟨i, rfl⟩
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
    refine ⟨l', hl', ?_⟩
    unfold SignedLiteral.value signLit at hv
    have := of_decide_eq_true hv
    simpa [selected] using this
  · intro h C hC
    obtain ⟨i, rfl⟩ := hC
    obtain ⟨l, hl, hv⟩ := h i
    refine ⟨signLit I l, Finset.mem_image_of_mem _ hl, ?_⟩
    unfold SignedLiteral.value signLit
    exact decide_eq_true (by simpa [selected] using hv)

theorem selected_update (I : QBFBackdoor.CNFInst) (a : Assignment I.n) (i : Fin I.n)
    (b c : Bool) :
    selected I (Function.update a i (b, c)) =
      Function.update (selected I a) i (if I.φ.q i then c else b) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [selected]
  · simp [selected, Function.update_of_ne hj]

theorem truthFrom_holdsFrom (I : QBFBackdoor.CNFInst) :
    ∀ d k, k + d = I.n → ∀ a : Assignment I.n,
      ((signed I).TruthFrom ((List.finRange I.n).drop k) a ↔
        I.φ.holdsFrom k (selected I a)) := by
  intro d
  induction d with
  | zero =>
    intro k hk a
    have hdrop : (List.finRange I.n).drop k = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [hdrop, QBF.holdsFrom, dif_neg (by omega)]
    exact signed_satisfied I a
  | succ d ih =>
    intro k hk a
    have hlt : k < I.n := by omega
    have hdrop : (List.finRange I.n).drop k = ⟨k, hlt⟩ :: (List.finRange I.n).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hdrop, QBF.holdsFrom, dif_pos hlt]
    simp only [SignedCNF.TruthFrom]
    have key : ∀ b c, (signed I).TruthFrom ((List.finRange I.n).drop (k + 1))
        (Function.update a ⟨k, hlt⟩ (b, c)) ↔
        I.φ.holdsFrom (k + 1) (Function.update (selected I a) ⟨k, hlt⟩
          (if I.φ.q ⟨k, hlt⟩ then c else b)) := by
      intro b c
      rw [ih (k + 1) (by omega), selected_update]
    by_cases hq : I.φ.q ⟨k, hlt⟩
    · simp only [hq, if_true] at key ⊢
      constructor
      · intro h
        obtain ⟨c, hc⟩ := h false
        exact ⟨c, (key false c).mp hc⟩
      · rintro ⟨c, hc⟩ b
        exact ⟨c, (key b c).mpr hc⟩
    · simp only [hq, Bool.false_eq_true, if_false] at key ⊢
      constructor
      · intro h b
        obtain ⟨c, hc⟩ := h b
        exact (key b c).mp hc
      · intro h b
        exact ⟨false, (key b false).mpr (h b)⟩

theorem signed_true (I : QBFBackdoor.CNFInst) : (signed I).True ↔ I.φ.holds := by
  unfold SignedCNF.True QBF.holds
  have h := truthFrom_holdsFrom I I.n 0 (by omega) (fun _ => (false, false))
  simp only [List.drop_zero] at h
  rw [h]
  have : selected I (fun _ => (false, false)) = fun _ => false := by
    funext j; simp [selected]
  rw [this]

theorem red_correct (I : QBFBackdoor.CNFInst) : I.φ.holds ↔ posCNF (red I) := by
  rw [red, posCNF_toPos, positiveFormula_correct, signed_true]

end ArcKayles192.PSPACE.Schaefer

end

section

namespace ArcKayles192.PSPACE.SchaeferPoly

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

abbrev Bits := List Bool

def nOf (w : Bits) : ℕ := w.idxOf false
def r1 (w : Bits) : Bits := w.drop (nOf w + 1)
def mOf (w : Bits) : ℕ := (r1 w).idxOf false
def r2 (w : Bits) : Bits := (r1 w).drop (mOf w + 1)
def qsOf (w : Bits) : Bits := (r2 w).take (nOf w)
def rowsOf (w : Bits) : List Bits :=
  (Cslib.BitString.listRows (mOf w) (2 * nOf w + 1) ((r2 w).drop (nOf w))).map List.tail

theorem nOf_ptime : ComputableTidilyInPolyTime nOf encBits encUnary :=
  idxOfWithInput bitsToList (const false)

theorem r1_ptime : ComputableTidilyInPolyTime r1 encBits encBits :=
  bitsDropWithInput id' (ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp nOf_ptime)

theorem mOf_ptime : ComputableTidilyInPolyTime mOf encBits encUnary :=
  idxOfWithInput (bitsToList.comp r1_ptime) (const false)

theorem r2_ptime : ComputableTidilyInPolyTime r2 encBits encBits :=
  bitsDropWithInput r1_ptime (ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp mOf_ptime)

theorem qsOf_ptime : ComputableTidilyInPolyTime qsOf encBits encBits :=
  bitsTakeWithInput r2_ptime nOf_ptime

theorem rowsOf_ptime : ComputableTidilyInPolyTime rowsOf encBits (encList encBits) := by
  unfold rowsOf
  have h1 : ComputableTidilyInPolyTime (fun w => 2 * nOf w + 1) encBits encUnary :=
    ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp
      (unary_mul.comp ((const 2).prod nOf_ptime))
  have h2 := bitsRowsWithInput mOf_ptime h1 (bitsDropWithInput r2_ptime nOf_ptime)
  exact mapWithInput h2 (bitsTail.comp (snd _ _))

def baseBit (n : ℕ) (qs r : Bits) (x : ℕ) : Bool :=
  decide (x < 9 * n) &&
    ((x % 9 == 2 || x % 9 == 4) ||
      (x % 9 == 0 && !(qs.getD (x / 9) false) && r.getD (n + x / 9) false) ||
      (x % 9 == 1 && !(qs.getD (x / 9) false) && r.getD (x / 9) false) ||
      (x % 9 == 5 && qs.getD (x / 9) false && r.getD (n + x / 9) false) ||
      (x % 9 == 6 && qs.getD (x / 9) false && r.getD (x / 9) false))

def locBit (n i : ℕ) (S : Bits) (x : ℕ) : Bool :=
  decide (x < 9 * n) &&
    ((decide (x / 9 < i) && (x % 9 == 2 || x % 9 == 4)) || (x / 9 == i && S.getD (x % 9) false))

def locIdx : List Bits :=
  [[true, true, false, false, false, false, false, false, false],
   [true, false, true, true, false, false, false, false, false],
   [false, true, true, true, false, false, false, false, false],
   [true, false, true, false, true, true, true, false, false],
   [false, true, true, false, true, true, true, false, false],
   [true, false, true, false, true, true, false, false, true],
   [false, true, true, false, true, true, false, false, true],
   [true, false, true, false, true, false, true, true, false],
   [false, true, true, false, true, false, true, true, false]]

def g (w : Bits) : Bits :=
  List.replicate (9 * nOf w + 1) true ++ [false] ++
    List.replicate (1 + 9 * nOf w + (rowsOf w).length) true ++ [false] ++
    (List.range (9 * nOf w + 1)).map (fun x => x == 9 * nOf w) ++
    (List.range (nOf w)).flatMap (fun i =>
      locIdx.flatMap (fun S => (List.range (9 * nOf w + 1)).map (locBit (nOf w) i S))) ++
    (rowsOf w).flatMap (fun r => (List.range (9 * nOf w + 1)).map (baseBit (nOf w) (qsOf w) r))

theorem baseBit_ptime {γ : Type} {enc : γ ↪ List Bool} {n x : γ → ℕ} {qs r : γ → Bits}
    (hn : ComputableTidilyInPolyTime n enc encUnary) (hx : ComputableTidilyInPolyTime x enc encUnary)
    (hqs : ComputableTidilyInPolyTime qs enc encBits) (hr : ComputableTidilyInPolyTime r enc encBits) :
    ComputableTidilyInPolyTime (fun a => baseBit (n a) (qs a) (r a) (x a)) enc encBool := by
  unfold baseBit
  have hdiv : ComputableTidilyInPolyTime (fun a => x a / 9) enc encUnary := (unary_div_const 9).comp hx
  have hmod : ComputableTidilyInPolyTime (fun a => x a % 9) enc encUnary :=
    unary_mod.comp (hx.prod (const 9))
  fun_prop

theorem locBit_ptime {γ : Type} {enc : γ ↪ List Bool} {n i x : γ → ℕ} {S : γ → Bits}
    (hn : ComputableTidilyInPolyTime n enc encUnary) (hi : ComputableTidilyInPolyTime i enc encUnary)
    (hS : ComputableTidilyInPolyTime S enc encBits) (hx : ComputableTidilyInPolyTime x enc encUnary) :
    ComputableTidilyInPolyTime (fun a => locBit (n a) (i a) (S a) (x a)) enc encBool := by
  unfold locBit
  have hdiv : ComputableTidilyInPolyTime (fun a => x a / 9) enc encUnary := (unary_div_const 9).comp hx
  have hmod : ComputableTidilyInPolyTime (fun a => x a % 9) enc encUnary :=
    unary_mod.comp (hx.prod (const 9))
  fun_prop

theorem g_ptime : ComputableTidilyInPolyTime g encBits encBits := by
  have h9n : ComputableTidilyInPolyTime (fun w => 9 * nOf w) encBits encUnary :=
    unary_mul.comp ((const 9).prod nOf_ptime)
  have hN : ComputableTidilyInPolyTime (fun w => 9 * nOf w + 1) encBits encUnary :=
    ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp h9n
  have hA : ComputableTidilyInPolyTime (fun w => List.replicate (9 * nOf w + 1) true) encBits encBits :=
    (bitsReplicate true).comp hN
  have hlen : ComputableTidilyInPolyTime (fun w => (rowsOf w).length) encBits encUnary :=
    (length encBits).comp rowsOf_ptime
  have hB : ComputableTidilyInPolyTime
      (fun w => List.replicate (1 + 9 * nOf w + (rowsOf w).length) true) encBits encBits :=
    (bitsReplicate true).comp (unary_add.comp ((unary_add.comp ((const 1).prod h9n)).prod hlen))
  have hC : ComputableTidilyInPolyTime
      (fun w => (List.range (9 * nOf w + 1)).map (fun x => x == 9 * nOf w)) encBits encBits :=
    mapToBitsWithInput (f := fun w x => x == 9 * nOf w) (range.comp hN)
      (unary_beq (snd _ _) (h9n.comp (fst _ _)))
  have hD : ComputableTidilyInPolyTime
      (fun w => (List.range (nOf w)).flatMap (fun i =>
        locIdx.flatMap (fun S => (List.range (9 * nOf w + 1)).map (locBit (nOf w) i S))))
      encBits encBits := by
    refine flatMapToBitsWithInput
      (f := fun w i => locIdx.flatMap (fun S => (List.range (9 * nOf w + 1)).map (locBit (nOf w) i S)))
      (range.comp nOf_ptime) ?_
    refine flatMapToBitsWithInput
      (f := fun (p : Bits × ℕ) (S : Bits) => (List.range (9 * nOf p.1 + 1)).map (locBit (nOf p.1) p.2 S))
      (list := fun _ => locIdx) (enc := encBits) (const locIdx) ?_
    refine mapToBitsWithInput
      (f := fun (q : (Bits × ℕ) × Bits) (x : ℕ) => locBit (nOf q.1.1) q.1.2 q.2 x)
      (range.comp (hN.comp ((fst _ _).comp (fst _ _)))) ?_
    exact locBit_ptime (nOf_ptime.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      ((snd _ _).comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)
  have hE : ComputableTidilyInPolyTime
      (fun w => (rowsOf w).flatMap (fun r => (List.range (9 * nOf w + 1)).map
        (baseBit (nOf w) (qsOf w) r))) encBits encBits := by
    refine flatMapToBitsWithInput
      (f := fun w r => (List.range (9 * nOf w + 1)).map (baseBit (nOf w) (qsOf w) r))
      rowsOf_ptime ?_
    refine mapToBitsWithInput
      (f := fun (q : Bits × Bits) (x : ℕ) => baseBit (nOf q.1) (qsOf q.1) q.2 x)
      (range.comp (hN.comp (fst _ _))) ?_
    exact baseBit_ptime (nOf_ptime.comp ((fst _ _).comp (fst _ _)))
      (snd _ _) (qsOf_ptime.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _))
  unfold g
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend hA (const [false]))
    hB) (const [false])) hC) hD) hE

end ArcKayles192.PSPACE.SchaeferPoly

end

section

namespace ArcKayles192.PSPACE.SchaeferSpec

open Lax689614Proofs.Byskov MDPComplexity.PartiallyObserved ArcKayles192.PSPACE.Schaefer
  ArcKayles192.PSPACE.SchaeferPoly

theorem idxOf_rep (k : ℕ) (l : List Bool) :
    (List.replicate k true ++ false :: l).idxOf false = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.idxOf_cons, ih]

theorem drop_rep (k : ℕ) (l : List Bool) :
    (List.replicate k true ++ false :: l).drop (k + 1) = l := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

theorem encCNF_eq (I : QBFBackdoor.CNFInst) :
    QBFBackdoor.encCNF I = List.replicate I.n true ++ false :: (List.replicate I.m true ++ false ::
      (List.ofFn I.φ.q ++ QBFBackdoor.encList QBFBackdoor.encClause (List.ofFn I.φ.clause))) := by
  simp [QBFBackdoor.encCNF, QBFBackdoor.encNat]

theorem nOf_enc (I : QBFBackdoor.CNFInst) : nOf (QBFBackdoor.encCNF I) = I.n := by
  rw [nOf, encCNF_eq, idxOf_rep]

theorem r1_enc (I : QBFBackdoor.CNFInst) : r1 (QBFBackdoor.encCNF I) = List.replicate I.m true ++
    false :: (List.ofFn I.φ.q ++ QBFBackdoor.encList QBFBackdoor.encClause (List.ofFn I.φ.clause)) := by
  rw [r1, nOf_enc, encCNF_eq, drop_rep]

theorem mOf_enc (I : QBFBackdoor.CNFInst) : mOf (QBFBackdoor.encCNF I) = I.m := by
  rw [mOf, r1_enc, idxOf_rep]

theorem r2_enc (I : QBFBackdoor.CNFInst) : r2 (QBFBackdoor.encCNF I) =
    List.ofFn I.φ.q ++ QBFBackdoor.encList QBFBackdoor.encClause (List.ofFn I.φ.clause) := by
  rw [r2, mOf_enc, r1_enc, drop_rep]

theorem qsOf_enc (I : QBFBackdoor.CNFInst) : qsOf (QBFBackdoor.encCNF I) = List.ofFn I.φ.q := by
  rw [qsOf, r2_enc, nOf_enc]
  simp

theorem encClause_length {n : ℕ} (c : Finset (Fin n × Bool)) :
    (QBFBackdoor.encClause c).length = 2 * n := by
  simp [QBFBackdoor.encClause]; omega

theorem rowsOf_enc (I : QBFBackdoor.CNFInst) :
    rowsOf (QBFBackdoor.encCNF I) = (List.ofFn I.φ.clause).map QBFBackdoor.encClause := by
  rw [rowsOf, r2_enc, mOf_enc, nOf_enc, List.drop_left' (by simp)]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, Cslib.BitString.length_listRows] at h1
  simp only [List.getElem_map, Cslib.BitString.listRows, List.getElem_range]
  have hflat : QBFBackdoor.encList QBFBackdoor.encClause (List.ofFn I.φ.clause) =
      (List.ofFn I.φ.clause).flatMap (fun c => true :: QBFBackdoor.encClause c) ++ [false] := by
    simp [QBFBackdoor.encList, List.flatMap_def]
  rw [hflat, Cslib.BitString.listRow_flatMap_append _ _ (fun c _ => by
    simp [encClause_length])]
  · simp only [List.tail_cons]
  · simpa using h1

def rowF {N : ℕ} (C : Finset (Fin N)) : Bits := (List.finRange N).map (fun i => decide (i ∈ C))

theorem flat_get {N : ℕ} (L : List (Finset (Fin N))) :
    (List.finRange L.length).flatMap (fun j => (List.finRange N).map (fun i => decide (i ∈ L.get j)))
      = L.flatMap rowF := by
  conv_rhs => rw [← List.ofFn_get L, List.ofFn_eq_map]
  rw [List.flatMap_map]
  rfl

theorem finRange_map_eq {N : ℕ} (f : Fin N → Bool) (g : ℕ → Bool)
    (h : ∀ x (hx : x < N), f ⟨x, hx⟩ = g x) : (List.finRange N).map f = (List.range N).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_finRange] at h1
  simp [h i h1]

theorem layers_length {r : ℕ} (base : List (Finset (Fin (9 * r + 1)))) (js : List (Fin r)) :
    (layers base js).length = 9 * js.length + base.length := by
  induction js with
  | nil => simp [layers]
  | cons j js ih => simp [layers, ih, localClauses]; ring

def UE (n k : ℕ) : Finset (Fin (9 * n + 1)) :=
  Finset.univ.filter (fun y => y.val < 9 * n ∧ y.val / 9 < k ∧ (y.val % 9 = 2 ∨ y.val % 9 = 4))

theorem insert_UE {n k : ℕ} (hk : k < n) (C : Finset (Fin (9 * n + 1))) :
    insert (node (⟨k, hk⟩ : Fin n) .u) (insert (node (⟨k, hk⟩ : Fin n) .e) C) ∪ UE n k =
      C ∪ UE n (k + 1) := by
  ext y
  by_cases hy : y ∈ C <;> simp [hy, UE, node, Fin.ext_iff, Vertex.index] <;> omega

theorem node_val {r : ℕ} (i : Fin r) (v : Vertex) : (node i v).val = 9 * i.val + v.index := rfl

theorem loc_row {n k : ℕ} (hk : k < n) (L : Finset Vertex) (S : Bits)
    (hS : ∀ v, v ∈ L ↔ S.getD v.index false = true) :
    rowF (L.image (node (⟨k, hk⟩ : Fin n)) ∪ UE n k) = (List.range (9 * n + 1)).map (locBit n k S) := by
  apply finRange_map_eq
  intro x hx
  rw [Bool.eq_iff_iff]
  simp only [Finset.mem_union, Finset.mem_image, Fin.ext_iff, node_val, decide_eq_true_eq, UE,
    Finset.mem_filter, Finset.mem_univ, true_and, locBit, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  by_cases hlt : x < 9 * n
  · obtain ⟨v0, hv0⟩ := Vertex.index_surjective (x % 9) (Nat.mod_lt _ (by decide))
    have key : (∃ v ∈ L, 9 * k + v.index = x) ↔ x / 9 = k ∧ S.getD (x % 9) false = true := by
      constructor
      · rintro ⟨v, hv, he⟩
        have := v.index_lt
        have h1 : x / 9 = k := by omega
        have h2 : v.index = x % 9 := by omega
        exact ⟨h1, h2 ▸ (hS v).mp hv⟩
      · rintro ⟨h1, h2⟩
        refine ⟨v0, (hS v0).mpr (hv0 ▸ h2), ?_⟩
        omega
    rw [key]
    simp only [decide_eq_true_eq, hlt, true_and]
    tauto
  · have hno : ¬ ∃ v ∈ L, 9 * k + v.index = x := by
      rintro ⟨v, _, he⟩; have := v.index_lt; omega
    simp only [hno, decide_eq_true_eq, hlt, false_and, and_false, or_false, false_or]

theorem local_rows {n k : ℕ} (hk : k < n) :
    ((localClauses.map (Finset.image (node (⟨k, hk⟩ : Fin n)))).map (· ∪ UE n k)).flatMap rowF =
      locIdx.flatMap (fun S => (List.range (9 * n + 1)).map (locBit n k S)) := by
  simp only [localClauses, locIdx, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
  rw [loc_row hk _ [true, true, false, false, false, false, false, false, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [true, false, true, true, false, false, false, false, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [false, true, true, true, false, false, false, false, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [true, false, true, false, true, true, true, false, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [false, true, true, false, true, true, true, false, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [true, false, true, false, true, true, false, false, true] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [false, true, true, false, true, true, false, false, true] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [true, false, true, false, true, false, true, true, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]
  rw [loc_row hk _ [false, true, true, false, true, false, true, true, false] (by intro v; rcases v with b | _ | _ | _ | b | b <;> (try cases b) <;> decide)]

theorem encClause_getD_pos {n : ℕ} (c : Finset (Fin n × Bool)) (i : ℕ) (hi : i < n) :
    (QBFBackdoor.encClause c).getD i false = decide ((⟨i, hi⟩, true) ∈ c) := by
  simp [QBFBackdoor.encClause, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]

theorem encClause_getD_neg {n : ℕ} (c : Finset (Fin n × Bool)) (i : ℕ) (hi : i < n) :
    (QBFBackdoor.encClause c).getD (n + i) false = decide ((⟨i, hi⟩, false) ∈ c) := by
  simp [QBFBackdoor.encClause, List.getD_eq_getElem?_getD, List.getElem?_append_right, hi]

theorem ofFn_getD {n : ℕ} (q : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn q).getD i false = q ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem base_row (I : QBFBackdoor.CNFInst) (c : Finset (Fin I.n × Bool)) :
    rowF ((c.image (signLit I)).image SignedLiteral.node ∪ UE I.n I.n) =
      (List.range (9 * I.n + 1)).map (baseBit I.n (List.ofFn I.φ.q) (QBFBackdoor.encClause c)) := by
  apply finRange_map_eq
  intro x hx
  rw [Bool.eq_iff_iff, Finset.image_image]
  by_cases hlt : x < 9 * I.n
  · have hi : x / 9 < I.n := by omega
    have key : (⟨x, hx⟩ : Fin (9 * I.n + 1)) ∈ c.image (SignedLiteral.node ∘ signLit I) ↔
        ∃ b, (⟨x / 9, hi⟩, b) ∈ c ∧ (signLit I (⟨x / 9, hi⟩, b)).vertex.index = x % 9 := by
      simp only [Finset.mem_image, Function.comp]
      constructor
      · rintro ⟨⟨v, b⟩, hc, he⟩
        have he' : 9 * v.val + (signLit I (v, b)).vertex.index = x := congrArg Fin.val he
        have := (signLit I (v, b)).vertex.index_lt
        have hv : v = ⟨x / 9, hi⟩ := by ext; simp only; omega
        subst hv
        exact ⟨b, hc, by omega⟩
      · rintro ⟨b, hc, he⟩
        refine ⟨(⟨x / 9, hi⟩, b), hc, ?_⟩
        apply Fin.ext
        change 9 * (x / 9) + (signLit I (⟨x / 9, hi⟩, b)).vertex.index = x
        omega
    simp only [Finset.mem_union, decide_eq_true_eq, baseBit, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, key, ofFn_getD _ _ hi, encClause_getD_pos _ _ hi, encClause_getD_neg _ _ hi,
      UE, Finset.mem_filter, Finset.mem_univ, true_and, hlt, hi]
    have h9 : x % 9 < 9 := Nat.mod_lt _ (by decide)
    generalize x % 9 = t at h9 ⊢
    cases hq : I.φ.q ⟨x / 9, hi⟩ <;>
      interval_cases t <;> simp [signLit, SignedLiteral.vertex, hq, Vertex.index, Bool.exists_bool]
  · have hno : (⟨x, hx⟩ : Fin (9 * I.n + 1)) ∉ c.image (SignedLiteral.node ∘ signLit I) := by
      simp only [Finset.mem_image, Function.comp, SignedLiteral.node, Fin.ext_iff, node_val,
        not_exists, not_and]
      intro a _ he
      have := (signLit I a).vertex.index_lt
      have := (signLit I a).round.isLt
      omega
    simp [hno, baseBit, UE, hlt]

theorem layers_rows {n : ℕ} (base : List (Finset (Fin (9 * n + 1)))) :
    ∀ d k, k + d = n →
      ((layers base ((List.finRange n).drop k)).map (· ∪ UE n k)).flatMap rowF =
        (List.range' k d).flatMap (fun i => locIdx.flatMap (fun S =>
          (List.range (9 * n + 1)).map (locBit n i S))) ++
        (base.map (· ∪ UE n n)).flatMap rowF := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hdrop : (List.finRange n).drop k = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    subst hk
    rw [hdrop]
    simp [layers]
  | succ d ih =>
    intro k hk
    have hlt : k < n := by omega
    have hdrop : (List.finRange n).drop k = ⟨k, hlt⟩ :: (List.finRange n).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hdrop, layers, List.map_append, List.flatMap_append, local_rows hlt, List.map_map,
      List.range'_succ, List.flatMap_cons, List.append_assoc]
    congr 1
    rw [← ih (k + 1) (by omega)]
    congr 1
    apply List.map_congr_left
    intro C _
    exact insert_UE hlt C

theorem UE_zero (n : ℕ) : UE n 0 = ∅ := by
  ext y; simp [UE]

theorem enc_toPos (φ : Lax689614.PositiveCNF.Formula) :
    PosCNF.enc (toPos φ) = List.replicate φ.nvars true ++ [false] ++
      List.replicate φ.clauses.length true ++ [false] ++ φ.clauses.flatMap rowF := by
  unfold PosCNF.enc
  rw [← flat_get]

theorem g_spec (I : QBFBackdoor.CNFInst) :
    g (QBFBackdoor.encCNF I) = PosCNF.enc (red I) := by
  have hrows : ((layers (literalClauses (signed I)) (List.finRange I.n))).flatMap rowF =
      (List.range I.n).flatMap (fun i => locIdx.flatMap (fun S =>
          (List.range (9 * I.n + 1)).map (locBit I.n i S))) ++
        (List.ofFn I.φ.clause).flatMap (fun c => (List.range (9 * I.n + 1)).map
          (baseBit I.n (List.ofFn I.φ.q) (QBFBackdoor.encClause c))) := by
    have h := layers_rows (literalClauses (signed I)) I.n 0 (by omega)
    simp only [List.drop_zero, UE_zero, Finset.union_empty, List.map_id'] at h
    rw [h, ← List.range_eq_range']
    congr 1
    simp only [literalClauses, signed, List.ofFn_eq_map, List.map_map, List.flatMap_map,
      Function.comp_def]
    congr 1
    funext i
    rw [← List.ofFn_eq_map]
    exact base_row I (I.φ.clause i)
  unfold g
  rw [nOf_enc, qsOf_enc, rowsOf_enc, red, enc_toPos]
  dsimp only [positiveFormula]
  rw [List.flatMap_cons, hrows]
  have hlen : (({dummy I.n} :: layers (literalClauses (signed I)) (List.finRange I.n)).length) =
      1 + 9 * I.n + (List.map QBFBackdoor.encClause (List.ofFn I.φ.clause)).length := by
    simp [layers_length, literalClauses, signed]; ring
  have hd : rowF ({dummy I.n} : Finset (Fin (9 * I.n + 1))) =
      (List.range (9 * I.n + 1)).map (fun x => x == 9 * I.n) := by
    apply finRange_map_eq
    intro x hx
    simp [dummy, Fin.ext_iff]
    rfl
  rw [hlen, hd, List.flatMap_map]
  simp only [List.append_assoc]

end ArcKayles192.PSPACE.SchaeferSpec

end

section

open Turing.MultiTapeTM

theorem solution :
    OptimalQueuingComplexity.Restless.PolyReduces QBFBackdoor.encCNF
      (fun I : QBFBackdoor.CNFInst => I.φ.holds)
      ArcKayles192.PSPACE.PosCNF.enc ArcKayles192.PSPACE.posCNF := by
  refine ⟨ArcKayles192.PSPACE.Schaefer.red, ?_, ArcKayles192.PSPACE.Schaefer.red_correct⟩
  obtain ⟨h⟩ := Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr ArcKayles192.PSPACE.SchaeferPoly.g_ptime)
  refine ⟨{ h with outputsFun := fun a => ?_ }⟩
  have := h.outputsFun (QBFBackdoor.encCNF a)
  simp only [encBits_apply, ArcKayles192.PSPACE.SchaeferSpec.g_spec] at this
  exact this

end
