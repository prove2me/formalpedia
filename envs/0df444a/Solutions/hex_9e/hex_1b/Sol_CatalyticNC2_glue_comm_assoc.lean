-- Prove2me | solution 1 for CatalyticNC2.glue_comm_assoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:05:50.174075+00:00
-- url     : https://prove2.me/submissions/ec21d41f-09b0-4433-9d3d-2c503e74200f

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

namespace CatalyticNC2.Sol_glue_comm_assoc
open Finset

variable {w W : ℕ}

theorem sumOver_congr {J : Finset (Fin (w + 1))} {s : CutStates w W} {F G : Table w W}
    (h : ∀ t : CutStates w W, (∀ c, c ∉ J → t c = s c) → F t = G t) :
    sumOver J s F = sumOver J s G := by
  unfold sumOver
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · exact h t ht
  · rfl

theorem sumOver_mul_const (J : Finset (Fin (w + 1))) (s : CutStates w W) (F : Table w W)
    (a : ZMod 2) : sumOver J s F * a = sumOver J s (fun t => F t * a) := by
  unfold sumOver
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem const_mul_sumOver (J : Finset (Fin (w + 1))) (s : CutStates w W) (F : Table w W)
    (a : ZMod 2) : a * sumOver J s F = sumOver J s (fun t => a * F t) := by
  unfold sumOver
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem sumOver_sumOver {J1 J2 : Finset (Fin (w + 1))} (hd : Disjoint J1 J2)
    (s : CutStates w W) (F : Table w W) :
    sumOver J2 s (fun t => sumOver J1 t F) = sumOver (J1 ∪ J2) s F := by
  unfold sumOver
  have h1 : ∀ t : CutStates w W,
      (if ∀ c, c ∉ J2 → t c = s c then
          ∑ u : CutStates w W, if ∀ c, c ∉ J1 → u c = t c then F u else 0 else 0) =
        ∑ u : CutStates w W,
          if (∀ c, c ∉ J2 → t c = s c) ∧ (∀ c, c ∉ J1 → u c = t c) then F u else 0 := by
    intro t
    by_cases h : ∀ c, c ∉ J2 → t c = s c
    · rw [if_pos h]
      exact Finset.sum_congr rfl fun u _ =>
        if_congr (Iff.intro (fun h' => ⟨h, h'⟩) (fun h' => h'.2)) rfl rfl
    · rw [if_neg h]
      exact (Finset.sum_eq_zero fun u _ => if_neg fun h' => h h'.1).symm
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : ∀ c, c ∉ J1 ∪ J2 → u c = s c
  · rw [if_pos hu, Finset.sum_eq_single (fun c => if c ∈ J2 then u c else s c)]
    · rw [if_pos]
      refine ⟨fun c hc => by simp only [hc, if_false], fun c hc => ?_⟩
      by_cases h2 : c ∈ J2
      · simp only [h2, if_true]
      · simp only [h2, if_false]
        exact hu c (by simp only [Finset.mem_union, hc, h2, or_self, not_false_eq_true])
    · intro t _ ht
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply ht
      funext c
      by_cases hc : c ∈ J2
      · simp only [hc, if_true]
        exact (h2 c (Finset.disjoint_right.mp hd hc)).symm
      · simp only [hc, if_false]
        exact h1 c hc
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hu]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hu
    intro c hc
    rw [Finset.mem_union, not_or] at hc
    rw [h2 c hc.1, h1 c hc.2]

theorem leftCuts_union (A B : Finset (Fin w)) :
    leftCuts (A ∪ B) = leftCuts A ∪ leftCuts B := Finset.image_union _ _

theorem rightCuts_union (A B : Finset (Fin w)) :
    rightCuts (A ∪ B) = rightCuts A ∪ rightCuts B := Finset.image_union _ _

theorem left_disj {A B : Finset (Fin w)} (h : Disjoint A B) (c : Fin (w + 1)) :
    c ∈ leftCuts A → c ∈ leftCuts B → False := by
  simp only [leftCuts, Finset.mem_image]
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  rw [Fin.castSucc_inj] at hab
  subst hab
  exact Finset.disjoint_left.mp h ha hb

theorem right_disj {A B : Finset (Fin w)} (h : Disjoint A B) (c : Fin (w + 1)) :
    c ∈ rightCuts A → c ∈ rightCuts B → False := by
  simp only [rightCuts, Finset.mem_image]
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  rw [Fin.succ_inj] at hab
  subst hab
  exact Finset.disjoint_left.mp h ha hb

theorem junction_disj {A B C : Finset (Fin w)} (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Disjoint (junctionCuts A B) (junctionCuts (A ∪ B) C) := by
  rw [Finset.disjoint_left]
  intro c
  have h2 := left_disj hAC c
  have h3 := left_disj hBC c
  have h5 := right_disj hAC c
  have h6 := right_disj hBC c
  simp only [junctionCuts, leftCuts_union, rightCuts_union, Finset.mem_union,
    Finset.mem_inter]
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

theorem junction_disj' {A B C : Finset (Fin w)} (hAB : Disjoint A B) (hAC : Disjoint A C) :
    Disjoint (junctionCuts B C) (junctionCuts A (B ∪ C)) := by
  rw [Finset.disjoint_left]
  intro c
  have h1 := left_disj hAB c
  have h2 := left_disj hAC c
  have h4 := right_disj hAB c
  have h5 := right_disj hAC c
  simp only [junctionCuts, leftCuts_union, rightCuts_union, Finset.mem_union,
    Finset.mem_inter]
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

theorem boundary_not_junction {A B C : Finset (Fin w)} (hAC : Disjoint A C)
    (hBC : Disjoint B C) (c : Fin (w + 1)) (hc : c ∈ boundaryCuts C) :
    c ∉ junctionCuts A B := by
  have h2 := left_disj hAC c
  have h3 := left_disj hBC c
  have h5 := right_disj hAC c
  have h6 := right_disj hBC c
  simp only [junctionCuts, boundaryCuts, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff] at hc ⊢
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

theorem junction_union_eq (A B C : Finset (Fin w)) :
    junctionCuts A B ∪ junctionCuts (A ∪ B) C = junctionCuts B C ∪ junctionCuts A (B ∪ C) := by
  ext c
  simp only [junctionCuts, leftCuts_union, rightCuts_union, Finset.mem_union,
    Finset.mem_inter]
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

end CatalyticNC2.Sol_glue_comm_assoc

open CatalyticNC2.Sol_glue_comm_assoc in
theorem solution {w W : ℕ} (A B C : Finset (Fin w))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (P Q R : Table w W) (hP : LivesOn P A) (hQ : LivesOn Q B) (hR : LivesOn R C) :
    glue A B P Q = glue B A Q P ∧
      glue (A ∪ B) C (glue A B P Q) R = glue A (B ∪ C) P (glue B C Q R) := by
  refine ⟨?_, ?_⟩
  · funext s
    have hJ : junctionCuts A B = junctionCuts B A := by
      unfold junctionCuts
      exact Finset.union_comm _ _
    simp only [glue]
    rw [hJ]
    exact sumOver_congr fun t _ => mul_comm _ _
  · have hd1 := junction_disj (A := A) (B := B) hAC hBC
    have hd2 := junction_disj' (A := A) (B := B) (C := C) hAB hAC
    have hRc := boundary_not_junction (A := A) (B := B) hAC hBC
    have hPc := boundary_not_junction (A := B) (B := C) hAB.symm hAC.symm
    have hset := junction_union_eq A B C
    funext s
    have lhs : glue (A ∪ B) C (glue A B P Q) R s =
        sumOver (junctionCuts A B ∪ junctionCuts (A ∪ B) C) s (fun t => P t * Q t * R t) := by
      simp only [glue]
      refine Eq.trans ?_ (sumOver_sumOver hd1 s _)
      refine sumOver_congr fun t _ => ?_
      rw [sumOver_mul_const]
      refine sumOver_congr fun u hu => ?_
      congr 1
      exact hR _ _ fun c hc => (hu c (hRc c hc)).symm
    have rhs : glue A (B ∪ C) P (glue B C Q R) s =
        sumOver (junctionCuts B C ∪ junctionCuts A (B ∪ C)) s (fun t => P t * Q t * R t) := by
      simp only [glue]
      refine Eq.trans ?_ (sumOver_sumOver hd2 s _)
      refine sumOver_congr fun t _ => ?_
      rw [const_mul_sumOver]
      refine sumOver_congr fun u hu => ?_
      rw [mul_assoc]
      congr 1
      exact hP _ _ fun c hc => (hu c (hPc c hc)).symm
    rw [lhs, rhs, hset]
