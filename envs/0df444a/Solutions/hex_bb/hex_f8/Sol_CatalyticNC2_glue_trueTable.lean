-- Prove2me | solution 1 for CatalyticNC2.glue_trueTable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:05:54.202482+00:00
-- url     : https://prove2.me/submissions/948062a1-a728-4d29-ab3a-dbfeb81c2b78

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

namespace CatalyticNC2.Sol_glue_trueTable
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

theorem sumOver_reparam (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W) :
    sumOver J s F = sumOver J s' (fun t => F (fun c => if c ∈ J then t c else s c)) := by
  unfold sumOver
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun t c => if c ∈ J then t c else s' c)
    (fun t c => if c ∈ J then t c else s c) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    congr 1
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact ht c hc

theorem sumOver_eq_of (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W)
    (h : ∀ t t' : CutStates w W, (∀ c ∈ J, t c = t' c) → (∀ c, c ∉ J → t c = s c) →
      (∀ c, c ∉ J → t' c = s' c) → F t = F t') :
    sumOver J s F = sumOver J s' F := by
  rw [sumOver_reparam J s s' F]
  refine sumOver_congr fun t ht => ?_
  refine h _ t (fun c hc => by simp only [hc, if_true]) (fun c hc => by simp only [hc, if_false])
    ht

theorem livesOn_trueTable (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w)) :
    LivesOn (trueTable M X) X := by
  intro s s' h
  unfold trueTable
  refine sumOver_eq_of _ _ _ _ fun t t' hJ ht ht' => ?_
  have key : ∀ c, c ∈ leftCuts X ∪ rightCuts X → t c = t' c := by
    intro c hc
    by_cases hi : c ∈ interiorCuts X
    · exact hJ c hi
    · rw [ht c hi, ht' c hi]
      apply h
      simp only [boundaryCuts, interiorCuts, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hc hi ⊢
      tauto
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [key i.castSucc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
    key i.succ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]

theorem interior_union {A B : Finset (Fin w)} (hAB : Disjoint A B) :
    (interiorCuts B ∪ interiorCuts A) ∪ junctionCuts A B = interiorCuts (A ∪ B) := by
  ext c
  simp only [junctionCuts, interiorCuts, leftCuts_union, rightCuts_union, Finset.mem_union,
    Finset.mem_inter]
  tauto

theorem interior_disj {A B : Finset (Fin w)} (hAB : Disjoint A B) :
    Disjoint (interiorCuts B) (interiorCuts A) := by
  rw [Finset.disjoint_left]
  intro c
  have h1 := left_disj hAB c
  simp only [interiorCuts, Finset.mem_inter]
  tauto

theorem interior_junction_disj {A B : Finset (Fin w)} (hAB : Disjoint A B) :
    Disjoint (interiorCuts B ∪ interiorCuts A) (junctionCuts A B) := by
  rw [Finset.disjoint_left]
  intro c
  have h1 := left_disj hAB c
  have h2 := right_disj hAB c
  simp only [interiorCuts, junctionCuts, Finset.mem_inter, Finset.mem_union]
  tauto

theorem boundary_not_interior {A B : Finset (Fin w)} (hAB : Disjoint A B) (c : Fin (w + 1))
    (hc : c ∈ boundaryCuts B) : c ∉ interiorCuts A := by
  have h1 := left_disj hAB c
  have h2 := right_disj hAB c
  simp only [interiorCuts, boundaryCuts, Finset.mem_inter, Finset.mem_union,
    Finset.mem_sdiff] at hc ⊢
  tauto

theorem left_not_interior {A B : Finset (Fin w)} (hAB : Disjoint A B) (c : Fin (w + 1))
    (hc : c ∈ leftCuts A) : c ∉ interiorCuts B := by
  have h1 := left_disj hAB c
  simp only [interiorCuts, Finset.mem_inter]
  tauto

theorem right_not_interior {A B : Finset (Fin w)} (hAB : Disjoint A B) (c : Fin (w + 1))
    (hc : c ∈ rightCuts A) : c ∉ interiorCuts B := by
  have h1 := right_disj hAB c
  simp only [interiorCuts, Finset.mem_inter]
  tauto

end CatalyticNC2.Sol_glue_trueTable

open CatalyticNC2.Sol_glue_trueTable in
theorem solution {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (A B : Finset (Fin w)) (hAB : Disjoint A B) :
    glue A B (trueTable M A) (trueTable M B) = trueTable M (A ∪ B) := by
  have hprod : ∀ t : CutStates w W, trueTable M A t * trueTable M B t =
      sumOver (interiorCuts B ∪ interiorCuts A) t (fun u =>
        (∏ i ∈ A, M i (u i.castSucc) (u i.succ)) * ∏ i ∈ B, M i (u i.castSucc) (u i.succ)) := by
    intro t
    refine Eq.trans ?_ (sumOver_sumOver (interior_disj hAB) t _)
    calc trueTable M A t * trueTable M B t
        = sumOver (interiorCuts A) t (fun u =>
            (∏ i ∈ A, M i (u i.castSucc) (u i.succ)) * trueTable M B t) :=
          sumOver_mul_const (interiorCuts A) t
            (fun u => ∏ i ∈ A, M i (u i.castSucc) (u i.succ)) (trueTable M B t)
      _ = sumOver (interiorCuts A) t (fun u => sumOver (interiorCuts B) u fun v =>
            (∏ i ∈ A, M i (v i.castSucc) (v i.succ)) *
              ∏ i ∈ B, M i (v i.castSucc) (v i.succ)) := by
          refine sumOver_congr fun u hu => ?_
          rw [livesOn_trueTable M B t u fun c hc =>
            (hu c (boundary_not_interior hAB c hc)).symm]
          refine Eq.trans (const_mul_sumOver (interiorCuts B) u
            (fun v => ∏ i ∈ B, M i (v i.castSucc) (v i.succ)) _) ?_
          refine sumOver_congr fun v hv => ?_
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [hv i.castSucc (left_not_interior hAB _ (Finset.mem_image_of_mem _ hi)),
            hv i.succ (right_not_interior hAB _ (Finset.mem_image_of_mem _ hi))]
  funext s
  calc glue A B (trueTable M A) (trueTable M B) s
      = sumOver (junctionCuts A B) s (fun t => sumOver (interiorCuts B ∪ interiorCuts A) t
          (fun u => (∏ i ∈ A, M i (u i.castSucc) (u i.succ)) *
            ∏ i ∈ B, M i (u i.castSucc) (u i.succ))) :=
        sumOver_congr fun t _ => hprod t
    _ = sumOver (interiorCuts (A ∪ B)) s (fun u => (∏ i ∈ A, M i (u i.castSucc) (u i.succ)) *
            ∏ i ∈ B, M i (u i.castSucc) (u i.succ)) := by
        rw [sumOver_sumOver (interior_junction_disj hAB), interior_union hAB]
    _ = trueTable M (A ∪ B) s :=
        sumOver_congr fun t _ => (Finset.prod_union hAB).symm
