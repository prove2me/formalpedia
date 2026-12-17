-- Prove2me | solution 1 for StableFairRandom.proposition_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:06.31248+00:00
-- url     : https://prove2.me/submissions/7a0a2a7c-d7d7-455d-887b-569c17ce62b1

import Theorems.hex_52.hex_0c.Thm_CombOpt_MatroidPolytope_isMaxWeightIndep_iff
import Mathlib
import Definitions.hex_d0.hex_00.Def_StableFairRandom_MatroidModel
open StableFairRandom
open CombOpt.MatroidPolytope
private theorem restricted_mat {E : Type*} [DecidableEq E] (F : Set (Finset E))
    (hF : IsMatroidFamily F) (X : Finset E) : IsMatroid (fun Y => Y ⊆ X ∧ Y ∈ F) := by
  let P := fun Y => Y ⊆ X ∧ Y ∈ F
  obtain ⟨Y,hY⟩ := hF.nonempty
  have le_card (A J K : Finset E) (hJ : IsBasisOf P A J) (hK : IsBasisOf P A K) : K.card ≤ J.card := by
    by_contra! h
    obtain ⟨a,ha,haj,hi⟩ := hF.augment J hJ.2.1.2 K hK.2.1.2 h
    have eq := hJ.2.2 (insert a J) (Finset.subset_insert ..)
      (Finset.insert_subset (hK.1 ha) hJ.1) ⟨Finset.insert_subset (hK.2.1.1 ha) hJ.2.1.1,hi⟩
    exact haj (eq ▸ Finset.mem_insert_self a J)
  exact ⟨⟨⟨Finset.empty_subset _,hF.hereditary Y hY _ (Finset.empty_subset _)⟩,
    fun A B h H => ⟨h.trans H.1,hF.hereditary B H.2 A h⟩⟩,fun A J K H L =>
    le_antisymm (le_card A K J L H) (le_card A J K H L)⟩

private theorem report_weight {E : Type*} {wk : E → ℝ} {S : Set E} {w : Option E → ℝ}
    (hw : IsConsistentWeight (reportOf wk) S w) {a b : Option E}
    (ha : ∀ j, a = some j → j ∈ S) (hb : ∀ j, b = some j → j ∈ S) :
    StrictPref (reportOf wk) a b ↔ w b < w a := by
  refine ⟨(hw.2 a b ha hb).1,?_⟩
  intro hh
  rcases lt_trichotomy (optW wk b) (optW wk a) with h|h|h
  · exact ⟨h.le,not_le.mpr h⟩
  · have eq := (hw.2 a b ha hb).2 ⟨h.le,h.ge⟩
    linarith
  · have rev := (hw.2 b a hb ha).1 ⟨h.le,not_le.mpr h⟩
    linarith

private theorem local_ordinal {E : Type*} [Fintype E] [DecidableEq E] (F : Set (Finset E))
    (hF : IsMatroidFamily F) (wk : E → ℝ) (S : Set E)
    (hdom : ∀ Y ∈ F, ∀ i ∈ Y, i ∈ S) (hn : ∀ a ∈ S, 0 ≤ wk a)
    (w : Option E → ℝ) (hw : IsConsistentWeight (reportOf wk) S w) (X : Finset E) :
    weightChoice F w X = orderChoice F (reportOf wk) X := by
  classical
  let P := fun Y => Y ⊆ X ∧ Y ∈ F
  ext Y
  have sub (a b : E) (hab : a ≠ b) : (insert a Y).erase b = insert a (Y.erase b) :=
    Finset.erase_insert_of_ne hab
  constructor
  · rintro ⟨hY,hF',hm⟩
    have hh : IsMaxWeightIndep P (fun a => w (some a)) Y := ⟨⟨hY,hF'⟩,fun Z hZ => hm Z hZ.1 hZ.2⟩
    obtain ⟨_,adds,swaps⟩ := (isMaxWeightIndep_iff P (restricted_mat F hF X) _ Y ⟨hY,hF'⟩).mp hh
    refine ⟨hY,hF',?_⟩
    rintro ⟨b,hb,a,ha,hay,hp,hi⟩
    have aa : a ∈ S := hdom _ hi a (Finset.mem_insert_self ..)
    have lt := (report_weight hw (by rintro j ⟨⟩; exact aa)
      (fun j he => hdom Y hF' j (hb j he))).mp hp
    cases b with
    | none =>
      rw [hw.1] at lt
      exact lt.not_ge (adds a hay ⟨Finset.insert_subset ha hY,hi⟩)
    | some b =>
      have hb := hb b rfl
      have ne : a ≠ b := fun he => hay (he ▸ hb)
      exact lt.not_ge (swaps a b hay hb ⟨(Finset.erase_subset ..).trans (Finset.insert_subset ha hY),sub a b ne ▸ hi⟩)
  · rintro ⟨hY,hF',hlocal⟩
    have nn (a) (ha : a ∈ Y) : 0 ≤ w (some a) := by
      by_contra! h
      rw [← hw.1] at h
      have hs := hdom Y hF' a ha
      have H := (report_weight hw (a := none) (b := some a) (by simp) (by rintro j ⟨⟩; exact hs)).mpr h
      exact H.2 (hn a hs)
    have hm : IsMaxWeightIndep P (fun a => w (some a)) Y := by
      apply (isMaxWeightIndep_iff P (restricted_mat F hF X) _ Y ⟨hY,hF'⟩).mpr
      refine ⟨nn,?_,?_⟩
      · intro a ha hi
        by_contra! h
        have aa := hdom _ hi.2 a (Finset.mem_insert_self ..)
        apply hlocal
        exact ⟨none,by simp,a,hi.1 (Finset.mem_insert_self ..),ha,
          (report_weight hw (by rintro j ⟨⟩; exact aa) (by simp)).mpr (hw.1 ▸ h),hi.2⟩
      · intro a b ha hb hi
        by_contra! h
        have ne : a ≠ b := fun he => ha (he ▸ hb)
        have aa : a ∈ (insert a Y).erase b := Finset.mem_erase.mpr ⟨ne,Finset.mem_insert_self ..⟩
        apply hlocal
        exact ⟨some b,by rintro j ⟨⟩; exact hb,a,hi.1 aa,ha,(report_weight hw
          (by rintro j ⟨⟩; exact hdom _ hi.2 a aa)
          (by rintro j ⟨⟩; exact hdom _ hF' b hb)).mpr h,sub a b ne ▸ hi.2⟩
    exact ⟨hY,hF',fun Z hZ HZ => hm.2 Z ⟨hZ,HZ⟩⟩

theorem solution {E : Type*} [Fintype E] [DecidableEq E] (F : Set (Finset E))
    (hF : IsMatroidFamily F) (wk : E → ℝ) (hwk : ∀ a, 0 ≤ wk a) (w : Option E → ℝ)
    (hw : IsConsistentWeight (reportOf wk) Set.univ w) (X : Finset E) :
    weightChoice F w X = orderChoice F (reportOf wk) X := by
  exact local_ordinal F hF wk Set.univ (by simp) (fun a _ => hwk a) w hw X
