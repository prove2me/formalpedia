-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.simultaneous_winning_under_reply_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T07:55:36.731593+00:00
-- url     : https://prove2.me/submissions/89d24a5d-894a-4348-a023-fcca6676eff2

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SimultaneousReplyEncoding

theorem transport {α β γ δ : Type} (n q : ℕ)
    (targetLegal : List (List α) → Prop) (sourceLegal : List (List γ) → Prop)
    (allowed : α → Prop)
    (encode : α → γ) (decode : δ → β)
    (targetTest : β → α → Prop) (sourceTest : δ → γ → Prop)
    (g : ℕ → List (List γ) → List δ)
    (a₀ : α) (b₀ : β) (c₀ : γ) (d₀ : δ)
    (hshape : ∀ H,targetLegal H → H.length=n ∧ ∀ B∈H,B.length=q ∧ ∀ a∈B,allowed a)
    (hlegal : ∀ H,targetLegal H → sourceLegal (H.map (List.map encode)))
    (hcount : ∀ H,targetLegal H → ∀ t,t<n →
      (g t ((H.take t).map (List.map encode))).length=q)
    (htransport : ∀ a,allowed a → ∀ y,sourceTest y (encode a) → targetTest (decode y) a)
    (hwin : ∀ K,sourceLegal K → ∃ t,t<n ∧ ∃ j,j<q ∧
      sourceTest ((g t (K.take t)).getD j d₀) ((K.getD t []).getD j c₀)) :
    ∀ H,targetLegal H → ∃ t,t<n ∧ ∃ j,j<q ∧
      targetTest (((g t ((H.take t).map (List.map encode))).map decode).getD j b₀)
        ((H.getD t []).getD j a₀) := by
  intro H hH
  obtain ⟨t,ht,j,hj,hpass⟩ := hwin (H.map (List.map encode)) (hlegal H hH)
  have htH : t<H.length := by rw [(hshape H hH).1];exact ht
  have hBmem : H.getD t []∈H := by
    rw [List.getD_eq_getElem _ _ htH]
    exact List.getElem_mem _
  have hjB : j<(H.getD t []).length := by rw [((hshape H hH).2 _ hBmem).1];exact hj
  have hjg : j<(g t ((H.take t).map (List.map encode))).length := by
    rw [hcount H hH t ht];exact hj
  have hprefix : (H.map (List.map encode)).take t=(H.take t).map (List.map encode) :=
    List.map_take.symm
  have houter : (H.map (List.map encode)).getD t []=(H.getD t []).map encode := by
    rw [List.getD_eq_getElem _ _ (by simpa using htH),List.getElem_map,
      List.getD_eq_getElem H [] htH]
  have hreply : (((H.map (List.map encode)).getD t []).getD j c₀)=
      encode ((H.getD t []).getD j a₀) := by
    rw [houter,List.getD_eq_getElem _ _ (by simpa using hjB),List.getElem_map,
      List.getD_eq_getElem _ _ hjB]
  have houtput : (((g t ((H.take t).map (List.map encode))).map decode).getD j b₀)=
      decode ((g t ((H.take t).map (List.map encode))).getD j d₀) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjg),List.getElem_map,
      List.getD_eq_getElem _ _ hjg]
  rw [hprefix,hreply] at hpass
  refine ⟨t,ht,j,hj,?_⟩
  rw [houtput]
  apply htransport _ (((hshape H hH).2 _ hBmem).2 _ ?_) _ hpass
  rw [List.getD_eq_getElem _ _ hjB]
  exact List.getElem_mem _
end StudentTeacher976.Adaptivity.SimultaneousReplyEncoding
end

section
open StudentTeacher976.Adaptivity
theorem solution {α β γ δ : Type} (n q : ℕ)
    (targetLegal : List (List α) → Prop) (sourceLegal : List (List γ) → Prop)
    (allowed : α → Prop)
    (encode : α → γ) (decode : δ → β)
    (targetTest : β → α → Prop) (sourceTest : δ → γ → Prop)
    (g : ℕ → List (List γ) → List δ)
    (a₀ : α) (b₀ : β) (c₀ : γ) (d₀ : δ)
    (hshape : ∀ H,targetLegal H → H.length=n ∧ ∀ B∈H,B.length=q ∧ ∀ a∈B,allowed a)
    (hlegal : ∀ H,targetLegal H → sourceLegal (H.map (List.map encode)))
    (hcount : ∀ H,targetLegal H → ∀ t,t<n →
      (g t ((H.take t).map (List.map encode))).length=q)
    (htransport : ∀ a,allowed a → ∀ y,sourceTest y (encode a) → targetTest (decode y) a)
    (hwin : ∀ K,sourceLegal K → ∃ t,t<n ∧ ∃ j,j<q ∧
      sourceTest ((g t (K.take t)).getD j d₀) ((K.getD t []).getD j c₀)) :
    ∀ H,targetLegal H → ∃ t,t<n ∧ ∃ j,j<q ∧
      targetTest (((g t ((H.take t).map (List.map encode))).map decode).getD j b₀)
        ((H.getD t []).getD j a₀) := SimultaneousReplyEncoding.transport n q targetLegal sourceLegal allowed encode decode targetTest sourceTest g a₀ b₀ c₀ d₀ hshape hlegal hcount htransport hwin
end
