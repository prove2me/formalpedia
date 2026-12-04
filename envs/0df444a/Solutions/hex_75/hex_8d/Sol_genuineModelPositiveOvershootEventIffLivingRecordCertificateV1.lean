-- Prove2me | solution 1 for genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:00:02.177704+00:00
-- url     : https://prove2.me/submissions/ba6165fc-2bbf-4a2a-ae6c-53d735908177

import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables

open Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
open scoped NNReal Topology

private theorem killedPositiveOvershootAtGivenLabelIffRecordCertificateV1
    {Ω : Type} (Y : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal) (w : Ω)
    (x y : ℝ) (hx0 : Y 0 w ≤ x) (hy : 0 ≤ y) (s : NNReal) :
    (PassageFinite Y D x w ∧ passageFiniteTime Y D x w = s ∧ y < Y s w-x) ↔
    (0 < s ∧ (s:WithTop NNReal) < D w ∧
      (∀ r < s, Y r w ≤ x) ∧ y < Y s w-x) := by
  classical
  let E : Set (WithTop NNReal) := (fun r : NNReal => (r:WithTop NNReal)) ''
    {r : NNReal | 0 < r ∧ (r:WithTop NNReal) < D w ∧ x < Y r w}
  have hE : strictUpcrossing Y D x w = sInf E := rfl
  constructor
  · rintro ⟨hF,hs,hY⟩
    have he : strictUpcrossing Y D x w = (s:WithTop NNReal) := by
      have hn : strictUpcrossing Y D x w ≠ ⊤ := hF
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
      change (strictUpcrossing Y D x w).untopD 0 = s at hs
      rw [← hv,WithTop.untopD_coe] at hs
      simpa only [hs] using hv.symm
    have hs0 : 0 < s := by
      by_contra! h
      have h : s = 0 := le_antisymm h zero_le
      rw [h] at hY
      linarith
    have hS : (s:WithTop NNReal) < D w := by
      have hn : E.Nonempty := by
        by_contra! hn
        have hh : strictUpcrossing Y D x w = ⊤ := by rw [hE,hn,sInf_empty]
        exact hF hh
      obtain ⟨_,⟨r,hr,rfl⟩⟩ := hn
      have hle : (s:WithTop NNReal) ≤ r := by rw [← he,hE]; exact sInf_le ⟨r,hr,rfl⟩
      exact hle.trans_lt hr.2.1
    refine ⟨hs0,hS,?_,hY⟩
    intro r hr
    by_cases hr0 : r = 0
    · simpa only [hr0] using hx0
    · apply le_of_not_gt
      intro hx
      have hl : strictUpcrossing Y D x w ≤ (r:WithTop NNReal) := by
        rw [hE]
        exact sInf_le ⟨r,⟨pos_of_ne_zero hr0,
          (WithTop.coe_lt_coe.mpr hr).trans hS,hx⟩,rfl⟩
      rw [he,WithTop.coe_le_coe] at hl
      exact hr.not_ge hl
  · rintro ⟨hs,hS,hEarly,hY⟩
    have hx : x < Y s w := by linarith
    have he : strictUpcrossing Y D x w = (s:WithTop NNReal) := by
      rw [hE]
      apply le_antisymm
      · exact sInf_le ⟨s,⟨hs,hS,hx⟩,rfl⟩
      · apply le_sInf
        rintro _ ⟨r,hr,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! h
        exact hr.2.2.not_ge (hEarly r h)
    have hF : PassageFinite Y D x w := by
      change strictUpcrossing Y D x w ≠ ⊤
      rw [he]
      exact ne_of_lt (WithTop.coe_lt_top s)
    exact ⟨hF,by simp only [passageFiniteTime,he,WithTop.untopD_coe],hY⟩

theorem solution
    {Ω : Type} (F H FL HL : NNReal → Ω → ℝ) (E : Ω → WithTop NNReal) (w : Ω)
    (x y : ℝ) (hy : 0 < y) (h0 : H 0 w ≤ x) (T S : Set ℝ) :
    let t := passageFiniteTime H E x w
    ((PassageFinite H E x w ∧ F t w-FL t w ∈ T ∧ FL t w ∈ S ∧
      x-HL t w ∈ Icc 0 x ∧ y < H t w-x) ↔
    (∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < E w ∧
      (∀ r < s, H r w ≤ x) ∧ x < H s w ∧ HL s w ∈ Icc 0 x ∧
      H s w-x ∈ Ioi y ∧ x-HL s w ∈ Icc 0 x ∧
      F s w-FL s w ∈ T ∧ FL s w ∈ S)) := by
  dsimp only
  let t := passageFiniteTime H E x w
  constructor
  · rintro ⟨hFin,hT,hS,hUnder,hY⟩
    obtain ⟨ht,hE,hPre,_⟩ :=
      (killedPositiveOvershootAtGivenLabelIffRecordCertificateV1 H E w x y h0 hy.le t).mp
        ⟨hFin,rfl,hY⟩
    have hgt : x < H t w := by linarith
    have hUnder' : HL t w ∈ Icc 0 x := ⟨by linarith [hUnder.2],by linarith [hUnder.1]⟩
    exact ⟨t,ht,hE,hPre,hgt,hUnder',hY,hUnder,hT,hS⟩
  · rintro ⟨s,hs,hE,hPre,_,_,hY,hUnder,hT,hS⟩
    obtain ⟨hFin,he,_⟩ :=
      (killedPositiveOvershootAtGivenLabelIffRecordCertificateV1 H E w x y h0 hy.le s).mpr
        ⟨hs,hE,hPre,hY⟩
    exact ⟨hFin,by rwa [he],by rwa [he],by rwa [he],by rwa [he]⟩
