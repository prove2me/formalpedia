-- Prove2me | solution 1 for ssc_tm_frame_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.677877+00:00
-- url     : https://prove2.me/submissions/15a3e0ad-5ea7-4e44-986b-60fea4fe9c02

import Definitions.hex_ba.hex_24.Def_SscCallFrame
import Mathlib.Data.List.GetD


theorem solution (word left : List Ssc.Symbol) (b : ℕ) (hi base : ℤ) (q : ℕ) :
    Ssc.SameInterval base (-(b:ℤ)) hi (Turing.TM0.init word,0)
      ((⟨0,Ssc.frameTape word left b⟩ : Ssc.Cfg q),base) := by
  refine ⟨rfl,by simp,?_⟩
  intro j low _
  change (Ssc.frameTape word left b).nth (j+base-base)=(Turing.Tape.mk₂ [] word).nth (j-0)
  rw [add_sub_cancel_right,sub_zero]
  cases j with
  | ofNat n =>
    simp [Ssc.frameTape,Turing.Tape.mk₂]
  | negSucc n =>
    have room : n<b := by omega
    change (Turing.ListBlank.mk (List.replicate b Ssc.Symbol.blank++ .blank::word.reverse++left)).nth n=
      (Turing.ListBlank.mk ([]:List Ssc.Symbol)).nth n
    simp only [Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD,List.append_assoc,List.cons_append]
    rw [List.getElem?_append_left (by simpa using room),List.getElem?_replicate_of_lt room]
    rfl
