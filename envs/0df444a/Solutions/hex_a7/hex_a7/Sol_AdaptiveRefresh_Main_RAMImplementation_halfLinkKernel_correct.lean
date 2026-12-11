-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.halfLinkKernel_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:16:54.074699+00:00
-- url     : https://prove2.me/submissions/2b953c2c-2fb7-46e0-b734-ce385eae4cd9

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem listNext_cons (h : ℕ) (l : List ℕ) (x : ℕ) :
    listNext (h :: l) x = if h = x then l.headD 0 else listNext l x := by
  cases l with
  | nil => simp [listNext]
  | cons y rest => simp [listNext]

private theorem listNext_of_not_mem (l : List ℕ) (h : ℕ) (hnew : h ∉ l) :
    listNext l h = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [List.mem_cons, not_or] at hnew
      rw [listNext, if_neg (Ne.symm hnew.1), ih hnew.2]

private lemma getLastD_cons_cons (a b : ℕ) (l : List ℕ) :
    (a :: b :: l).getLastD 0 = (b :: l).getLastD 0 := by
  simp [List.getLastD_eq_getLast?]

private lemma getLastD_mem_cons (a : ℕ) (l : List ℕ) :
    (a :: l).getLastD 0 ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [getLastD_cons_cons]
    exact List.mem_cons_of_mem a (ih b)

private theorem listNext_append_singleton (l : List ℕ) (a x : ℕ)
    (hnd : l.Nodup) (ha : a ∉ l) (hxpos : 0 < x) (hx : x ∈ l ++ [a]) :
    listNext (l ++ [a]) x = if x = l.getLastD 0 then a else listNext l x := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.mem_singleton] at hx
    subst x
    simp [listNext, hxpos.ne']
  | cons b bs ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ha
    cases bs with
    | nil =>
      change listNext [b, a] x = if x = b then a else listNext [b] x
      by_cases hb : b = x
      · subst x; simp [listNext]
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (hb rfl).elim
        · simp [listNext, hb, Ne.symm hb]
    | cons c cs =>
      have hgl : (b :: c :: cs).getLastD 0 = (c :: cs).getLastD 0 :=
        getLastD_cons_cons b c cs
      have hne : b ≠ (c :: cs).getLastD 0 :=
        fun hc => hnd.1 (hc ▸ getLastD_mem_cons c cs)
      rw [List.cons_append, List.cons_append, listNext, listNext, hgl]
      by_cases hb : b = x
      · subst x; rw [if_pos rfl, if_neg hne, if_pos rfl]
      · have hx' : x ∈ (c :: cs) ++ [a] := by
          rw [List.cons_append, List.mem_cons] at hx
          exact hx.resolve_left (Ne.symm hb)
        have h1 := ih hnd.2 ha.2 hx'
        rw [if_neg hb, ← List.cons_append, h1]
        by_cases hxl : x = (c :: cs).getLastD 0
        · rw [if_pos hxl, if_pos hxl]
        · rw [if_neg hxl, if_neg hxl, if_neg hb]

private theorem reverse_getLastD (l : List ℕ) : l.reverse.getLastD 0 = l.headD 0 := by
  cases l with
  | nil => rfl
  | cons y ys => simp [List.getLastD_eq_getLast?, List.getLast?_reverse]

private theorem listPrev_cons (h : ℕ) (l : List ℕ) (hnd : l.Nodup)
    (hpos : 0 < h) (hnew : h ∉ l) {x : ℕ} (hxpos : 0 < x) (hx : x ∈ h :: l) :
    listPrev (h :: l) x = if x = h then 0 else if x = l.headD 0 then h else listPrev l x := by
  unfold listPrev
  rw [List.reverse_cons]
  have hrnd : l.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hra : h ∉ l.reverse := by simpa using hnew
  have hrx : x ∈ l.reverse ++ [h] := by simpa [List.mem_cons, or_comm] using hx
  rw [listNext_append_singleton l.reverse h x hrnd hra hxpos hrx, reverse_getLastD]
  by_cases hxh : x = h
  · subst x
    have hnl : h ≠ l.headD 0 := by
      cases l with
      | nil => exact hpos.ne'
      | cons y ys => exact fun hc => hnew (hc ▸ List.mem_cons_self)
    rw [if_pos rfl, if_neg hnl, listNext_of_not_mem l.reverse h hra]
  · simp [hxh]

theorem _root_.solution (s : ArithmeticState) (headAddr nextBase prevBase h bound : ℕ)
    (elems : List ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h90 : s.nr 90 = headAddr) (h91 : s.nr 91 = nextBase) (h92 : s.nr 92 = prevBase)
    (h93 : s.nr 93 = h) (hpos : 0 < h) (hbnd : h < bound) (hnew : h ∉ elems)
    (helb : ∀ x ∈ elems, x < bound)
    (hinv : HalfListInv s.nm headAddr nextBase prevBase elems)
    (hdisjHeadNext : ∀ x < bound, headAddr ≠ nextBase + x)
    (hdisjHeadPrev : ∀ x < bound, headAddr ≠ prevBase + x)
    (hdisjNextPrev : ∀ x < bound, ∀ y < bound, nextBase + x ≠ prevBase + y) :
    ∃ steps ≤ 10,
      let a := (arithmeticStep halfLinkKernel)^[steps] s
      a.pc = 10 ∧ a.halted = false ∧ a.rm = s.rm ∧
      (∀ r < 90, a.nr r = s.nr r) ∧ (∀ r ∈ ([90, 91, 92, 93] : List ℕ), a.nr r = s.nr r) ∧
      HalfListInv a.nm headAddr nextBase prevBase (h :: elems) ∧
      (∀ addr, addr ≠ headAddr → addr ≠ nextBase + h → addr ≠ prevBase + h →
        addr ≠ prevBase + elems.headD 0 → a.nm addr = s.nm addr) := by
  have h1 : s.nm headAddr = elems.headD 0 := hinv.head_eq
  cases elems with
  | nil =>
    refine ⟨7, by decide, ?_⟩
    have hpre : ((arithmeticStep halfLinkKernel)^[7] s) =
        {s with
          pc := 10
          nr := Function.update (Function.update (Function.update s.nr 94 0) 95 (nextBase + h))
            96 (prevBase + h)
          nm := Function.update (Function.update (Function.update s.nm (nextBase + h) 0)
            (prevBase + h) 0) headAddr h} := by
      simp [Function.iterate_succ_apply', arithmeticStep, halfLinkKernel, hpc, hh, h0,
        h90, h91, h92, h93, h1, Function.update_apply]
    rw [hpre]
    refine ⟨rfl, hh, rfl, fun r hr => ?_, fun r hr => ?_, ?_, fun addr ha1 ha2 ha3 _ => ?_⟩
    · simp [Function.update_apply, (show r ≠ 94 by omega), (show r ≠ 95 by omega), (show r ≠ 96 by omega)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [Function.update_apply]
    · refine ⟨by simp, fun x hx => by simp at hx; subst x; exact hpos, by simp, ?_, ?_⟩
      · intro x hx
        simp at hx; subst x
        simp [Function.update_apply, (hdisjHeadNext h hbnd).symm, hdisjNextPrev h hbnd h hbnd, listNext]
      · intro x hx
        simp at hx; subst x
        simp [Function.update_apply, (hdisjHeadPrev h hbnd).symm, listPrev, listNext]
    · simp [Function.update_apply, ha1, ha2, ha3]
  | cons y rest =>
    have hy : 0 < y := hinv.pos y List.mem_cons_self
    have hyb : y < bound := helb y List.mem_cons_self
    have hny : h ≠ y := fun he => hnew (he ▸ List.mem_cons_self)
    refine ⟨10, by decide, ?_⟩
    have hpre : ((arithmeticStep halfLinkKernel)^[10] s) =
        {s with
          pc := 10
          nr := Function.update (Function.update (Function.update s.nr 94 y) 95 (nextBase + h))
            96 (prevBase + y)
          nm := Function.update (Function.update (Function.update (Function.update s.nm
            (nextBase + h) y) (prevBase + h) 0) headAddr h) (prevBase + y) h} := by
      simp [Function.iterate_succ_apply', arithmeticStep, halfLinkKernel, hpc, hh, h0,
        h90, h91, h92, h93, h1, hy.not_ge, Function.update_apply]
    rw [hpre]
    refine ⟨rfl, hh, rfl, fun r hr => ?_, fun r hr => ?_, ?_, fun addr ha1 ha2 ha3 ha4 => ?_⟩
    · simp [Function.update_apply, (show r ≠ 94 by omega), (show r ≠ 95 by omega), (show r ≠ 96 by omega)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [Function.update_apply]
    · refine ⟨List.nodup_cons.mpr ⟨hnew, hinv.nodup⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hpos
        · exact hinv.pos x hx
      · simp [Function.update_apply, (hdisjHeadPrev y hyb).symm]
      · intro x hx
        rw [listNext_cons h (y :: rest) x]
        rcases List.mem_cons.mp hx with hxh | hx
        · subst hxh
          dsimp only
          rw [if_pos rfl, List.headD_cons, Function.update_of_ne (hdisjNextPrev x hbnd y hyb),
            Function.update_of_ne (hdisjHeadNext x hbnd).symm,
            Function.update_of_ne (hdisjNextPrev x hbnd x hbnd), Function.update_self]
        · have hne : h ≠ x := fun hc => hnew (hc ▸ hx)
          have hxb : x < bound := helb x hx
          have hprev := hinv.next_eq x hx
          dsimp only
          rw [if_neg hne, Function.update_of_ne (hdisjNextPrev x hxb y hyb),
            Function.update_of_ne (hdisjHeadNext x hxb).symm,
            Function.update_of_ne (hdisjNextPrev x hxb h hbnd),
            Function.update_of_ne (by omega : nextBase + x ≠ nextBase + h), hprev]
      · intro x hx
        have hxpos : 0 < x := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hpos
          · exact hinv.pos x hx
        rw [listPrev_cons h (y :: rest) hinv.nodup hpos hnew hxpos hx]
        rcases List.mem_cons.mp hx with hxh | hx
        · subst hxh
          dsimp only
          rw [if_pos rfl, Function.update_of_ne (by omega : prevBase + x ≠ prevBase + y),
            Function.update_of_ne (hdisjHeadPrev x hbnd).symm, Function.update_self]
        · have hxh : x ≠ h := fun hc => hnew (hc ▸ hx)
          have hxb : x < bound := helb x hx
          by_cases hxy : x = y
          · subst x
            dsimp only
            rw [if_neg hxh, List.headD_cons, if_pos rfl, Function.update_self]
          · have hprev := hinv.prev_eq x hx
            dsimp only
            rw [if_neg hxh, List.headD_cons, if_neg hxy,
              Function.update_of_ne (by omega : prevBase + x ≠ prevBase + y),
              Function.update_of_ne (hdisjHeadPrev x hxb).symm,
              Function.update_of_ne (by omega : prevBase + x ≠ prevBase + h),
              Function.update_of_ne (hdisjNextPrev h hbnd x hxb).symm, hprev]
    · simp only [List.headD_cons] at ha4
      simp [Function.update_apply, ha1, ha2, ha3, ha4]

end AdaptiveRefresh.Main.RAMImplementation


