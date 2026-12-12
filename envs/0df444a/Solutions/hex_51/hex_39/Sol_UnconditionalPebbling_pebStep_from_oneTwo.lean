-- Prove2me | solution 1 for UnconditionalPebbling.pebStep_from_oneTwo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:01:51.055017+00:00
-- url     : https://prove2.me/submissions/dd24a310-d040-481a-a291-6eadb5c43691

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n} {c c' : Config} {cur : Nat}
    (h12 : IsOneTwoState n c cur) (hs : PebStep G c c') :
    hs.u = cur ∧
    ((c hs.v = 1 ∧ IsOneTwoState n c' hs.v ∧ c' cur = 0) ∨
     (c hs.v = 0 ∧ ∀ i, i < n → c' i ≤ 1)) := by
  have hu_eq : hs.u = cur := by
    by_cases huc : hs.u = cur
    · exact huc
    · have := h12.2.2 hs.u hs.hu huc
      have := hs.hge
      omega
  refine ⟨hu_eq, ?_⟩
  have hne : hs.v ≠ cur := fun e => by
    have h1 : hs.v = hs.u := by omega
    have ha := hs.hadj; rw [h1] at ha
    exact G.loopless hs.u ha
  have hcv_le : c hs.v ≤ 1 := h12.2.2 hs.v hs.hv hne
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcv_le with h0 | h1
  · right; refine ⟨h0, ?_⟩
    intro i hi
    rw [hs.heq i hi]; unfold moveCfg; rw [hu_eq]
    by_cases hic : i = cur
    · subst hic; simp [h12.2.1]
    · by_cases hiv : i = hs.v
      · subst hiv; simp [hic, h0]
      · simp [hic, hiv]; exact h12.2.2 i hi hic
  · left
    have hc'cur : c' cur = 0 := by
      rw [hs.heq cur h12.1]; unfold moveCfg; rw [hu_eq]; simp [h12.2.1]
    refine ⟨h1, ⟨hs.hv, ?_, ?_⟩, hc'cur⟩
    · rw [hs.heq hs.v hs.hv]; unfold moveCfg; rw [hu_eq]; simp [hne, h1]
    · intro i hi hiv
      rw [hs.heq i hi]; unfold moveCfg; rw [hu_eq]
      by_cases hic : i = cur
      · subst hic; simp [h12.2.1]
      · simp [hic, hiv]; exact h12.2.2 i hi hic
