-- Prove2me | solution 1 for TwoMasterRoommates.Capped.correction_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:12:52.41441+00:00
-- url     : https://prove2.me/submissions/c09b18ba-5402-4516-ba2a-b5f6b70f80e2

import Definitions.hex_d9.hex_b6.Def_TwoMasterRoommates_Capped_Residual
import Mathlib.Tactic.Ring


set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace TwoMasterRoommates.Capped

/-- Equations (4)–(5); correction is defined by (4), including the printed token convention. -/
theorem _root_.solution {ι R : Type} [Fintype ι] [DecidableEq ι] [LinearOrder R]
    (K : Kernel ι R) (e : ι × ι) (he : PositiveEdge K e) :
    (∀ t, t < K.r e.1 → correction K e t = 0) ∧
    (∀ t, K.r e.2 ≤ t → correction K e t =
      2 * (if K.kind e.2 = .active then 1 else 0)) := by
  classical
  have h12 := he.2.1
  constructor
  · intro t ht
    have ht' : (t : WithTop R) < (K.r e.1 : WithTop R) := by exact_mod_cast ht
    have hc : ¬ K.r e.2 ≤ t := not_le_of_gt (ht.trans h12)
    unfold correction
    have hs : (∑ w ∈ Finset.univ.filter (fun w => K.kind w = .active ∧ K.r e.1 < K.r w ∧ K.r w < K.r e.2),
        if min (K.c w) ↑(K.r e.1) ≤ (t : WithTop R) ∧ (t : WithTop R) < d0 K w then (1:ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have ha := (Finset.mem_filter.mp hw).2.1
      apply if_neg
      rintro ⟨hl,hh⟩
      have hw' : K.c w ≤ (t : WithTop R) :=
        (min_le_iff.mp hl).resolve_right (not_le_of_gt ht')
      rw [d0,if_pos ha] at hh
      exact (not_lt_of_ge ((min_le_left _ _).trans hw')) hh
    rw [hs]
    by_cases hact : K.kind e.2 = .active
    · have hc2 := (he.2.2.2.resolve_right (fun hn => by simp [hact] at hn)).2
      have h2 : ¬ d0 K e.2 ≤ (t : WithTop R) := by
        rw [d0,if_pos hact]
        apply not_le_of_gt
        exact lt_min (ht'.trans_le hc2) (by exact_mod_cast ht.trans h12)
      simp [hact,h2,hc,not_le_of_gt ht]
    · simp [hact,hc,not_le_of_gt ht]
  · intro t ht
    have ht' : (K.r e.2 : WithTop R) ≤ ↑t := by exact_mod_cast ht
    have h1 : K.r e.1 ≤ t := h12.le.trans ht
    have hs : (∑ w ∈ Finset.univ.filter (fun w => K.kind w = .active ∧ K.r e.1 < K.r w ∧ K.r w < K.r e.2),
        if min (K.c w) ↑(K.r e.1) ≤ (t : WithTop R) ∧ (t : WithTop R) < d0 K w then (1:ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨ha,_,h2⟩ := (Finset.mem_filter.mp hw).2
      have hh : (K.r w : WithTop R) ≤ ↑t := by exact_mod_cast h2.le.trans ht
      rw [d0,if_pos ha]
      simp [not_lt_of_ge ((min_le_right _ _).trans hh)]
    unfold correction
    rw [hs]
    by_cases hact : K.kind e.2 = .active
    · have h2 : d0 K e.2 ≤ (t : WithTop R) := by
        rw [d0,if_pos hact]
        exact (min_le_right _ _).trans ht'
      simp [h1,ht,hact,h2]
    · simp [h1,ht,hact]


end TwoMasterRoommates.Capped
