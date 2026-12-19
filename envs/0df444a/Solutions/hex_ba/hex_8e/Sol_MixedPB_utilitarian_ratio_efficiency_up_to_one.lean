-- Prove2me | solution 1 for MixedPB.utilitarian_ratio_efficiency_up_to_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:40:44.497713+00:00
-- url     : https://prove2.me/submissions/2f7ba454-3bc0-4160-aff2-a104d54e1d75

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (hB : 0 ≤ B) (Pstar : Finset P) :
    ∃ Phat : Finset P, FeasibleAt I B Phat ∧
      (∀ Q, FeasibleAt I B Q → welfare I Q ≤ welfare I Phat) ∧
      (0 < welfare I Phat →
        (EfficientUpToOne I B Pstar ↔
          (1 ≤ welfare I Pstar / welfare I Phat ∨
            ∃ p ∉ Pstar, 1 ≤ welfare I (insert p Pstar) / welfare I Phat))) := by
  classical
  have hne : ((Finset.univ : Finset (Finset P)).filter fun S => FeasibleAt I B S).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [FeasibleAt, costSet]; exact hB⟩⟩
  obtain ⟨Phat, hmem, hmax⟩ := Finset.exists_max_image _ (fun S => welfare I S) hne
  have hfeas : FeasibleAt I B Phat := (Finset.mem_filter.mp hmem).2
  have hopt : ∀ Q, FeasibleAt I B Q → welfare I Q ≤ welfare I Phat := fun Q hQ =>
    hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)
  refine ⟨Phat, hfeas, hopt, fun hpos => ?_⟩
  -- for any S: (∀ Q feasible, w Q ≤ w S) ↔ 1 ≤ w S / w Phat
  have key : ∀ S : Finset P,
      (∀ Q, FeasibleAt I B Q → welfare I Q ≤ welfare I S) ↔ 1 ≤ welfare I S / welfare I Phat := by
    intro S
    rw [one_le_div hpos]
    exact ⟨fun h => h Phat hfeas, fun h Q hQ => (hopt Q hQ).trans h⟩
  unfold EfficientUpToOne
  rw [key Pstar]
  constructor
  · rintro (h | ⟨p, hp, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, (key _).mp h⟩
  · rintro (h | ⟨p, hp, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, (key _).mpr h⟩
