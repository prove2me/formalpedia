-- Prove2me | solution 1 for BookProof.BrstReducedTransfer.infDist_exactStates_eq_of_comm_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:48.736456+00:00
-- url     : https://prove2.me/submissions/47ffb389-0972-40a1-aea8-8b70c829c0ce

import Definitions.hex_e3.hex_b5.Def_ChapterBrstReducedTransfer
set_option autoImplicit false
noncomputable section
open BookProof.BrstReducedTransfer
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable (Om : H →L[ℂ] H) (U : ℝ → (H →L[ℂ] H))
theorem solution (hcomm : ∀ (t : ℝ) (y : H), U t (Om y) = Om (U t y))
    (hzero : ∀ x : H, U 0 x = x)
    (hgroup : ∀ (s t : ℝ) (x : H), U s (U t x) = U (s + t) x)
    (hisom : ∀ (t : ℝ) (x : H), ‖U t x‖ = ‖x‖) (t : ℝ) (x : H) :
    Metric.infDist (U t x) (exactStates Om) = Metric.infDist x (exactStates Om) := by
  have hmap : U t '' (exactStates Om : Set H) = (exactStates Om : Set H) := by
    apply Set.Subset.antisymm
    · rintro z ⟨y, hy, rfl⟩
      exact exactStates_invariant (hcomm t) y hy
    · intro y hy
      refine ⟨U (-t) y, exactStates_invariant (hcomm (-t)) y hy, ?_⟩
      rw [hgroup, add_neg_cancel, hzero]
  have hi : Isometry (U t) := (AddMonoidHomClass.isometry_iff_norm (U t)).2 (hisom t)
  simpa only [hmap] using (Metric.infDist_image (x := x) (t := (exactStates Om : Set H)) hi)
