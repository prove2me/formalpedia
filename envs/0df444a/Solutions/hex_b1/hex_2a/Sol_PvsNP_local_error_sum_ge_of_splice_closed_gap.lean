-- Prove2me | solution 1 for PvsNP.local_error_sum_ge_of_splice_closed_gap
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:34:19.358984+00:00
-- url     : https://prove2.me/submissions/3266cb40-56e5-4974-8f83-4d1fd1e07017

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace PvsNP

/-- The mismatch count of a piecewise table is the sum of the mismatch
counts of its chosen local tables in their respective pieces. -/
theorem piecewise_mismatch_count_eq_sum {Address Part : Type}
    [Fintype Part] [DecidableEq Part]
    (addresses : Finset Address) (piece : Address → Part) (label : Address → Bool)
    (localTable : Part → Address → Bool) :
    (addresses.filter (fun a => label a ≠ localTable (piece a) a)).card =
      ∑ p, (addresses.filter (fun a => piece a = p ∧ label a ≠ localTable p a)).card := by
  classical
  let diff := addresses.filter (fun a => label a ≠ localTable (piece a) a)
  calc
    diff.card = ∑ p : Part, (diff.filter fun a => piece a = p).card :=
      Finset.card_eq_sum_card_fiberwise (f := piece) (fun _ _ => Finset.mem_univ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      ext a
      simp only [diff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨inside, different⟩, which⟩
        exact ⟨inside, which, by simpa only [which] using different⟩
      · rintro ⟨inside, which, different⟩
        exact ⟨⟨inside, by simpa only [which] using different⟩, which⟩

end PvsNP

theorem solution {Address Part : Type}
    [Fintype Part] [DecidableEq Part]
    (addresses : Finset Address) (piece : Address → Part) (label : Address → Bool)
    (localOK : Part → (Address → Bool) → Prop) (globalOK : (Address → Bool) → Prop)
    (threshold : ℕ) (errorBound : Part → ℕ)
    (splice : ∀ family : Part → Address → Bool, (∀ p, localOK p (family p)) →
      globalOK (fun a => family (piece a) a))
    (far : ∀ compare, globalOK compare →
      threshold ≤ (addresses.filter (fun a => label a ≠ compare a)).card)
    (witnesses : ∀ p, ∃ compare, localOK p compare ∧
      (addresses.filter (fun a => piece a = p ∧ label a ≠ compare a)).card ≤ errorBound p) :
    threshold ≤ ∑ p, errorBound p := by
  classical
  choose family legal errors using witnesses
  have distance := far (fun a => family (piece a) a) (splice family legal)
  rw [PvsNP.piecewise_mismatch_count_eq_sum addresses piece label family] at distance
  exact distance.trans (Finset.sum_le_sum (fun p _ => errors p))
