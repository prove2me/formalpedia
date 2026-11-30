-- Prove2me | solution 1 for PvsNP.VersionSpace.compatible_witness_encodes_extension
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T14:03:10.40635+00:00
-- url     : https://prove2.me/submissions/bdf45cab-69d9-4a25-91fd-d4872cb594c9

import Mathlib

namespace PvsNPVersionPhase

variable {Code : Type*}

/-- The survivor set encoded by a compatible witness and cutoff. -/
def survivors (allowed : Finset Code) (output : Code → ℕ → Bool)
    (witness : Code) (cutoff : ℕ) : Finset Code :=
  allowed.filter (fun c => ∀ x : Fin cutoff, output c x = output witness x)

/-- The next set encoded by one predictor interval and a new observation. -/
def extend (allowed : Finset Code) (output : Code → ℕ → Bool)
    (witness : Code) (predict : ℕ → Bool) (start stop : ℕ) (observed : Bool) :
    Finset Code :=
  (survivors allowed output witness start).filter
    (fun c => (∀ x : Fin stop, start ≤ x.val → output c x = predict x) ∧
      output c stop = observed)

/-- Any new survivor compresses the entire history into the same version space. -/
theorem survivors_eq_extend (allowed : Finset Code) (output : Code → ℕ → Bool)
    (witness next : Code) (predict : ℕ → Bool) (start stop : ℕ) (observed : Bool)
    (hle : start ≤ stop)
    (hnext : next ∈ extend allowed output witness predict start stop observed) :
    survivors allowed output next (stop + 1) =
      extend allowed output witness predict start stop observed := by
  simp only [extend, survivors, Finset.mem_filter] at hnext
  ext c
  simp only [extend, survivors, Finset.mem_filter]
  constructor
  · rintro ⟨hc, hagree⟩
    refine ⟨⟨hc, ?_⟩, ?_, ?_⟩
    · intro x
      have hbound : x.val < stop + 1 := by omega
      exact (hagree ⟨x.val, hbound⟩).trans (hnext.1.2 x)
    · intro x hx
      have hbound : x.val < stop + 1 := by omega
      exact (hagree ⟨x.val, hbound⟩).trans (hnext.2.1 x hx)
    · exact (hagree ⟨stop, Nat.lt_succ_self stop⟩).trans hnext.2.2
  · rintro ⟨⟨hc, hold⟩, hblock, hnew⟩
    refine ⟨hc, ?_⟩
    intro x
    by_cases hstart : x.val < start
    · exact (hold ⟨x.val, hstart⟩).trans (hnext.1.2 ⟨x.val, hstart⟩).symm
    · by_cases hstop : x.val < stop
      · have hge : start ≤ x.val := by omega
        exact (hblock ⟨x.val, hstop⟩ hge).trans (hnext.2.1 ⟨x.val, hstop⟩ hge).symm
      · have heq : x.val = stop := by omega
        rw [heq]
        exact hnew.trans hnext.2.2.symm

end PvsNPVersionPhase

open PvsNPVersionPhase in
theorem solution {Code : Type} (allowed : Finset Code) (output : Code → ℕ → Bool)
    (witness next : Code) (predict : ℕ → Bool) (start stop : ℕ) (observed : Bool)
    (ordered : start ≤ stop)
    (compatible : next ∈ allowed.filter (fun c =>
      (∀ x : Fin start, output c x = output witness x) ∧
      (∀ x : Fin stop, start ≤ x.val → output c x = predict x) ∧
      output c stop = observed)) :
    allowed.filter (fun c => ∀ x : Fin (stop + 1), output c x = output next x) =
      allowed.filter (fun c =>
        (∀ x : Fin start, output c x = output witness x) ∧
        (∀ x : Fin stop, start ≤ x.val → output c x = predict x) ∧
        output c stop = observed) := by
  have mem : next ∈ extend allowed output witness predict start stop observed := by
    simpa only [extend, survivors, Finset.filter_filter, and_assoc] using compatible
  simpa only [extend, survivors, Finset.filter_filter, and_assoc] using
    survivors_eq_extend allowed output witness next predict start stop observed ordered mem
