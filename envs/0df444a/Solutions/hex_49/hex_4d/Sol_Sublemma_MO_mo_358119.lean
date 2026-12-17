-- Prove2me | solution 1 for Sublemma.MO.mo_358119
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:18.098894+00:00
-- url     : https://prove2.me/submissions/cf7a2bc3-9ba9-4009-bff6-9b188bdcddc3

import Mathlib
import Definitions.hex_7d.hex_a6.Def_Sublemma_Rem_mo_358119

set_option autoImplicit false

open Problem
open Classical

open Problem

def OMA.AdmB (S : Finset ℕ) : Prop :=
  ∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), ∃ r ∈ Finset.range q, ∀ h ∈ S, ¬ q ∣ r + h

instance : DecidablePred OMA.AdmB := fun S => by
  unfold OMA.AdmB
  infer_instance

theorem OMA.adm_iff358119 (S : Finset ℕ) (hS : S ⊆ Finset.range 9) : Adm S ↔ OMA.AdmB S := by
  constructor
  · intro h q hq
    have hp : q.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨r, hr⟩ := h q hp
    refine ⟨r % q, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), ?_⟩
    intro x hx hd
    apply hr x hx
    have e : (r + x) % q = (r % q + x) % q := by
      rw [Nat.add_mod r x q, Nat.add_mod (r % q) x q, Nat.mod_mod]
    exact Nat.dvd_of_mod_eq_zero (e.trans (Nat.mod_eq_zero_of_dvd hd))
  · intro h q hq
    by_cases hq9 : q ≤ 9
    · have hmem : q ∈ ({2, 3, 5, 7} : Finset ℕ) := by
        interval_cases q <;> first | decide | exact absurd hq (by decide)
      obtain ⟨r, _, hr⟩ := h q hmem
      exact ⟨r, hr⟩
    · refine ⟨1, ?_⟩
      intro x hx hd
      have hx9 := Finset.mem_range.1 (hS hx)
      have hle := Nat.le_of_dvd (by omega) hd
      omega

open Classical in
theorem solution :
    ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm S)).card = 3 ∧
    ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm S)).card = 4 := by
  constructor
  · refine Eq.trans (congrArg Finset.card (Finset.filter_congr
      (q := fun S => 0 ∈ S ∧ 6 ∈ S ∧ OMA.AdmB S) (fun S hS => ?_))) ?_
    · have hS9 : S ⊆ Finset.range 9 :=
        (Finset.mem_powerset.1 hS).trans (Finset.range_subset_range.2 (by norm_num))
      exact and_congr Iff.rfl (and_congr Iff.rfl (OMA.adm_iff358119 S hS9))
    · decide +kernel
  · refine Eq.trans (congrArg Finset.card (Finset.filter_congr
      (q := fun S => 0 ∈ S ∧ 8 ∈ S ∧ OMA.AdmB S) (fun S hS => ?_))) ?_
    · have hS9 : S ⊆ Finset.range 9 := Finset.mem_powerset.1 hS
      exact and_congr Iff.rfl (and_congr Iff.rfl (OMA.adm_iff358119 S hS9))
    · decide +kernel
