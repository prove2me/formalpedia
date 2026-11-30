-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.first_batch_hits_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:53.19361+00:00
-- url     : https://prove2.me/submissions/3342fe4d-9a37-4cdc-993a-331a521e7a54

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution {V : Type} [DecidableEq V] (r : V) (f : Finset V → ℝ) (S : Finset V)
    (hS : S.Nonempty) (hrS : r ∉ S)
    -- S is an optimal rooted sink side
    (hopt : ∀ X : Finset V, r ∉ X → X.Nonempty → f S ≤ f X)
    -- the batches J 0, ..., J K test every vertex of S (the last batch tests all remaining vertices)
    (J : ℕ → Finset V) (K : ℕ) (hcover : ∀ v ∈ S, ∃ k ≤ K, v ∈ J k) :
    ∃ k ≤ K, ∃ t ∈ S, t ∈ J k ∧
      -- every previously pinned vertex lies outside S
      (∀ j < k, Disjoint (J j) S) ∧
      -- S is admissible for t after contracting the earlier batches to the root
      (t ∈ S ∧ r ∉ S ∧ ∀ j < k, Disjoint (J j) S) ∧
      -- and no admissible side for t is cheaper: the pinned q-to-t value is λ = f S
      (∀ X : Finset V, t ∈ X → r ∉ X → (∀ j < k, Disjoint (J j) X) → f S ≤ f X) := by
  classical
  have hex : ∃ k, ∃ t ∈ S, t ∈ J k := by
    obtain ⟨v, hv⟩ := hS
    obtain ⟨k, _, hk⟩ := hcover v hv
    exact ⟨k, v, hv, hk⟩
  let k := Nat.find hex
  obtain ⟨t, htS, htJ⟩ := Nat.find_spec hex
  have hkK : k ≤ K := by
    obtain ⟨k', hk'K, hk'⟩ := hcover t htS
    exact le_trans (Nat.find_min' hex ⟨t, htS, hk'⟩) hk'K
  have hdisj : ∀ j < k, Disjoint (J j) S := by
    intro j hj
    rw [Finset.disjoint_left]
    intro v hvJ hvS
    exact Nat.find_min hex hj ⟨v, hvS, hvJ⟩
  refine ⟨k, hkK, t, htS, htJ, hdisj, ⟨htS, hrS, hdisj⟩, ?_⟩
  intro X htX hrX _
  exact hopt X hrX ⟨t, htX⟩
