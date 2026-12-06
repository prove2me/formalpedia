-- Prove2me | solution 1 for PvsNP.three_premise_time_site_cone_needs_quadratic_support
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:03.469265+00:00
-- url     : https://prove2.me/submissions/9e23a814-91e3-49ac-accf-d97e47931104

import Mathlib

set_option autoImplicit false

namespace PvsNP.HornProofCone

open scoped BigOperators

/-- In the local Horn template, a derived cell at positive time needs
all three adjacent cells from the previous time. -/
def PremiseClosed (used : Finset (ℕ × ℤ)) : Prop :=
  ∀ t z, (t + 1, z) ∈ used →
    (t, z - 1) ∈ used ∧ (t, z) ∈ used ∧ (t, z + 1) ∈ used

private def point (time : ℕ) : ℤ ↪ ℕ × ℤ :=
  ⟨fun x => (time, x), fun _ _ same => congrArg Prod.snd same⟩

private noncomputable def row (time : ℕ) (origin : ℤ) (lag : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc (origin - (lag : ℤ)) (origin + (lag : ℤ))).map (point (time - lag))

/-- Clock layers in the backward spatial cone of the supplied endpoint. -/
noncomputable def cone (time : ℕ) (origin : ℤ) : Finset (ℕ × ℤ) :=
  (Finset.range (time + 1)).biUnion (row time origin)

theorem cone_used (used : Finset (ℕ × ℤ)) (closed : PremiseClosed used)
    (time : ℕ) (origin : ℤ) (terminal : (time, origin) ∈ used) :
    cone time origin ⊆ used := by
  have layer (lag : ℕ) (bounded : lag ≤ time) :
      ∀ z : ℤ, origin - (lag : ℤ) ≤ z → z ≤ origin + (lag : ℤ) → (time - lag, z) ∈ used := by
    induction lag with
    | zero =>
      intro z lo hi
      have e : z = origin := by omega
      simpa [e] using terminal
    | succ lag ih =>
      intro z lo hi
      have b : lag ≤ time := by omega
      have htime : time - (lag + 1) + 1 = time - lag := by omega
      by_cases low : z < origin - (lag : ℤ)
      · have p := ih b (z + 1) (by push_cast at lo; omega) (by omega)
        rw [← htime] at p
        simpa using (closed _ _ p).1
      · by_cases high : origin + (lag : ℤ) < z
        · have p := ih b (z - 1) (by omega) (by push_cast at hi; omega)
          rw [← htime] at p
          simpa using (closed _ _ p).2.2
        · have p := ih b z (by omega) (by omega)
          rw [← htime] at p
          exact (closed _ _ p).2.1
  intro x hx
  obtain ⟨lag, hLag, hRow⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hRow
  have bounded := Nat.lt_succ_iff.mp (Finset.mem_range.mp hLag)
  exact layer lag bounded z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2

private theorem sum_odd_layers (time : ℕ) :
    (∑ lag ∈ Finset.range (time + 1), (2 * lag + 1)) = (time + 1)^2 := by
  induction time with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1).succ by omega, Finset.sum_range_succ, ih]
    simp only [Nat.succ_eq_add_one]
    ring

theorem cone_card (time : ℕ) (origin : ℤ) : (cone time origin).card = (time + 1)^2 := by
  have disjoint : (↑(Finset.range (time + 1)) : Set ℕ).PairwiseDisjoint (row time origin) := by
    intro a ha b hb neq
    refine Finset.disjoint_left.mpr ?_
    intro x xa xb
    obtain ⟨za, _, eza⟩ := Finset.mem_map.mp xa
    obtain ⟨zb, _, ezb⟩ := Finset.mem_map.mp xb
    have eq := congrArg Prod.fst (eza.trans ezb.symm)
    change time - a = time - b at eq
    have ha' : a < time + 1 := Finset.mem_range.mp ha
    have hb' : b < time + 1 := Finset.mem_range.mp hb
    omega
  rw [cone, Finset.card_biUnion disjoint, ← sum_odd_layers]
  apply Finset.sum_congr rfl
  intro lag _
  rw [row, Finset.card_map, Int.card_Icc]
  omega

/-- Even a shared proof DAG must name at least quadratically many
distinct time-site conclusions when each derivation uses the local
three-premise rule. -/
theorem verification_budget (used : Finset (ℕ × ℤ)) (closed : PremiseClosed used)
    (time : ℕ) (origin : ℤ) (terminal : (time, origin) ∈ used) :
    (time + 1)^2 ≤ used.card := by
  have bound := Finset.card_le_card (cone_used used closed time origin terminal)
  rwa [cone_card] at bound


end PvsNP.HornProofCone

theorem solution (used : Finset (ℕ × ℤ))
    (closed : ∀ t z, (t + 1, z) ∈ used →
      (t, z - 1) ∈ used ∧ (t, z) ∈ used ∧ (t, z + 1) ∈ used)
    (time : ℕ) (origin : ℤ) (terminal : (time, origin) ∈ used) :
    (time + 1)^2 ≤ used.card := by
  exact PvsNP.HornProofCone.verification_budget used closed time origin terminal
