-- Prove2me | solution 1 for PvsNP.BoundedChangeConeTrace.canonical_change_entries
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:01:26.986097+00:00
-- url     : https://prove2.me/submissions/5f020cb9-634c-4d75-926f-49d43d4d52ba

import Mathlib

set_option autoImplicit false

namespace PvsNP.BoundedChangeConeTrace

/-- The backward cone for a radius-one query at the supplied time and site. -/
def InCone (horizon : ℕ) (center : ℤ) (time : ℕ) (site : ℤ) : Prop :=
  (time : ℤ) + center - site ≤ (horizon : ℤ) ∧
  (time : ℤ) + site - center ≤ (horizon : ℤ)

instance (horizon : ℕ) (center : ℤ) (time : ℕ) (site : ℤ) :
    Decidable (InCone horizon center time site) := by
  unfold InCone
  infer_instance

private theorem neighbor_in_cone {horizon time : ℕ} {center site neighbor : ℤ}
    (within : InCone horizon center (time+1) site)
    (low : site-1 ≤ neighbor) (high : neighbor ≤ site+1) :
    InCone horizon center time neighbor := by
  unfold InCone at within ⊢
  push_cast at within
  omega

def evolve {A : Type} (rule : A → A → A → A) (seed : ℤ → A) : ℕ → ℤ → A
  | 0 => seed
  | t+1 => fun x => rule (evolve rule seed t (x-1)) (evolve rule seed t x)
      (evolve rule seed t (x+1))

/-- A stored entry at index t records a change from time t to time t+1. -/
def decode {A : Type} (seed : A) (entries : ℕ → Option A) (t : ℕ) : A :=
  Nat.rec seed (fun s prior => (entries s).getD prior) t

def canonical {A : Type} [DecidableEq A] (horizon : ℕ) (center : ℤ)
    (state : ℕ → ℤ → A) (site : ℤ) (t : ℕ) : Option A :=
  if InCone horizon center (t+1) site ∧ state (t+1) site ≠ state t site then
    some (state (t+1) site)
  else none

def Valid {A : Type} [DecidableEq A] (rule : A → A → A → A) (seed : ℤ → A)
    (horizon : ℕ) (center : ℤ) (entries : ℤ → ℕ → Option A) : Prop :=
  let state := fun t x => decode (seed x) (entries x) t
  (∀ t x, InCone horizon center (t+1) x →
    state (t+1) x = rule (state t (x-1)) (state t x) (state t (x+1))) ∧
  ∀ x t, entries x t = canonical horizon center state x t

private theorem decode_canonical {A : Type} [DecidableEq A] (state : ℕ → ℤ → A)
    (horizon : ℕ) (center site : ℤ) (t : ℕ) (within : InCone horizon center t site) :
    decode (state 0 site) (canonical horizon center state site) t = state t site := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have before : InCone horizon center t site := neighbor_in_cone within (by omega) (by omega)
    by_cases unchanged : state (t+1) site = state t site
    · simpa [decode,canonical,unchanged] using ih before
    · simp [decode,canonical,within,unchanged]

private theorem decoded_eq_evolve {A : Type} [DecidableEq A] (rule : A → A → A → A)
    (seed : ℤ → A) (horizon : ℕ) (center : ℤ) (entries : ℤ → ℕ → Option A)
    (valid : Valid rule seed horizon center entries) (t : ℕ) (x : ℤ)
    (within : InCone horizon center t x) :
    decode (seed x) (entries x) t = evolve rule seed t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have checked := valid.1 t x within
    dsimp only at checked
    rw [checked, evolve,
      ih _ (neighbor_in_cone within (by omega) (by omega)),
      ih _ (neighbor_in_cone within (by omega) (by omega)),
      ih _ (neighbor_in_cone within (by omega) (by omega))]

/-- The exact orbit supplies a valid certificate, and each valid certificate
has that same full set of change entries. -/
theorem canonical_is_unique {A : Type} [DecidableEq A] (rule : A → A → A → A)
    (seed : ℤ → A) (horizon : ℕ) (center : ℤ) (entries : ℤ → ℕ → Option A) :
    Valid rule seed horizon center entries ↔
      entries = canonical horizon center (evolve rule seed) := by
  constructor
  · intro valid
    funext x t
    have same := valid.2 x t
    rw [same]
    by_cases within : InCone horizon center (t+1) x
    · have before : InCone horizon center t x := neighbor_in_cone within (by omega) (by omega)
      have now := decoded_eq_evolve rule seed horizon center entries valid (t+1) x within
      have previous := decoded_eq_evolve rule seed horizon center entries valid t x before
      simp [canonical, within, now, previous]
    · simp [canonical, within]
  · rintro rfl
    have agrees (t : ℕ) (x : ℤ) (within : InCone horizon center t x) :
        decode (seed x) (canonical horizon center (evolve rule seed) x) t =
          evolve rule seed t x := decode_canonical (evolve rule seed) _ _ _ _ within
    constructor
    · intro t x within
      dsimp only
      rw [agrees _ _ within,
        agrees _ _ (neighbor_in_cone within (by omega) (by omega)),
        agrees _ _ (neighbor_in_cone within (by omega) (by omega)),
        agrees _ _ (neighbor_in_cone within (by omega) (by omega))]
      rfl
    · intro x t
      by_cases within : InCone horizon center (t+1) x
      · have before : InCone horizon center t x := neighbor_in_cone within (by omega) (by omega)
        simp [canonical, within, agrees _ _ within, agrees _ _ before]
      · simp [canonical, within]

#print axioms canonical_is_unique

end PvsNP.BoundedChangeConeTrace

open PvsNP.BoundedChangeConeTrace

theorem solution {A : Type} [DecidableEq A]
    (rule : A → A → A → A) (seed : ℤ → A) (horizon : ℕ) (center : ℤ) :
    ∃! entries : ℤ → ℕ → Option A,
      let within := fun (t : ℕ) (x : ℤ) =>
        (t : ℤ) + center - x ≤ (horizon : ℤ) ∧ (t : ℤ) + x - center ≤ (horizon : ℤ)
      let decode := fun (x : ℤ) (t : ℕ) =>
        Nat.rec (seed x) (fun s prior => (entries x s).getD prior) t
      (∀ t x, within (t+1) x →
        decode x (t+1) = rule (decode (x-1) t) (decode x t) (decode (x+1) t)) ∧
      (∀ x t, entries x t =
        if within (t+1) x ∧ decode x (t+1) ≠ decode x t then some (decode x (t+1))
        else none) := by
  change ∃! entries, Valid rule seed horizon center entries
  refine ⟨canonical horizon center (evolve rule seed), ?_, ?_⟩
  · exact (canonical_is_unique _ _ _ _ _).mpr rfl
  · intro other valid
    exact (canonical_is_unique _ _ _ _ other).mp valid
