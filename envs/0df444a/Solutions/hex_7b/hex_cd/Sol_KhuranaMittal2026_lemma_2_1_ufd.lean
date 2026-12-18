-- Prove2me | solution 1 for KhuranaMittal2026.lemma_2_1_ufd
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:19:51.359351+00:00
-- url     : https://prove2.me/submissions/719c0655-dbb8-4b05-8c8d-65dd4b6635a5

import Theorems.hex_1a.hex_e2.Thm_KhuranaMittal2026_lemma_2_1_prime
import Mathlib

open KhuranaMittal2026

theorem solution {A : Type*} [CommRing A] [IsDomain A] (R : ℕ → Subring A)
    (hmono : Monotone R) (hufd : ∀ i, UniqueFactorizationMonoid ↥(R i))
    (hirr : ∀ i (p : ↥(R i)), Irreducible p →
      Irreducible (Subring.inclusion (hmono (Nat.le_succ i)) p)) :
    UniqueFactorizationMonoid ↥(⨆ i, R i) := by
  let f (i : ℕ) := Subring.inclusion (le_iSup R i)
  have stage (z : ↥(⨆ i, R i)) : ∃ i, (z : A) ∈ R i :=
    (Subring.mem_iSup_of_directed hmono.directed_le).mp z.property
  have liftPrime (i : ℕ) (p : R i) (hp : Prime p) : Prime (f i p) := by
    have later (j : ℕ) (h : i ≤ j) : Irreducible (Subring.inclusion (hmono h) p) := by
      induction h with
      | refl => exact hp.irreducible
      | @step j h ih => exact hirr j _ ih
    apply lemma_2_1_prime R hmono hufd
    constructor
    · intro hu
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      obtain ⟨k, hk⟩ := stage v
      apply (later (max i k) (le_max_left _ _)).not_isUnit
      exact isUnit_iff_exists_inv.mpr ⟨⟨v, hmono (le_max_right _ _) hk⟩,
        Subtype.ext (congrArg (fun z : ↥(⨆ i, R i) => (z : A)) hv)⟩
    · intro a b hab
      obtain ⟨k, hk⟩ := stage a
      obtain ⟨l, hl⟩ := stage b
      let j := max i (max k l)
      let a' : R j := ⟨a, hmono ((le_max_left k l).trans (le_max_right _ _)) hk⟩
      let b' : R j := ⟨b, hmono ((le_max_right k l).trans (le_max_right _ _)) hl⟩
      have h := (later j (le_max_left _ _)).isUnit_or_isUnit (a := a') (b := b')
        (Subtype.ext (congrArg (fun z : ↥(⨆ i, R i) => (z : A)) hab))
      exact h.imp (fun ha => ha.map (f j)) (fun hb => hb.map (f j))
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro a ha
  obtain ⟨i, hi⟩ := stage a
  let b : R i := ⟨a, hi⟩
  have := hufd i
  have hb : b ≠ 0 := fun h => ha (Subtype.ext (congrArg (fun z : R i => (z : A)) h))
  obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors b hb
  refine ⟨s.map (f i), ?_, Units.map (f i).toMonoidHom u, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
    exact liftPrime i p (hs p hp)
  · rw [Multiset.prod_hom]
    change f i s.prod * f i u = f i b
    rw [← map_mul, hu]
