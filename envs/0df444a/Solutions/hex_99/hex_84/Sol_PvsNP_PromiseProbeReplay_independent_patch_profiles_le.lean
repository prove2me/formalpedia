-- Prove2me | solution 1 for PvsNP.PromiseProbeReplay.independent_patch_profiles_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:27:36.64727+00:00
-- url     : https://prove2.me/submissions/0867eec3-dc4d-4831-a212-fb0e6b05f9fb

import Mathlib

namespace PvsNPPromiseProbeReplay

variable {Index : Type*} [DecidableEq Index]

/-- Replace the coordinates in one slot and keep the base word elsewhere. -/
def patch (base : Index → Bool) (owned : Finset Index) (choice : owned → Bool) :
    Index → Bool :=
  fun i => if member : i ∈ owned then choice ⟨i, member⟩ else base i

/-- In a promise determined by probes, every admissible patch is
determined by the probes that the patch actually owns. -/
theorem card_choices_le_local_probes (allowed : (Index → Bool) → Prop)
    (base : Index → Bool) (probes owned : Finset Index) (choices : Finset (owned → Bool))
    (determined : ∀ a b, allowed a → allowed b →
      (∀ i ∈ probes, a i = b i) → a = b)
    (valid : ∀ c ∈ choices, allowed (patch base owned c)) :
    choices.card ≤ 2 ^ (probes ∩ owned).card := by
  let probeKey (choice : owned → Bool) (i : ↥(probes ∩ owned)) : Bool :=
    choice ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
  have injective : Set.InjOn probeKey (choices : Set (owned → Bool)) := by
    intro first firstMem second secondMem same
    have whole : patch base owned first = patch base owned second := by
      apply determined _ _ (valid first firstMem) (valid second secondMem)
      intro i isProbe
      by_cases inside : i ∈ owned
      · simpa only [patch, dif_pos inside, probeKey] using
          congrFun same ⟨i, Finset.mem_inter.mpr ⟨isProbe, inside⟩⟩
      · simp [patch, inside]
    funext i
    simpa only [patch, dif_pos i.property] using congrFun whole i.val
  have bound := Finset.card_le_card_of_injOn probeKey
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) injective
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using bound

/-- Independent promise-preserving patches over disjoint slots have
at most one unrestricted Boolean trial per probe, even if the slots
have no interval structure. -/
theorem independent_patch_profiles_le {Slot : Type*}
    (allowed : (Index → Bool) → Prop) (base : Index → Bool) (probes : Finset Index)
    (slots : Finset Slot) (owned : Slot → Finset Index)
    (choices : (slot : Slot) → Finset (owned slot → Bool))
    (disjoint : (slots : Set Slot).PairwiseDisjoint owned)
    (determined : ∀ a b, allowed a → allowed b →
      (∀ i ∈ probes, a i = b i) → a = b)
    (valid : ∀ slot ∈ slots, ∀ c ∈ choices slot, allowed (patch base (owned slot) c)) :
    (∏ slot ∈ slots, (choices slot).card) ≤ 2 ^ probes.card := by
  classical
  have pairwise : (slots : Set Slot).PairwiseDisjoint fun slot => probes ∩ owned slot := by
    intro first firstMem second secondMem distinct
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (disjoint firstMem secondMem distinct)
  have within : (slots.biUnion (fun slot => probes ∩ owned slot)) ⊆ probes := by
    intro i member
    obtain ⟨slot, _, hi⟩ := Finset.mem_biUnion.mp member
    exact (Finset.mem_inter.mp hi).1
  calc
    _ ≤ ∏ slot ∈ slots, 2 ^ (probes ∩ owned slot).card :=
      Finset.prod_le_prod' fun slot member =>
        card_choices_le_local_probes allowed base probes (owned slot) (choices slot)
          determined (valid slot member)
    _ = 2 ^ (slots.biUnion (fun slot => probes ∩ owned slot)).card := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.card_biUnion pairwise]
    _ ≤ 2 ^ probes.card := Nat.pow_le_pow_right (by decide) (Finset.card_le_card within)

end PvsNPPromiseProbeReplay

theorem solution {Index : Type*} [DecidableEq Index] {Slot : Type*}
    (allowed : (Index → Bool) → Prop) (base : Index → Bool) (probes : Finset Index)
    (slots : Finset Slot) (owned : Slot → Finset Index)
    (choices : (slot : Slot) → Finset (owned slot → Bool))
    (disjoint : (slots : Set Slot).PairwiseDisjoint owned)
    (determined : ∀ a b, allowed a → allowed b →
      (∀ i ∈ probes, a i = b i) → a = b)
    (valid : ∀ slot ∈ slots, ∀ c ∈ choices slot, allowed (fun i => if member : i ∈ owned slot then c ⟨i, member⟩ else base i)) :
    (∏ slot ∈ slots, (choices slot).card) ≤ 2 ^ probes.card := by
  exact PvsNPPromiseProbeReplay.independent_patch_profiles_le allowed base probes slots
    owned choices disjoint determined valid
