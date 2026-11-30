-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:00:56.187406+00:00
-- url     : https://prove2.me/submissions/01893694-86ec-4cd2-81f0-c48b4cbd554a

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine

set_option autoImplicit false

namespace RS3_S_claim42
open RecoveryStorage3SUM.Adaptive

lemma partPairs_nodup (X B : Finset ℤ) : (partPairs X B).Nodup := by
  unfold partPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    exact (Finset.sort_nodup _ _).map (fun b b' h => by simpa using h)
  · refine (Finset.sort_nodup X (· ≤ ·)).pairwise_of_forall_ne ?_
    intro a _ a' _ hne
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨b, _, rfl⟩ := hx
    obtain ⟨b', _, h⟩ := hx'
    exact hne (congrArg Prod.fst h).symm

lemma mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma paddedMap_lt (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) (x : ℕ) :
    paddedMap X B R p x < 2 * p := by
  unfold paddedMap
  have := residue_lt p hp
  have := Nat.mod_lt x hp
  split
  · split_ifs
    · omega
    · exact Nat.lt_of_lt_of_le (residue_lt p hp _) (by omega)
  · omega

/-- Collision count as a sum of squared fibres. -/
lemma coll_eq (s : Finset ℕ) (f : ℕ → ℕ) (T : Finset ℕ) (hT : ∀ x ∈ s, f x ∈ T) :
    ((s ×ˢ s).filter fun x => f x.1 = f x.2).card =
      ∑ y ∈ T, ((s.filter fun x => f x = y).card) ^ 2 := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  have h1 : ∀ x ∈ s, (∑ x' ∈ s, if f x = f x' then 1 else 0) =
      (s.filter fun x' => f x' = f x).card := by
    intro x _
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun x' _ => by
      by_cases h : f x = f x' <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (s.filter fun x' => f x' = y).card)]
  · simp [sq]
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rw [hx.2]

lemma fibre_low (X B R : Finset ℤ) (p : ℕ) (r : ℕ) (hr : r < p) :
    ((Finset.range (2 * p)).filter fun x => paddedMap X B R p x = r).card ≤
      (unmarkedClass X B R p r).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => (partPairs X B).getD x (0, 0))
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨_, hx⟩ := hx
    unfold paddedMap at hx
    split at hx
    · rename_i ab hab
      split_ifs at hx with hm
      · omega
      · have hmem : ab ∈ partPairs X B := List.mem_of_getElem? hab
        have hget : (partPairs X B).getD x (0, 0) = ab := by
          rw [List.getD_eq_getElem?_getD, hab]; rfl
        simp only [Finset.mem_coe]
        rw [hget]
        obtain ⟨h1, h2⟩ := mem_partPairs hmem
        unfold unmarkedClass
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨h1, h2⟩, hx, hm⟩
    · omega
  · intro x hx x' hx' hxx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hx'
    have valid : ∀ z, paddedMap X B R p z = r → z < (partPairs X B).length := by
      intro z hz
      unfold paddedMap at hz
      split at hz
      · rename_i ab hab
        exact (List.getElem?_eq_some_iff.mp hab).1
      · omega
    have h1 := valid x hx.2
    have h2 := valid x' hx'.2
    simp only at hxx
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hxx
    exact (List.Nodup.getElem_inj_iff (partPairs_nodup X B)).mp hxx

lemma fibre_high (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) (y : ℕ) (hy : p ≤ y) :
    ((Finset.range (2 * p)).filter fun x => paddedMap X B R p x = y).card ≤ 2 := by
  classical
  have hsub : ((Finset.range (2 * p)).filter fun x => paddedMap X B R p x = y) ⊆
      {y - p, y} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx2, hx⟩ := hx
    have hmod : p + x % p = y := by
      unfold paddedMap at hx
      split at hx
      · split_ifs at hx
        · exact hx
        · exact absurd hx (Nat.ne_of_lt (Nat.lt_of_lt_of_le (residue_lt p hp _) hy))
      · exact hx
    have := Nat.mod_add_div x p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hq : x / p < 2 := by
      rw [Nat.div_lt_iff_lt_mul hp]; linarith
    interval_cases h : x / p
    · left; omega
    · right; omega
  calc _ ≤ ({y - p, y} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

theorem main {A : Finset ℤ} {L : ℕ} (B R : Finset ℤ) (p : ℕ) (hp : 0 < p) (π : A → Fin L)
    (i : Fin L) :
    collisionProb (2 * p) (paddedMap (part π i) B R p) ≤
      1 / (p : ℝ) + ∑ r ∈ Finset.range p, ((load B R p π i r : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
  classical
  set X := part π i
  set f := paddedMap X B R p
  set F : ℕ → ℕ := fun y => ((Finset.range (2 * p)).filter fun x => f x = y).card with hF
  have hT : ∀ x ∈ Finset.range (2 * p), f x ∈ Finset.range (2 * p) := by
    intro x _; exact Finset.mem_range.mpr (paddedMap_lt X B R p hp x)
  have hcount := coll_eq (Finset.range (2 * p)) f (Finset.range (2 * p)) hT
  have hsplit : Finset.range (2 * p) = Finset.range p ∪ Finset.Ico p (2 * p) := by
    ext y; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range p) (Finset.Ico p (2 * p)) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hlow : ∑ y ∈ Finset.range p, F y ^ 2 ≤ ∑ r ∈ Finset.range p, load B R p π i r ^ 2 := by
    apply Finset.sum_le_sum
    intro r hr
    apply Nat.pow_le_pow_left
    exact fibre_low X B R p r (Finset.mem_range.mp hr)
  have hhigh : ∑ y ∈ Finset.Ico p (2 * p), F y ^ 2 ≤ 4 * p := by
    calc ∑ y ∈ Finset.Ico p (2 * p), F y ^ 2 ≤ ∑ y ∈ Finset.Ico p (2 * p), 4 := by
          apply Finset.sum_le_sum
          intro y hy
          have := fibre_high X B R p hp y (Finset.mem_Ico.mp hy).1
          have : F y ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left this 2
          simpa using this
      _ = 4 * p := by simp; omega
  have htot : ((Finset.range (2 * p) ×ˢ Finset.range (2 * p)).filter
      fun x => f x.1 = f x.2).card ≤ ∑ r ∈ Finset.range p, load B R p π i r ^ 2 + 4 * p := by
    rw [hcount, ← Finset.sum_range_add_sum_Ico _ (by omega : p ≤ 2 * p)]
    exact Nat.add_le_add hlow hhigh
  unfold collisionProb
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ (by positivity)]
  have htot' : (((Finset.range (2 * p) ×ˢ Finset.range (2 * p)).filter
      fun x => f x.1 = f x.2).card : ℝ) ≤
      ∑ r ∈ Finset.range p, (load B R p π i r : ℝ) ^ 2 + 4 * p := by
    exact_mod_cast htot
  have hsum : (1 / (p : ℝ) + ∑ r ∈ Finset.range p, ((load B R p π i r : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)))
      * ((2 * p : ℕ) : ℝ) ^ 2 = 4 * p + ∑ r ∈ Finset.range p, (load B R p π i r : ℝ) ^ 2 := by
    rw [add_mul, Finset.sum_mul]
    push_cast
    congr 1
    · field_simp; ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      field_simp
      ring
  rw [hsum]
  linarith

end RS3_S_claim42

open RecoveryStorage3SUM.Adaptive in
theorem solution {A : Finset ℤ} {L : ℕ} (B R : Finset ℤ) (p : ℕ) (hp : 0 < p) (π : A → Fin L)
    (i : Fin L) :
    collisionProb (2 * p) (paddedMap (part π i) B R p) ≤
      1 / (p : ℝ) + ∑ r ∈ Finset.range p, ((load B R p π i r : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) :=
  RS3_S_claim42.main B R p hp π i
