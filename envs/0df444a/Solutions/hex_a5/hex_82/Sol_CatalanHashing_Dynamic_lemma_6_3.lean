-- Prove2me | solution 1 for CatalanHashing.Dynamic.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T10:15:34.622154+00:00
-- url     : https://prove2.me/submissions/37e2596f-7361-41d9-9b7f-e7a4b711dc43

import Definitions.hex_c1.hex_4b.Def_CatalanHashing_Dynamic_Buddy

open CatalanHashing.Dynamic

namespace BuddyProof

noncomputable abbrev weight (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

noncomputable def mass (blocks : List Subarray) : ℝ :=
  (blocks.map (fun q => weight q.1)).sum

private theorem split_mass (j k a : ℕ) (hjk : j ≤ k) :
    mass (remainderSubarrays j k a) + weight k = weight j := by
  have telescopes (n : ℕ) :
      ((List.range n).map (fun i => weight (j+i+1))).sum + weight (j+n) = weight j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.add_succ]
      unfold weight at *
      rw [pow_succ]
      linarith
  simpa [mass, remainderSubarrays, List.map_map, Function.comp_def, Nat.add_sub_of_le hjk]
    using telescopes (k-j)

private theorem remainder_depths (j k a : ℕ) :
    ((remainderSubarrays j k a).map Prod.fst).Nodup := by
  simp only [remainderSubarrays, List.map_map, Function.comp_def]
  exact (List.nodup_map_iff (fun i l eq => by change j+i+1 = j+l+1 at eq; omega)).mpr List.nodup_range

private theorem remainder_info {j k a : ℕ} {p : Subarray} (hp : p ∈ remainderSubarrays j k a) :
    j < p.1 ∧ p.1 ≤ k ∧ p.2 < 2^p.1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  let d := j+i
  change j < d+1 ∧ d+1 ≤ k ∧ siblingOffset d (a % 2^(d+1)) < 2^(d+1)
  refine ⟨by dsimp [d]; omega, by dsimp [d]; omega, ?_⟩
  have hb := Nat.mod_lt a (by positivity : 0 < 2^(d+1))
  unfold siblingOffset
  split <;> rw [pow_succ] at * <;> omega

/-- Free and allocated density sum to one, free depths are distinct, and each free
offset is a valid representative of its residue class. -/
private structure Invariant (s : BuddyState) : Prop where
  balance : mass s.free + s.allocatedDensity = 1
  depths : (s.free.map Prod.fst).Nodup
  offsets : ∀ p ∈ s.free, p.2 < 2^p.1

private theorem invariant_step {K k : ℕ} {s s' : BuddyState} (inv : Invariant s)
    (step : AllocStep K s k s') : Invariant s' := by
  obtain ⟨_,q,hq,hjk,deepest,a,_,_,rfl⟩ := step
  have erased : mass s.free = weight q.1 + mass (s.free.erase q) := by
    simpa [mass] using ((List.perm_cons_erase hq).map (fun b : Subarray => weight b.1)).sum_eq
  constructor
  · change mass (s.free.erase q ++ remainderSubarrays q.1 k a) +
        (weight k + s.allocatedDensity) = 1
    have hadd (u v : List Subarray) : mass (u++v) = mass u + mass v := by
      simp [mass]
    rw [hadd]
    linarith [inv.balance, split_mass q.1 k a hjk]
  · change ((s.free.erase q ++ remainderSubarrays q.1 k a).map Prod.fst).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨inv.depths.sublist (List.erase_sublist.map _), remainder_depths .., ?_⟩
    intro i hi j hj heq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    obtain ⟨lo,hi,_⟩ := remainder_info hb
    have h := deepest p (List.erase_subset hp) (heq ▸ hi)
    omega
  · intro p hp
    rcases List.mem_append.mp hp with old | new
    · exact inv.offsets p (List.erase_subset old)
    · exact (remainder_info new).2.2

private theorem reachable_invariant {K : ℕ} {s : BuddyState} (hs : BuddyReachable K s) :
    Invariant s := by
  induction hs with
  | refl =>
    constructor <;> simp [BuddyState.init, mass, BuddyState.allocatedDensity, weight]
  | tail _ edge ih =>
    obtain ⟨_,step⟩ := edge
    exact invariant_step ih step

private theorem mass_depth_sum (blocks : List Subarray) (h : (blocks.map Prod.fst).Nodup) :
    mass blocks = ∑ d ∈ (blocks.map Prod.fst).toFinset, weight d := by
  induction blocks with
  | nil => simp [mass]
  | cons q rest ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    have hnot : q.1 ∉ (rest.map Prod.fst).toFinset := by simpa using fresh
    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert hnot, ← ih nd]
    simp [mass]

/-- Every finite selection of distinct depths strictly beyond k has mass strictly
below the requested density, including when all depths through K are present. -/
private theorem small_tail (D : Finset ℕ) (k : ℕ) (deep : ∀ d ∈ D, k < d) :
    ∑ d ∈ D, weight d < weight k := by
  induction D using Finset.induction_on_min generalizing k with
  | empty => simp [weight]
  | insert a D smaller ih =>
    have fresh : a ∉ D := fun hm => (Nat.lt_irrefl _) (smaller a hm)
    have hka := deep a (Finset.mem_insert_self ..)
    have rest := ih a smaller
    have hw : weight a ≤ weight (k+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hka
    rw [Finset.sum_insert fresh]
    change weight a ≤ (1/2 : ℝ)^k * (1/2) at hw
    linarith

theorem allocate {K : ℕ} (s : BuddyState) (hs : BuddyReachable K s) (k : ℕ) (hk : k ≤ K)
    (hdens : s.allocatedDensity + weight k ≤ 1) : ∃ s', AllocStep K s k s' := by
  have inv := reachable_invariant hs
  have exists_fit : ∃ q ∈ s.free, q.1 ≤ k := by
    by_contra! h
    have tail := small_tail (s.free.map Prod.fst).toFinset k (by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
      exact h p hp)
    rw [←mass_depth_sum s.free inv.depths] at tail
    linarith [inv.balance]
  let candidates := s.free.toFinset.filter (fun q => q.1 ≤ k)
  have mem (q : Subarray) : q ∈ candidates ↔ q ∈ s.free ∧ q.1 ≤ k := by simp [candidates]
  obtain ⟨q,hq,hmax⟩ := candidates.exists_max_image Prod.fst (by
    obtain ⟨b,hb,hle⟩ := exists_fit; exact ⟨b,(mem b).mpr ⟨hb,hle⟩⟩)
  obtain ⟨hfree,hdepth⟩ := (mem q).mp hq
  have hvalid := inv.offsets q hfree
  refine ⟨_, hk, q, hfree, hdepth, fun b hb hle => hmax b ((mem b).mpr ⟨hb,hle⟩),
    q.2, lt_of_lt_of_le hvalid (Nat.pow_le_pow_right (by decide) hdepth), ?_, rfl⟩
  exact ⟨hdepth,Nat.mod_eq_of_lt hvalid⟩

end BuddyProof

theorem solution (K : ℕ) (s : BuddyState) (hs : BuddyReachable K s) (k : ℕ) (hk : k ≤ K)
    (hdens : s.allocatedDensity + (1 / 2 : ℝ) ^ k ≤ 1) :
    ∃ s', AllocStep K s k s' := BuddyProof.allocate s hs k hk hdens
