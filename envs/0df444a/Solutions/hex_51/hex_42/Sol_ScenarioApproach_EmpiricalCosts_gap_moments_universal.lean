-- Prove2me | solution 1 for ScenarioApproach.EmpiricalCosts.gap_moments_universal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T06:50:48.181888+00:00
-- url     : https://prove2.me/submissions/2b24677c-8a93-4de1-86ed-a00e577e0a61

import Mathlib
import Definitions.hex_48.hex_bd.Def_ScenarioApproach_EmpiricalCosts_scenarioProgram
import Definitions.hex_2a.hex_26.Def_ScenarioApproach_EmpiricalCosts_empiricalCost
import Definitions.hex_18.hex_f0.Def_ScenarioApproach_EmpiricalCosts_risk
import Definitions.hex_aa.hex_f8.Def_ScenarioApproach_EmpiricalCosts_nondegenerate

namespace ScenarioApproach.EmpiricalCosts

open Finset

/-- number of entries strictly above `x` -/
noncomputable def cntGt {m : ℕ} (c : Fin m → ℝ) (x : ℝ) : ℕ := (univ.filter fun i => x < c i).card
/-- number of entries at least `x` -/
noncomputable def cntGe {m : ℕ} (c : Fin m → ℝ) (x : ℝ) : ℕ := (univ.filter fun i => x ≤ c i).card

lemma cntGt_le_cntGe {m : ℕ} (c : Fin m → ℝ) (x : ℝ) : cntGt c x ≤ cntGe c x :=
  card_le_card fun i => by simp only [mem_filter, mem_univ, true_and]; exact le_of_lt

lemma cntGe_le_cntGt_of_lt {m : ℕ} (c : Fin m → ℝ) {x y : ℝ} (h : x < y) :
    cntGe c y ≤ cntGt c x :=
  card_le_card fun i => by simp only [mem_filter, mem_univ, true_and]; exact h.trans_le

lemma kthLargest_spec {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    cntGt c (kthLargest c k) < k ∧ k ≤ cntGe c (kthLargest c k) := by
  set σ := Tuple.sort c
  have hmono : Monotone (c ∘ σ) := Tuple.monotone_sort c
  set p0 : Fin m := ⟨m - k, by omega⟩
  have hv : kthLargest c k = c (σ p0) := by
    simp [kthLargest, hk1, hkm, σ, p0]
  rw [hv]
  constructor
  · -- {i | c (σ p0) < c i} has card ≤ card (Ioi p0) = k - 1
    have h1 : cntGt c (c (σ p0)) = (univ.filter fun p => c (σ p0) < c (σ p)).card := by
      unfold cntGt
      refine (card_bij (fun p _ => σ p) ?_ ?_ ?_).symm
      · intro p hp; simpa using hp
      · intro a _ b _ h; exact σ.injective h
      · intro i hi; refine ⟨σ.symm i, ?_, by simp⟩; simpa using hi
    rw [h1]
    have h2 : (univ.filter fun p => c (σ p0) < c (σ p)) ⊆ Ioi p0 := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      simp only [mem_Ioi]
      by_contra hle
      push Not at hle
      have := hmono hle
      simp only [Function.comp] at this
      linarith
    have h3 := card_le_card h2
    rw [Fin.card_Ioi] at h3
    have : (p0 : ℕ) = m - k := rfl
    omega
  · have h1 : cntGe c (c (σ p0)) = (univ.filter fun p => c (σ p0) ≤ c (σ p)).card := by
      unfold cntGe
      refine (card_bij (fun p _ => σ p) ?_ ?_ ?_).symm
      · intro p hp; simpa using hp
      · intro a _ b _ h; exact σ.injective h
      · intro i hi; refine ⟨σ.symm i, ?_, by simp⟩; simpa using hi
    rw [h1]
    have h2 : Ici p0 ⊆ (univ.filter fun p => c (σ p0) ≤ c (σ p)) := by
      intro p hp
      simp only [mem_Ici] at hp
      simp only [mem_filter, mem_univ, true_and]
      exact hmono hp
    have h3 := card_le_card h2
    rw [Fin.card_Ici] at h3
    have : (p0 : ℕ) = m - k := rfl
    omega

lemma lt_kthLargest_iff {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    x < kthLargest c k ↔ k ≤ cntGt c x := by
  obtain ⟨h1, h2⟩ := kthLargest_spec c hk1 hkm
  constructor
  · intro hx; exact h2.trans (cntGe_le_cntGt_of_lt c hx)
  · intro hx; by_contra hle; push Not at hle
    have : cntGt c x ≤ cntGt c (kthLargest c k) :=
      card_le_card fun i => by
        simp only [mem_filter, mem_univ, true_and]; intro h; exact lt_of_le_of_lt hle h
    omega

lemma kthLargest_lt_iff {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    kthLargest c k < x ↔ cntGe c x < k := by
  obtain ⟨h1, h2⟩ := kthLargest_spec c hk1 hkm
  constructor
  · intro hx; exact lt_of_le_of_lt (cntGe_le_cntGt_of_lt c hx) h1
  · intro hx; by_contra hle; push Not at hle
    have : cntGe c (kthLargest c k) ≤ cntGe c x :=
      card_le_card fun i => by
        simp only [mem_filter, mem_univ, true_and]; intro h; exact le_trans hle h
    omega

lemma kthLargest_le_iff {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    kthLargest c k ≤ x ↔ cntGt c x < k := by
  rw [← not_lt, lt_kthLargest_iff c hk1 hkm]; omega

lemma le_kthLargest_iff {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    x ≤ kthLargest c k ↔ k ≤ cntGe c x := by
  rw [← not_lt, kthLargest_lt_iff c hk1 hkm]; omega

lemma kthLargest_succ_le {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    kthLargest c (k + 1) ≤ kthLargest c k := by
  rw [kthLargest_le_iff c (by omega) hkm]
  have := (kthLargest_spec c hk1 (by omega)).1
  omega

lemma kthLargest_anti {m : ℕ} (c : Fin m → ℝ) {k k' : ℕ} (hk1 : 1 ≤ k) (hkk : k ≤ k')
    (hkm : k' ≤ m) : kthLargest c k' ≤ kthLargest c k := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (kthLargest_succ_le c (by omega) hkm).trans (ih (by omega))

lemma kthLargest_eq_of {m : ℕ} (c : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {v : ℝ}
    (h1 : cntGt c v < k) (h2 : k ≤ cntGe c v) : kthLargest c k = v := by
  apply le_antisymm
  · rw [kthLargest_le_iff c hk1 hkm]; exact h1
  · rw [le_kthLargest_iff c hk1 hkm]; exact h2

lemma cntGt_comp_perm {m : ℕ} (c : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (x : ℝ) :
    cntGt (c ∘ σ) x = cntGt c x := by
  unfold cntGt
  refine card_bij (fun p _ => σ p) ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro a _ b _ h; exact σ.injective h
  · intro i hi; refine ⟨σ.symm i, ?_, by simp⟩; simpa using hi

lemma cntGe_comp_perm {m : ℕ} (c : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (x : ℝ) :
    cntGe (c ∘ σ) x = cntGe c x := by
  unfold cntGe
  refine card_bij (fun p _ => σ p) ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro a _ b _ h; exact σ.injective h
  · intro i hi; refine ⟨σ.symm i, ?_, by simp⟩; simpa using hi

lemma kthLargest_comp_perm {m : ℕ} (c : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    kthLargest (c ∘ σ) k = kthLargest c k := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · obtain ⟨h1, h2⟩ := kthLargest_spec c hk.1 hk.2
    apply kthLargest_eq_of _ hk.1 hk.2
    · rwa [cntGt_comp_perm]
    · rwa [cntGe_comp_perm]
  · simp [kthLargest, hk]

end ScenarioApproach.EmpiricalCosts


namespace ScenarioApproach.EmpiricalCosts

variable {n : ℕ} {Δ : Type*}

lemma le_worstCost {m : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ) (ω : Fin m → Δ)
    (ν : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℓ ν (ω i) ≤ worstCost ℓ ω ν :=
  le_ciSup (f := fun i => ℓ ν (ω i)) (Set.finite_range _).bddAbove i

lemma worstCost_le {m : ℕ} [NeZero m] (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ) (ω : Fin m → Δ)
    (ν : EuclideanSpace ℝ (Fin n)) {c : ℝ} (h : ∀ i, ℓ ν (ω i) ≤ c) : worstCost ℓ ω ν ≤ c :=
  ciSup_le h

lemma exists_eq_worstCost {m : ℕ} [NeZero m] (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (ω : Fin m → Δ) (ν : EuclideanSpace ℝ (Fin n)) : ∃ i, ℓ ν (ω i) = worstCost ℓ ω ν :=
  exists_eq_ciSup_of_finite

lemma worstCost_lt {m : ℕ} [NeZero m] (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ) (ω : Fin m → Δ)
    (ν : EuclideanSpace ℝ (Fin n)) {c : ℝ} (h : ∀ i, ℓ ν (ω i) < c) : worstCost ℓ ω ν < c := by
  obtain ⟨i, hi⟩ := exists_eq_worstCost ℓ ω ν
  rw [← hi]; exact h i

lemma worstCost_comp_perm {m : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ) (ω : Fin m → Δ)
    (σ : Equiv.Perm (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    worstCost ℓ (ω ∘ σ) ν = worstCost ℓ ω ν := by
  unfold worstCost
  exact σ.surjective.iSup_comp (fun i => ℓ ν (ω i))

lemma isSolution_comp_perm {m : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ) (ω : Fin m → Δ)
    (σ : Equiv.Perm (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    IsSolution ℓ (ω ∘ σ) ν ↔ IsSolution ℓ ω ν := by
  unfold IsSolution
  simp only [worstCost_comp_perm]

/-- Adding scenarios whose cost at a solution does not exceed its worst cost keeps the solution. -/
lemma isSolution_of_add {N L : ℕ} [NeZero N] (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (x : Fin L → Δ) (f : Fin N → Fin L) (ν0 : EuclideanSpace ℝ (Fin n))
    (hsol : IsSolution ℓ (x ∘ f) ν0)
    (hnew : ∀ i, (∀ j, f j ≠ i) → ℓ ν0 (x i) ≤ worstCost ℓ (x ∘ f) ν0) :
    IsSolution ℓ x ν0 := by
  have hL : NeZero L := ⟨fun h => by subst h; exact (f 0).elim0⟩
  intro ν'
  have h1 : worstCost ℓ x ν0 ≤ worstCost ℓ (x ∘ f) ν0 := by
    apply worstCost_le
    intro i
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      exact le_worstCost ℓ (x ∘ f) ν0 j
    · push Not at hi
      exact hnew i hi
  have h2 : worstCost ℓ (x ∘ f) ν' ≤ worstCost ℓ x ν' := by
    apply worstCost_le
    intro j
    exact le_worstCost ℓ x ν' (f j)
  exact h1.trans ((hsol ν').trans h2)

/-- Removing scenarios that are not active at a solution keeps the solution (convexity). -/
lemma isSolution_of_remove {N L : ℕ} [NeZero N] (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (hconv : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ ν δ)
    (x : Fin L → Δ) (f : Fin N → Fin L) (ν1 : EuclideanSpace ℝ (Fin n))
    (hsol : IsSolution ℓ x ν1)
    (hact : ∀ i, ℓ ν1 (x i) = worstCost ℓ x ν1 → ∃ j, f j = i) :
    IsSolution ℓ (x ∘ f) ν1 := by
  have hL : NeZero L := ⟨fun h => by subst h; exact (f 0).elim0⟩
  set W := worstCost ℓ x ν1 with hW
  -- worst cost of the subsample at ν1 equals W
  have hWsub : worstCost ℓ (x ∘ f) ν1 = W := by
    apply le_antisymm
    · apply worstCost_le; intro j; exact le_worstCost ℓ x ν1 (f j)
    · obtain ⟨i, hi⟩ := exists_eq_worstCost ℓ x ν1
      obtain ⟨j, rfl⟩ := hact i hi
      rw [hW, ← hi]; exact le_worstCost ℓ (x ∘ f) ν1 j
  intro ν'
  rw [hWsub]
  by_contra hlt
  push Not at hlt
  set B := worstCost ℓ (x ∘ f) ν'
  -- segment point
  let νt : ℝ → EuclideanSpace ℝ (Fin n) := fun t => (1 - t) • ν1 + t • ν'
  have hconvt : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i,
      ℓ (νt t) (x i) ≤ (1 - t) * ℓ ν1 (x i) + t * ℓ ν' (x i) := by
    intro t ht0 ht1 i
    have := (hconv (x i)).2 (Set.mem_univ ν1) (Set.mem_univ ν') (by linarith : (0:ℝ) ≤ 1 - t)
      ht0 (by ring)
    simpa [smul_eq_mul] using this
  -- for each i, eventually (t → 0+) the affine bound is < W
  have hev : ∀ i, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 - t) * ℓ ν1 (x i) + t * ℓ ν' (x i) < W := by
    intro i
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      have hb : ℓ ν' (x (f j)) ≤ B := le_worstCost ℓ (x ∘ f) ν' j
      have ha : ℓ ν1 (x (f j)) ≤ W := le_worstCost ℓ x ν1 (f j)
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      obtain ⟨ht0, ht1⟩ := ht
      nlinarith
    · have ha : ℓ ν1 (x i) < W := by
        rcases (le_worstCost ℓ x ν1 i).lt_or_eq with h | h
        · exact h
        · exact absurd (hact i h) hi
      have hcont : Continuous fun t : ℝ => (1 - t) * ℓ ν1 (x i) + t * ℓ ν' (x i) := by
        fun_prop
      have : ∀ᶠ t in nhds (0:ℝ), (1 - t) * ℓ ν1 (x i) + t * ℓ ν' (x i) < W := by
        apply hcont.continuousAt.eventually_lt continuousAt_const
        simpa using ha
      exact nhdsWithin_le_nhds this
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ i, (1 - t) * ℓ ν1 (x i) + t * ℓ ν' (x i) < W) ∧ t ∈ Set.Ioo 0 1 :=
    (Filter.eventually_all.2 hev).and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
  obtain ⟨t, ht, ht01⟩ := hall.exists
  have hlt' : worstCost ℓ x (νt t) < W := by
    apply worstCost_lt
    intro i
    exact (hconvt t ht01.1.le ht01.2.le i).trans_lt (ht i)
  exact absurd (hsol (νt t)) (not_le.2 hlt')

lemma solution_unique {m : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν) (hm : 1 ≤ m)
    (ω : Fin m → Δ) {ν ν' : EuclideanSpace ℝ (Fin n)} (h : IsSolution ℓ ω ν)
    (h' : IsSolution ℓ ω ν') : ν = ν' :=
  (hexu m hm ω).unique h h'

end ScenarioApproach.EmpiricalCosts


namespace ScenarioApproach.EmpiricalCosts

open Finset

/-- rank pattern: `0` for the top-`d` block, `t ≥ 1` for the `(d+t)`-th largest otherwise. -/
noncomputable def rk {L : ℕ} (d : ℕ) (c : Fin L → ℝ) (i : Fin L) : ℕ := (cntGt c (c i) + 1) - d

/-- fiber structure of a nondegenerate rank pattern -/
def InPi {L : ℕ} (d : ℕ) (r : Fin L → ℕ) : Prop :=
  ∀ t : ℕ, (univ.filter fun i => r i = t).card = if t = 0 then d else if t ≤ L - d then 1 else 0

lemma rk_comp_perm {L : ℕ} (d : ℕ) (c : Fin L → ℝ) (σ : Equiv.Perm (Fin L)) :
    rk d (c ∘ σ) = rk d c ∘ σ := by
  funext i; simp [rk, cntGt_comp_perm]

lemma card_filter_comp_perm {L : ℕ} (σ : Equiv.Perm (Fin L)) (q : Fin L → Prop) [DecidablePred q] :
    (univ.filter fun i => q (σ i)).card = (univ.filter fun i => q i).card := by
  refine card_bij (fun p _ => σ p) ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro a _ b _ h; exact σ.injective h
  · intro i hi; refine ⟨σ.symm i, ?_, by simp⟩; simpa using hi

lemma inPi_comp_perm {L : ℕ} {d : ℕ} {r : Fin L → ℕ} (h : InPi d r) (σ : Equiv.Perm (Fin L)) :
    InPi d (r ∘ σ) := by
  intro t
  rw [← h t]
  exact card_filter_comp_perm σ (fun i => r i = t)

lemma cntGt_self_lt {L : ℕ} (c : Fin L → ℝ) (i : Fin L) : cntGt c (c i) < L := by
  unfold cntGt
  calc (univ.filter fun l => c i < c l).card < (univ : Finset (Fin L)).card := by
        apply card_lt_card
        refine ⟨subset_univ _, fun h => ?_⟩
        have := h (mem_univ i)
        simp at this
    _ = L := by simp

/-- exact counts from strictness -/
lemma cntGe_kthLargest_eq {L d : ℕ} (c : Fin L → ℝ) (hd : 1 ≤ d)
    (hstrict : ∀ k, d ≤ k → k < L → kthLargest c k ≠ kthLargest c (k + 1))
    {k : ℕ} (hdk : d ≤ k) (hkL : k ≤ L) : cntGe c (kthLargest c k) = k := by
  have h1 := (kthLargest_spec c (by omega) hkL).2
  apply le_antisymm _ h1
  rcases hkL.lt_or_eq with hk | hk
  · have hle := kthLargest_succ_le c (by omega) (by omega : k + 1 ≤ L)
    have hlt : kthLargest c (k + 1) < kthLargest c k :=
      lt_of_le_of_ne hle (Ne.symm (hstrict k hdk hk))
    have := (kthLargest_lt_iff c (by omega) (by omega : k + 1 ≤ L) _).1 hlt
    omega
  · subst hk
    unfold cntGe
    calc _ ≤ (univ : Finset (Fin k)).card := card_le_card (filter_subset _ _)
      _ = k := by simp

lemma inPi_of_strict {L d : ℕ} (c : Fin L → ℝ) (hd : 1 ≤ d) (hdL : d ≤ L)
    (hstrict : ∀ k, d ≤ k → k < L → kthLargest c k ≠ kthLargest c (k + 1)) :
    InPi d (rk d c) := by
  intro t
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp only [if_true]
    have : (univ.filter fun i => rk d c i = 0) = univ.filter fun i => kthLargest c d ≤ c i := by
      ext i
      rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      rw [← not_lt, lt_kthLargest_iff c hd hdL]
      unfold rk
      omega
    rw [this]
    exact cntGe_kthLargest_eq c hd hstrict le_rfl hdL
  · simp only [Nat.pos_iff_ne_zero.1 ht, if_false]
    split_ifs with htL
    · -- s = t + d - 1 ∈ [d, L-1]
      set s := t + d - 1 with hs
      have hfil : (univ.filter fun i => rk d c i = t) =
          (univ.filter fun i => kthLargest c (s + 1) ≤ c i) \
            (univ.filter fun i => kthLargest c s ≤ c i) := by
        ext i
        rw [mem_sdiff, mem_filter, mem_filter, mem_filter]
        simp only [mem_univ, true_and]
        rw [← not_lt, ← not_lt, lt_kthLargest_iff c (by omega) (by omega),
          lt_kthLargest_iff c (by omega) (by omega)]
        unfold rk
        omega
      rw [hfil, card_sdiff_of_subset]
      · have e1 := cntGe_kthLargest_eq c hd hstrict (k := s + 1) (by omega) (by omega)
        have e2 := cntGe_kthLargest_eq c hd hstrict (k := s) (by omega) (by omega)
        unfold cntGe at e1 e2
        rw [e1, e2]; omega
      · intro i
        simp only [mem_filter, mem_univ, true_and]
        intro h
        exact (kthLargest_succ_le c (by omega) (by omega)).trans h
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      have := cntGt_self_lt c i
      simp only [rk]
      omega

/-- comparison through ranks below the top block -/
lemma lt_iff_rk_lt {L d : ℕ} (c : Fin L → ℝ) {i j : Fin L} (hj : 1 ≤ rk d c j) :
    c j < c i ↔ rk d c i < rk d c j := by
  simp only [rk] at hj ⊢
  constructor
  · intro h
    have : cntGt c (c i) < cntGt c (c j) := by
      unfold cntGt
      apply card_lt_card
      refine ⟨fun l hl => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact h.trans hl
      · have := hsub (show i ∈ univ.filter fun l => c j < c l by simp [h])
        simp at this
    omega
  · intro h
    by_contra hle
    push Not at hle
    have : cntGt c (c j) ≤ cntGt c (c i) :=
      card_le_card fun l => by
        simp only [mem_filter, mem_univ, true_and]; intro hl; exact lt_of_le_of_lt hle hl
    omega

lemma noTie_of_inPi {L d : ℕ} (c : Fin L → ℝ) (hpi : InPi d (rk d c)) {i j : Fin L}
    (hi : 1 ≤ rk d c i) (hji : c j = c i) : j = i := by
  have hr : rk d c j = rk d c i := by simp [rk, hji]
  have hcard := hpi (rk d c i)
  have hne : rk d c i ≠ 0 := by omega
  simp only [hne, if_false] at hcard
  split_ifs at hcard with h
  · rw [card_eq_one] at hcard
    obtain ⟨a, ha⟩ := hcard
    have hj' : j ∈ univ.filter fun l => rk d c l = rk d c i := by simp [hr]
    have hi' : i ∈ univ.filter fun l => rk d c l = rk d c i := by simp
    rw [ha] at hj' hi'
    simp at hj' hi'
    rw [hj', hi']
  · have hi' : i ∈ univ.filter fun l => rk d c l = rk d c i := by simp
    rw [card_eq_zero] at hcard
    rw [hcard] at hi'
    simp at hi'

/-- gap pattern in terms of costs: new sample `j` has exactly `d + a j` originals above it -/
def Pat {N M : ℕ} (d : ℕ) (a : Fin M → ℕ) (c : Fin (N + M) → ℝ) : Prop :=
  ∀ j : Fin M, cntGt (fun i : Fin N => c (Fin.castAdd M i)) (c (Fin.natAdd N j)) = d + a j

/-- gap pattern in terms of ranks -/
def Pat' {N M : ℕ} (d : ℕ) (a : Fin M → ℕ) (r : Fin (N + M) → ℕ) : Prop :=
  ∀ j : Fin M, 1 ≤ r (Fin.natAdd N j) ∧
    (univ.filter fun i : Fin N => r (Fin.castAdd M i) < r (Fin.natAdd N j)).card = d + a j

lemma pat_iff_pat' {N M : ℕ} (d : ℕ) (a : Fin M → ℕ) (c : Fin (N + M) → ℝ) :
    Pat d a c ↔ Pat' d a (rk d c) := by
  have key : ∀ j : Fin M, 1 ≤ rk d c (Fin.natAdd N j) →
      cntGt (fun i : Fin N => c (Fin.castAdd M i)) (c (Fin.natAdd N j)) =
        (univ.filter fun i : Fin N => rk d c (Fin.castAdd M i) < rk d c (Fin.natAdd N j)).card := by
    intro j hj
    unfold cntGt
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact lt_iff_rk_lt c hj
  constructor
  · intro h j
    have hj : 1 ≤ rk d c (Fin.natAdd N j) := by
      have h1 := h j
      have : cntGt (fun i : Fin N => c (Fin.castAdd M i)) (c (Fin.natAdd N j)) ≤
          cntGt c (c (Fin.natAdd N j)) := by
        unfold cntGt
        refine card_le_card_of_injOn (fun i => Fin.castAdd M i) ?_ ?_
        · intro i hi; simpa using hi
        · intro a _ b _ hab; exact Fin.castAdd_injective _ _ hab
      simp only [rk]; omega
    exact ⟨hj, (key j hj) ▸ h j⟩
  · intro h j
    rw [key j (h j).1]; exact (h j).2

open Classical in
/-- number of relabelings of a pattern satisfying the gap pattern -/
noncomputable def kappa {N M : ℕ} (d : ℕ) (a : Fin M → ℕ) (p : Fin (N + M) → ℕ) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin (N + M)) => Pat' d a (p ∘ σ)).card

lemma kappa_comp_perm {N M : ℕ} (d : ℕ) (a : Fin M → ℕ) (p : Fin (N + M) → ℕ)
    (τ : Equiv.Perm (Fin (N + M))) : kappa d a (p ∘ τ) = kappa d a p := by
  classical
  unfold kappa
  refine card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ; simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    convert hσ using 1
    rw [Equiv.Perm.coe_mul]; rfl
  · intro a _ b _ h; exact mul_left_cancel h
  · intro σ hσ; refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    convert hσ using 1
    funext i; simp

lemma exists_perm_of_inPi {L d : ℕ} {p q : Fin L → ℕ} (hp : InPi d p) (hq : InPi d q) :
    ∃ τ : Equiv.Perm (Fin L), q = p ∘ τ := by
  classical
  have e : ∀ t, {i // q i = t} ≃ {i // p i = t} := fun t =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, hp t, hq t])
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map e i).symm

lemma kappa_eq_of_inPi {N M d : ℕ} (a : Fin M → ℕ) {p q : Fin (N + M) → ℕ} (hp : InPi d p)
    (hq : InPi d q) : kappa d a q = kappa d a p := by
  obtain ⟨τ, rfl⟩ := exists_perm_of_inPi hp hq
  exact kappa_comp_perm d a p τ

end ScenarioApproach.EmpiricalCosts


namespace ScenarioApproach.EmpiricalCosts

open MeasureTheory Finset

lemma measurable_append {Δ : Type*} [MeasurableSpace Δ] (N M : ℕ) :
    Measurable (fun p : (Fin N → Δ) × (Fin M → Δ) => (Fin.append p.1 p.2 : Fin (N + M) → Δ)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd

lemma measurePreserving_append {Δ : Type*} [MeasurableSpace Δ] (P : Measure Δ)
    [IsProbabilityMeasure P] (N M : ℕ) :
    MeasurePreserving (fun p : (Fin N → Δ) × (Fin M → Δ) => (Fin.append p.1 p.2 : Fin (N + M) → Δ))
      ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin M => P))
      (Measure.pi fun _ : Fin (N + M) => P) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin N ⊕ Fin M => Δ)
    (fun _ => P)
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin (N + M) => Δ)
    (fun _ => P) finSumFinEquiv
  have h3 := h2.comp h1
  convert h3 using 1
  funext p
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Function.comp_apply]
    rw [show (Fin.castAdd M i) = finSumFinEquiv (Sum.inl i) by simp]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp [MeasurableEquiv.sumPiEquivProdPi]
  · simp only [Fin.append_right, Function.comp_apply]
    rw [show (Fin.natAdd N j) = finSumFinEquiv (Sum.inr j) by simp]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp [MeasurableEquiv.sumPiEquivProdPi]

lemma cntGe_eq_sum {m : ℕ} (c : Fin m → ℝ) (x : ℝ) :
    cntGe c x = ∑ i, if x ≤ c i then 1 else 0 := by
  unfold cntGe; rw [card_filter]

lemma measurable_kthLargest (m k : ℕ) : Measurable (fun c : Fin m → ℝ => kthLargest c k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · apply measurable_of_Iio
    intro x
    have : (fun c : Fin m → ℝ => kthLargest c k) ⁻¹' Set.Iio x = {c | cntGe c x < k} := by
      ext c; simp [kthLargest_lt_iff c hk.1 hk.2]
    rw [this]
    have hm : Measurable (fun c : Fin m → ℝ => cntGe c x) := by
      simp_rw [cntGe_eq_sum]
      apply Finset.measurable_sum
      intro i _
      exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
        measurable_const measurable_const
    exact hm (MeasurableSet.of_discrete (s := Set.Iio k))
  · have : (fun c : Fin m → ℝ => kthLargest c k) = fun _ => 0 := by
      funext c; simp [kthLargest, hk]
    rw [this]; exact measurable_const

lemma cntGt_add {N M : ℕ} (c : Fin (N + M) → ℝ) (x : ℝ) :
    cntGt c x = cntGt (fun i => c (Fin.castAdd M i)) x + cntGt (fun j => c (Fin.natAdd N j)) x := by
  unfold cntGt
  simp only [card_filter]
  exact Fin.sum_univ_add _

lemma cntGe_add {N M : ℕ} (c : Fin (N + M) → ℝ) (x : ℝ) :
    cntGe c x = cntGe (fun i => c (Fin.castAdd M i)) x + cntGe (fun j => c (Fin.natAdd N j)) x := by
  unfold cntGe
  simp only [card_filter]
  exact Fin.sum_univ_add _

lemma kthLargest_le_worstCost {n m : ℕ} {Δ : Type*} (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (ω : Fin m → Δ) (ν : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    kthLargest (fun i => ℓ ν (ω i)) k ≤ worstCost ℓ ω ν := by
  have h := (kthLargest_spec (fun i => ℓ ν (ω i)) hk1 hkm).2
  have : (univ.filter fun i => kthLargest (fun i => ℓ ν (ω i)) k ≤ ℓ ν (ω i)).Nonempty := by
    rw [← card_pos]; exact lt_of_lt_of_le hk1 h
  obtain ⟨i, hi⟩ := this
  simp only [mem_filter, mem_univ, true_and] at hi
  exact hi.trans (le_worstCost ℓ ω ν i)

end ScenarioApproach.EmpiricalCosts


namespace ScenarioApproach.EmpiricalCosts

open MeasureTheory Finset

section
variable {n N : ℕ} {Δ : Type*} [MeasurableSpace Δ] {P : Measure Δ} [IsProbabilityMeasure P]
  {ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ}

/-- the cost vector of a decision on a sample -/
def costs {m : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ) (ω : Fin m → Δ)
    (ν : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ := fun i => ℓ ν (ω i)

lemma measurable_costs {m : ℕ} (hmeas : Measurable (Function.uncurry ℓ))
    {νstar : (Fin m → Δ) → EuclideanSpace ℝ (Fin n)} (hν : Measurable νstar) :
    Measurable (fun ω => costs ℓ ω (νstar ω)) := by
  apply measurable_pi_lambda
  intro i
  exact hmeas.comp (hν.prodMk (measurable_pi_apply i))

lemma measurable_kth_costs {m : ℕ} (hmeas : Measurable (Function.uncurry ℓ))
    {νstar : (Fin m → Δ) → EuclideanSpace ℝ (Fin n)} (hν : Measurable νstar) (k : ℕ) :
    Measurable (fun ω => kthLargest (costs ℓ ω (νstar ω)) k) :=
  (measurable_kthLargest m k).comp (measurable_costs hmeas hν)

/-- no atom of the cost of the solution at its empirical costs (from nondegeneracy at `N+1`) -/
lemma ae_noAtom
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (hmeas : Measurable (Function.uncurry ℓ))
    (hnd : Nondegenerate P ℓ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω, IsSolution ℓ ω (νstar ω)) (hνstar_meas : Measurable νstar)
    (hN : n + 1 ≤ N) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin N => P), ∀ k : ℕ, n + 1 ≤ k → k ≤ N →
      P {δ | ℓ (νstar ω) δ = kthLargest (costs ℓ ω (νstar ω)) k} = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hnd' := hnd (N + 1) (by omega)
  have h1 := (measurePreserving_append P N 1).quasiMeasurePreserving.ae hnd'
  have h2 : ∀ᵐ p ∂((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin 1 => P)),
      ∀ k : ℕ, n + 1 ≤ k → k ≤ N →
        ℓ (νstar p.1) (p.2 0) ≠ kthLargest (costs ℓ p.1 (νstar p.1)) k := by
    filter_upwards [h1] with p hp
    obtain ⟨ω, w⟩ := p
    intro k hk1 hk2 heq
    simp only at heq hp
    set ν := νstar ω
    set x : Fin (N + 1) → Δ := Fin.append ω w
    have hxl : x ∘ Fin.castAdd 1 = ω := by funext i; simp [x]
    have hsol : IsSolution ℓ x ν := by
      apply isSolution_of_add ℓ x (Fin.castAdd 1) ν (by rw [hxl]; exact hνstar ω)
      intro i hi
      rw [hxl]
      refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) i hi
      · exact absurd rfl (hi i)
      · have hj0 : j = 0 := Subsingleton.elim _ _
        subst hj0
        simp only [x, Fin.append_right]
        rw [heq]
        exact kthLargest_le_worstCost ℓ ω ν (by omega) hk2
    have hne := hp ν hsol k hk1 (by omega)
    apply hne
    set v := kthLargest (costs ℓ ω ν) k with hv
    have hc1 : (fun i => costs ℓ x ν (Fin.castAdd 1 i)) = costs ℓ ω ν := by
      funext i; simp [costs, x]
    have hc2 : (fun j => costs ℓ x ν (Fin.natAdd N j)) = fun _ : Fin 1 => v := by
      funext j
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      simp [costs, x, heq, v]
    have hgt : cntGt (costs ℓ x ν) v < k := by
      rw [cntGt_add, hc1, hc2]
      have h0 : cntGt (fun _ : Fin 1 => v) v = 0 := by simp [cntGt]
      have := (kthLargest_spec (costs ℓ ω ν) (by omega) hk2).1
      rw [← hv] at this
      omega
    have hge : k + 1 ≤ cntGe (costs ℓ x ν) v := by
      rw [cntGe_add, hc1, hc2]
      have h0 : cntGe (fun _ : Fin 1 => v) v = 1 := by simp [cntGe]
      have := (kthLargest_spec (costs ℓ ω ν) (by omega) hk2).2
      rw [← hv] at this
      omega
    show kthLargest (costs ℓ x ν) k = kthLargest (costs ℓ x ν) (k + 1)
    rw [kthLargest_eq_of _ (by omega) (by omega) hgt (by omega),
      kthLargest_eq_of _ (by omega) (by omega) (by omega) hge]
  have hmeasset : MeasurableSet {p : (Fin N → Δ) × (Fin 1 → Δ) | ∀ k : ℕ, n + 1 ≤ k → k ≤ N →
      ℓ (νstar p.1) (p.2 0) ≠ kthLargest (costs ℓ p.1 (νstar p.1)) k} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    apply MeasurableSet.compl
    apply measurableSet_eq_fun
    · exact hmeas.comp ((hνstar_meas.comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd))
    · exact (measurable_kth_costs hmeas hνstar_meas k).comp measurable_fst
  have h3 := (Measure.ae_prod_iff_ae_ae hmeasset).1 h2
  filter_upwards [h3] with ω hω
  have h4 := (measurePreserving_funUnique P (Fin 1)).symm.quasiMeasurePreserving.ae hω
  intro k hk1 hk2
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h4] with δ hδ
  have := hδ k hk1 hk2
  simpa [MeasurableEquiv.funUnique] using this


/-- `w` lies in the `k`-th gap `(ℓ*_{k+1}, ℓ*_k)` of `v` (below `ℓ*_N` for `k = N`) -/
def inGap {N : ℕ} (v : Fin N → ℝ) (k : ℕ) (w : ℝ) : Prop :=
  (k < N → kthLargest v (k + 1) < w) ∧ w < kthLargest v k

/-- the risk `(P{v < ℓ ν δ}).toReal` -/
noncomputable def rsk (P : Measure Δ) (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (c : ℝ) : ℝ := (P {δ | c < ℓ ν δ}).toReal

lemma rsk_nonneg (ν : EuclideanSpace ℝ (Fin n)) (c : ℝ) : 0 ≤ rsk P ℓ ν c := ENNReal.toReal_nonneg

lemma rsk_le_one (ν : EuclideanSpace ℝ (Fin n)) (c : ℝ) : rsk P ℓ ν c ≤ 1 := by
  unfold rsk
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma rsk_anti (ν : EuclideanSpace ℝ (Fin n)) {c c' : ℝ} (h : c ≤ c') :
    rsk P ℓ ν c' ≤ rsk P ℓ ν c := by
  unfold rsk
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun δ (hδ : c' < ℓ ν δ) => (show c < ℓ ν δ from lt_of_le_of_lt h hδ))

lemma gap_prob (hmeas : Measurable (Function.uncurry ℓ)) (ν : EuclideanSpace ℝ (Fin n))
    (v : Fin N → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hna : P {δ | ℓ ν δ = kthLargest v k} = 0) :
    P {δ | inGap v k (ℓ ν δ)} =
      ENNReal.ofReal ((if k < N then rsk P ℓ ν (kthLargest v (k + 1)) else 1) -
        rsk P ℓ ν (kthLargest v k)) := by
  have hmν : Measurable (ℓ ν) := hmeas.comp (measurable_const.prodMk measurable_id)
  set B' := {δ | kthLargest v k < ℓ ν δ} with hB'
  set B := {δ | kthLargest v k ≤ ℓ ν δ} with hB
  have hB'm : MeasurableSet B' := measurableSet_lt measurable_const hmν
  have hBm : MeasurableSet B := measurableSet_le measurable_const hmν
  have hBB' : B =ᵐ[P] B' := by
    have hsub : B' ⊆ B := fun δ (h : kthLargest v k < ℓ ν δ) => (show kthLargest v k ≤ ℓ ν δ from h.le)
    refine (ae_eq_of_subset_of_measure_ge hsub ?_ hB'm.nullMeasurableSet (measure_ne_top _ _)).symm
    calc P B ≤ P (B' ∪ {δ | ℓ ν δ = kthLargest v k}) := by
          apply measure_mono
          intro δ (hδ : kthLargest v k ≤ ℓ ν δ)
          rcases hδ.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr h.symm
      _ ≤ P B' + P {δ | ℓ ν δ = kthLargest v k} := measure_union_le _ _
      _ = P B' := by rw [hna, add_zero]
  have hPB : P B = P B' := measure_congr hBB'
  split_ifs with hk
  · set A := {δ | kthLargest v (k + 1) < ℓ ν δ} with hA
    have hAm : MeasurableSet A := measurableSet_lt measurable_const hmν
    have hBA : B' ⊆ A := by
      intro δ (h : kthLargest v k < ℓ ν δ)
      exact (show kthLargest v (k + 1) < ℓ ν δ from
        lt_of_le_of_lt (kthLargest_succ_le v hk1 (by omega)) h)
    have hset : {δ | inGap v k (ℓ ν δ)} = A \ B := by
      ext δ
      simp only [inGap, Set.mem_ofPred_eq, Set.mem_sdiff, hA, hB, not_le]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1 hk, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun _ => h1, h2⟩
    rw [hset, measure_congr ((ae_eq_refl A).diff hBB'),
      measure_sdiff hBA hB'm.nullMeasurableSet (measure_ne_top _ _)]
    unfold rsk
    rw [← ENNReal.toReal_sub_of_le (measure_mono hBA) (measure_ne_top _ _),
      ENNReal.ofReal_toReal (by finiteness)]
  · have hset : {δ | inGap v k (ℓ ν δ)} = Bᶜ := by
      ext δ
      simp only [inGap, Set.mem_ofPred_eq, Set.mem_compl_iff, hB, not_le]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · intro h; exact ⟨fun h' => absurd h' hk, h⟩
    rw [hset, prob_compl_eq_one_sub hBm, hPB]
    unfold rsk
    rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.ofReal_toReal (by finiteness)]

/-- gap vector of a risk sequence: `R_{k+1} - R_k` for `d ≤ k < N`, and `1 - R_N` -/
noncomputable def gapVec (d N : ℕ) (R : ℕ → ℝ) (j : Fin (N - d + 1)) : ℝ :=
  (if d + (j : ℕ) < N then R (d + j + 1) else 1) - R (d + j)

/-- risks of the empirical costs of the solution -/
noncomputable def Rv (P : Measure Δ) (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)) (ω : Fin N → Δ) (k : ℕ) : ℝ :=
  rsk P ℓ (νstar ω) (kthLargest (costs ℓ ω (νstar ω)) k)

lemma measurable_Rv (hmeas : Measurable (Function.uncurry ℓ))
    {νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)} (hνm : Measurable νstar) (k : ℕ) :
    Measurable (fun ω => Rv P ℓ νstar ω k) := by
  have hS : MeasurableSet {p : (Fin N → Δ) × Δ |
      kthLargest (costs ℓ p.1 (νstar p.1)) k < ℓ (νstar p.1) p.2} :=
    measurableSet_lt ((measurable_kth_costs hmeas hνm k).comp measurable_fst)
      (hmeas.comp ((hνm.comp measurable_fst).prodMk measurable_snd))
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

lemma measurable_gapVec (hmeas : Measurable (Function.uncurry ℓ))
    {νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)} (hνm : Measurable νstar) (d : ℕ) :
    Measurable (fun ω => gapVec d N (Rv P ℓ νstar ω)) := by
  apply measurable_pi_lambda
  intro j
  unfold gapVec
  split_ifs
  · exact (measurable_Rv hmeas hνm _).sub (measurable_Rv hmeas hνm _)
  · exact measurable_const.sub (measurable_Rv hmeas hνm _)

lemma Rv_mono {νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)} (ω : Fin N → Δ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N) : Rv P ℓ νstar ω k ≤ Rv P ℓ νstar ω (k + 1) :=
  rsk_anti _ (kthLargest_succ_le _ hk1 hkN)

lemma gapVec_mem {νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)} (ω : Fin N → Δ) {d : ℕ}
    (hd : 1 ≤ d) (j : Fin (N - d + 1)) :
    0 ≤ gapVec d N (Rv P ℓ νstar ω) j ∧ gapVec d N (Rv P ℓ νstar ω) j ≤ 1 := by
  unfold gapVec
  have h0 := rsk_nonneg (P := P) (ℓ := ℓ) (νstar ω) (kthLargest (costs ℓ ω (νstar ω)) (d + j))
  split_ifs with h
  · have := Rv_mono (P := P) (ℓ := ℓ) (νstar := νstar) ω (k := d + j) (by omega) (by omega)
    have h1 := rsk_le_one (P := P) (ℓ := ℓ) (νstar ω)
      (kthLargest (costs ℓ ω (νstar ω)) (d + j + 1))
    unfold Rv at this ⊢
    constructor <;> linarith
  · have h1 := rsk_le_one (P := P) (ℓ := ℓ) (νstar ω) (kthLargest (costs ℓ ω (νstar ω)) (d + j))
    unfold Rv
    constructor <;> linarith

/-- the original part of a combined sample -/
def orig {N M : ℕ} (y : Fin (N + M) → Δ) : Fin N → Δ := fun i => y (Fin.castAdd M i)

lemma measurable_orig {N M : ℕ} : Measurable (orig : (Fin (N + M) → Δ) → (Fin N → Δ)) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply _

/-- the event that the new sample `j` falls into gap `d + a j` of the empirical costs of the
solution of the first `N` scenarios -/
def gapEvent (d : ℕ) (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)) {M : ℕ} (a : Fin M → ℕ) :
    Set (Fin (N + M) → Δ) :=
  {y | ∀ j, inGap (costs ℓ (orig y) (νstar (orig y))) (d + a j)
    (ℓ (νstar (orig y)) (y (Fin.natAdd N j)))}

lemma measurableSet_gapEvent (hmeas : Measurable (Function.uncurry ℓ))
    {νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n)} (hνm : Measurable νstar) (d : ℕ)
    {M : ℕ} (a : Fin M → ℕ) : MeasurableSet (gapEvent d ℓ νstar a) := by
  unfold gapEvent inGap
  simp only [Set.ofPred_forall, Set.setOf_and]
  refine MeasurableSet.iInter fun j => ?_
  have hk : ∀ k, Measurable fun y : Fin (N + M) → Δ =>
      kthLargest (costs ℓ (orig y) (νstar (orig y))) k :=
    fun k => (measurable_kth_costs hmeas hνm k).comp measurable_orig
  have hw : Measurable fun y : Fin (N + M) → Δ => ℓ (νstar (orig y)) (y (Fin.natAdd N j)) :=
    hmeas.comp ((hνm.comp measurable_orig).prodMk (measurable_pi_apply _))
  refine MeasurableSet.inter ?_ (measurableSet_lt hw (hk _))
  exact MeasurableSet.iInter fun _ => measurableSet_lt (hk _) hw

lemma moment_eq_gapEvent
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (hmeas : Measurable (Function.uncurry ℓ))
    (hnd : Nondegenerate P ℓ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω, IsSolution ℓ ω (νstar ω)) (hνstar_meas : Measurable νstar)
    (hN : n + 1 ≤ N) {M : ℕ} (a : Fin M → Fin (N - (n + 1) + 1)) :
    ENNReal.ofReal (∫ ω, ∏ j, gapVec (n + 1) N (Rv P ℓ νstar ω) (a j)
        ∂(Measure.pi fun _ : Fin N => P)) =
      Measure.pi (fun _ : Fin (N + M) => P) (gapEvent (n + 1) ℓ νstar fun j => (a j : ℕ)) := by
  set μN := Measure.pi fun _ : Fin N => P
  set E := gapEvent (n + 1) ℓ νstar fun j => (a j : ℕ)
  have hEm : MeasurableSet E := measurableSet_gapEvent hmeas hνstar_meas _ _
  have hmp := measurePreserving_append P N M
  rw [← hmp.measure_preimage hEm.nullMeasurableSet,
    Measure.prod_apply (hEm.preimage hmp.measurable)]
  have hGm := measurable_gapVec (P := P) hmeas hνstar_meas (n + 1)
  have hfm : Measurable fun ω => ∏ j, gapVec (n + 1) N (Rv P ℓ νstar ω) (a j) :=
    Finset.measurable_prod _ fun j _ => (measurable_pi_apply (a j)).comp hGm
  have hbd : ∀ ω, 0 ≤ ∏ j, gapVec (n + 1) N (Rv P ℓ νstar ω) (a j) ∧
      ∏ j, gapVec (n + 1) N (Rv P ℓ νstar ω) (a j) ≤ 1 := by
    intro ω
    exact ⟨Finset.prod_nonneg fun j _ => (gapVec_mem ω (by omega) (a j)).1,
      Finset.prod_le_one (fun j _ => (gapVec_mem ω (by omega) (a j)).1)
        fun j _ => (gapVec_mem ω (by omega) (a j)).2⟩
  rw [ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr_ae
    filter_upwards [ae_noAtom (P := P) hexu hmeas hnd νstar hνstar hνstar_meas hN] with ω hω
    have hslice : Prod.mk ω ⁻¹' ((fun p : (Fin N → Δ) × (Fin M → Δ) =>
        (Fin.append p.1 p.2 : Fin (N + M) → Δ)) ⁻¹' E) =
        Set.univ.pi fun j => {δ | inGap (costs ℓ ω (νstar ω)) (n + 1 + a j) (ℓ (νstar ω) δ)} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, E, gapEvent]
      have ho : orig (Fin.append ω w : Fin (N + M) → Δ) = ω := by
        funext i; simp [orig]
      simp [ho]
    rw [hslice, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg
      (fun j _ => (gapVec_mem ω (by omega) (a j)).1)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [gap_prob hmeas (νstar ω) (costs ℓ ω (νstar ω)) (by omega) (by omega)
      (hω _ (by omega) (by omega))]
    simp only [gapVec, Rv]
  · exact Integrable.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hbd ω])
  · exact Filter.Eventually.of_forall fun ω => (hbd ω).1

end

end ScenarioApproach.EmpiricalCosts


namespace ScenarioApproach.EmpiricalCosts

open MeasureTheory Finset

section
variable {n N : ℕ} {Δ : Type*} [MeasurableSpace Δ] {P : Measure Δ} [IsProbabilityMeasure P]
  {ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ}

lemma exists_of_cntGt_pos {m : ℕ} (c : Fin m → ℝ) (x : ℝ) (h : 0 < cntGt c x) :
    ∃ i, x < c i := by
  unfold cntGt at h
  obtain ⟨i, hi⟩ := card_pos.1 h
  exact ⟨i, by simpa using hi⟩

lemma mem_gapEvent_iff
    (hconv : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ ν δ)
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω, IsSolution ℓ ω (νstar ω)) (hN : n + 1 ≤ N) {M : ℕ} (a : Fin M → ℕ)
    (ha : ∀ j, n + 1 + a j ≤ N) (y : Fin (N + M) → Δ) (ν1 : EuclideanSpace ℝ (Fin n))
    (hsol : IsSolution ℓ y ν1) (hpi : InPi (n + 1) (rk (n + 1) (costs ℓ y ν1))) :
    y ∈ gapEvent (n + 1) ℓ νstar a ↔ Pat (n + 1) a (costs ℓ y ν1) := by
  have : NeZero N := ⟨by omega⟩
  set c := costs ℓ y ν1 with hc
  constructor
  · intro hE
    set ν0 := νstar (orig y) with hν0
    have hsol0 : IsSolution ℓ y ν0 := by
      apply isSolution_of_add ℓ y (Fin.castAdd M) ν0 (hνstar (orig y))
      intro i hi
      refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) i hi
      · exact absurd rfl (hi i)
      · have h1 := (hE j).2
        have h2 := kthLargest_le_worstCost ℓ (orig y) ν0 (k := n + 1 + a j) (by omega) (ha j)
        exact (h1.trans_le h2).le
    have hν : ν0 = ν1 := solution_unique ℓ hexu (by omega) y hsol0 hsol
    intro j
    have hE' := hE j
    rw [← hν0, hν] at hE'
    obtain ⟨h1, h2⟩ := hE'
    change cntGt (costs ℓ (orig y) ν1) (ℓ ν1 (y (Fin.natAdd N j))) = n + 1 + a j
    have hlow := (lt_kthLargest_iff _ (by omega) (ha j) _).1 h2
    apply le_antisymm _ hlow
    rcases (ha j).lt_or_eq with hk | hk
    · have := (kthLargest_lt_iff _ (by omega) (by omega) _).1 (h1 hk)
      have := cntGt_le_cntGe (costs ℓ (orig y) ν1) (ℓ ν1 (y (Fin.natAdd N j)))
      omega
    · rw [hk]
      unfold cntGt
      calc _ ≤ (univ : Finset (Fin N)).card := card_le_card (filter_subset _ _)
        _ = N := by simp
  · intro hP
    have hrk : ∀ j, 1 ≤ rk (n + 1) c (Fin.natAdd N j) := by
      intro j
      have h1 := hP j
      have h2 := cntGt_add c (c (Fin.natAdd N j))
      simp only [rk]
      omega
    have hsolω : IsSolution ℓ (orig y) ν1 := by
      apply isSolution_of_remove ℓ hconv y (Fin.castAdd M) ν1 hsol
      intro i hi
      refine Fin.addCases (fun i hi => ⟨i, rfl⟩) (fun j hj => ?_) i hi
      exfalso
      have h1 := hP j
      obtain ⟨i', hi'⟩ := exists_of_cntGt_pos _ _ (show 0 < _ by rw [h1]; omega)
      have := le_worstCost ℓ y ν1 (Fin.castAdd M i')
      simp only [c, costs] at hi'
      linarith
    have hν : νstar (orig y) = ν1 :=
      solution_unique ℓ hexu (by omega) (orig y) (hνstar (orig y)) hsolω
    intro j
    show inGap (costs ℓ (orig y) (νstar (orig y))) (n + 1 + a j)
      (ℓ (νstar (orig y)) (y (Fin.natAdd N j)))
    rw [hν]
    have hPj : cntGt (costs ℓ (orig y) ν1) (ℓ ν1 (y (Fin.natAdd N j))) = n + 1 + a j := hP j
    refine ⟨fun hk => ?_, (lt_kthLargest_iff _ (by omega) (ha j) _).2 (by rw [hPj])⟩
    rw [kthLargest_lt_iff _ (by omega) (by omega)]
    have hsub : cntGe (costs ℓ (orig y) ν1) (ℓ ν1 (y (Fin.natAdd N j))) ≤
        cntGt (costs ℓ (orig y) ν1) (ℓ ν1 (y (Fin.natAdd N j))) := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi.lt_or_eq with h | h
      · exact h
      · exfalso
        have := noTie_of_inPi c hpi (hrk j) (j := Fin.castAdd M i) (by simp [c, costs, orig] at h ⊢; exact h.symm)
        have := congrArg Fin.val this
        simp at this
        omega
    omega

/-- relabeling the sample preserves the product measure -/
lemma measurePreserving_comp_perm {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    MeasurePreserving (fun y : Fin L → Δ => y ∘ σ) (Measure.pi fun _ : Fin L => P)
      (Measure.pi fun _ : Fin L => P) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin L => Δ) (fun _ => P) σ.symm
  convert h using 1
  funext y i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

lemma measure_gapEvent_mul_factorial
    (hconv : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ ν δ)
    (hmeas : Measurable (Function.uncurry ℓ))
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (hnd : Nondegenerate P ℓ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω, IsSolution ℓ ω (νstar ω)) (hνstar_meas : Measurable νstar)
    (hN : n + 1 ≤ N) {M : ℕ} (a : Fin M → ℕ) (ha : ∀ j, n + 1 + a j ≤ N)
    {p : Fin (N + M) → ℕ} (hp : InPi (n + 1) p) :
    Measure.pi (fun _ : Fin (N + M) => P) (gapEvent (n + 1) ℓ νstar a) *
      ((N + M).factorial : ENNReal) = kappa (n + 1) a p := by
  classical
  set μ := Measure.pi fun _ : Fin (N + M) => P
  set E := gapEvent (n + 1) ℓ νstar a
  have hE : MeasurableSet E := measurableSet_gapEvent hmeas hνstar_meas _ a
  have hσ : ∀ σ : Equiv.Perm (Fin (N + M)), μ {y | y ∘ σ ∈ E} = μ E := fun σ =>
    (measurePreserving_comp_perm σ).measure_preimage hE.nullMeasurableSet
  have hσm : ∀ σ : Equiv.Perm (Fin (N + M)), MeasurableSet {y : Fin (N + M) → Δ | y ∘ σ ∈ E} :=
    fun σ => hE.preimage (measurePreserving_comp_perm (P := P) σ).measurable
  calc μ E * ((N + M).factorial : ENNReal)
      = ∑ σ : Equiv.Perm (Fin (N + M)), μ {y | y ∘ σ ∈ E} := by
        simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ = ∫⁻ y, ∑ σ : Equiv.Perm (Fin (N + M)), ({y | y ∘ σ ∈ E} : Set _).indicator 1 y ∂μ := by
        rw [lintegral_finset_sum _ fun σ _ => (measurable_one.indicator (hσm σ))]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [lintegral_indicator_one (hσm σ)]
    _ = ∫⁻ _, (kappa (n + 1) a p : ENNReal) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hnd (N + M) (by omega)] with y hy
        obtain ⟨ν1, hsol1⟩ := (hexu (N + M) (by omega) y).exists
        have hstrict := hy ν1 hsol1
        have hpi : InPi (n + 1) (rk (n + 1) (costs ℓ y ν1)) :=
          inPi_of_strict (costs ℓ y ν1) (by omega) (by omega) hstrict
        have hiff : ∀ σ : Equiv.Perm (Fin (N + M)),
            y ∘ σ ∈ E ↔ Pat' (n + 1) a (rk (n + 1) (costs ℓ y ν1) ∘ σ) := by
          intro σ
          have hsolσ : IsSolution ℓ (y ∘ σ) ν1 := (isSolution_comp_perm ℓ y σ ν1).2 hsol1
          have hcσ : costs ℓ (y ∘ σ) ν1 = costs ℓ y ν1 ∘ σ := rfl
          have hpiσ : InPi (n + 1) (rk (n + 1) (costs ℓ (y ∘ σ) ν1)) := by
            rw [hcσ, rk_comp_perm]; exact inPi_comp_perm hpi σ
          rw [mem_gapEvent_iff hconv hexu νstar hνstar hN a ha (y ∘ σ) ν1 hsolσ hpiσ,
            pat_iff_pat', hcσ, rk_comp_perm]
        have hsum : ∑ σ : Equiv.Perm (Fin (N + M)), ({y | y ∘ σ ∈ E} : Set _).indicator 1 y =
            ((univ.filter fun σ : Equiv.Perm (Fin (N + M)) => y ∘ σ ∈ E).card : ENNReal) := by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          rw [Finset.sum_boole]
        rw [hsum, ← kappa_eq_of_inPi a hp hpi]
        unfold kappa
        congr 2
        ext σ
        simp only [mem_filter, mem_univ, true_and]
        exact hiff σ
    _ = kappa (n + 1) a p := by
        rw [lintegral_const, measure_univ, mul_one]

end

end ScenarioApproach.EmpiricalCosts


namespace ScenarioApproach.EmpiricalCosts

open MeasureTheory Finset

lemma exists_inPi {n L : ℕ} {Δ : Type*} [MeasurableSpace Δ] {P : Measure Δ}
    [IsProbabilityMeasure P] {ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ}
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (hnd : Nondegenerate P ℓ) (hL : n + 1 ≤ L) : ∃ p : Fin L → ℕ, InPi (n + 1) p := by
  obtain ⟨y, hy⟩ := (hnd L hL).exists
  obtain ⟨ν1, hsol1⟩ := (hexu L (by omega) y).exists
  exact ⟨_, inPi_of_strict (costs ℓ y ν1) (by omega) hL (hy ν1 hsol1)⟩

theorem gap_moments_universal_aux {n N : ℕ} {Δ Δ' : Type*} [MeasurableSpace Δ] [MeasurableSpace Δ']
    (P : Measure Δ) [IsProbabilityMeasure P] (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (hconv : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ ν δ)
    (hmeas : Measurable (Function.uncurry ℓ))
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (hnd : Nondegenerate P ℓ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω, IsSolution ℓ ω (νstar ω)) (hνstar_meas : Measurable νstar)
    (P' : Measure Δ') [IsProbabilityMeasure P'] (ℓ' : EuclideanSpace ℝ (Fin n) → Δ' → ℝ)
    (hconv' : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ' ν δ)
    (hmeas' : Measurable (Function.uncurry ℓ'))
    (hexu' : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ', ∃! ν, IsSolution ℓ' ω ν)
    (hnd' : Nondegenerate P' ℓ')
    (νstar' : (Fin N → Δ') → EuclideanSpace ℝ (Fin n))
    (hνstar' : ∀ ω, IsSolution ℓ' ω (νstar' ω)) (hνstar_meas' : Measurable νstar')
    (hN : n + 1 ≤ N) {M : ℕ} (a : Fin M → Fin (N - (n + 1) + 1)) :
    ∫ ω, ∏ j, gapVec (n + 1) N (Rv P ℓ νstar ω) (a j) ∂(Measure.pi fun _ : Fin N => P) =
      ∫ ω, ∏ j, gapVec (n + 1) N (Rv P' ℓ' νstar' ω) (a j) ∂(Measure.pi fun _ : Fin N => P') := by
  obtain ⟨p, hp⟩ := exists_inPi (P := P) hexu hnd (L := N + M) (by omega)
  have ha : ∀ j, n + 1 + (a j : ℕ) ≤ N := fun j => by have := (a j).isLt; omega
  have h1 := moment_eq_gapEvent (P := P) hexu hmeas hnd νstar hνstar hνstar_meas hN a
  have h2 := moment_eq_gapEvent (P := P') hexu' hmeas' hnd' νstar' hνstar' hνstar_meas' hN a
  have e1 := measure_gapEvent_mul_factorial (P := P) hconv hmeas hexu hnd νstar hνstar
    hνstar_meas hN _ ha hp
  have e2 := measure_gapEvent_mul_factorial (P := P') hconv' hmeas' hexu' hnd' νstar' hνstar'
    hνstar_meas' hN _ ha hp
  rw [← h1] at e1
  rw [← h2] at e2
  have hf : ((N + M).factorial : ENNReal) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf' : ((N + M).factorial : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have := (ENNReal.mul_left_inj hf hf').1 (e1.trans e2.symm)
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ ?_).1 this
  · exact integral_nonneg fun ω => Finset.prod_nonneg fun j _ => (gapVec_mem ω (by omega) (a j)).1
  · exact integral_nonneg fun ω => Finset.prod_nonneg fun j _ => (gapVec_mem ω (by omega) (a j)).1

end ScenarioApproach.EmpiricalCosts


open ScenarioApproach.EmpiricalCosts in
theorem solution {n N : ℕ} {Δ Δ' : Type*} [MeasurableSpace Δ] [MeasurableSpace Δ']
    (P : MeasureTheory.Measure Δ) [MeasureTheory.IsProbabilityMeasure P]
    (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (hconv : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ ν δ)
    (hmeas : Measurable (Function.uncurry ℓ))
    (hexu : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ, ∃! ν, IsSolution ℓ ω ν)
    (hnd : Nondegenerate P ℓ)
    (νstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω, IsSolution ℓ ω (νstar ω)) (hνstar_meas : Measurable νstar)
    (P' : MeasureTheory.Measure Δ') [MeasureTheory.IsProbabilityMeasure P']
    (ℓ' : EuclideanSpace ℝ (Fin n) → Δ' → ℝ)
    (hconv' : ∀ δ, ConvexOn ℝ Set.univ fun ν => ℓ' ν δ)
    (hmeas' : Measurable (Function.uncurry ℓ'))
    (hexu' : ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Δ', ∃! ν, IsSolution ℓ' ω ν)
    (hnd' : Nondegenerate P' ℓ')
    (νstar' : (Fin N → Δ') → EuclideanSpace ℝ (Fin n))
    (hνstar' : ∀ ω, IsSolution ℓ' ω (νstar' ω)) (hνstar_meas' : Measurable νstar')
    (hN : n + 1 ≤ N) {M : ℕ} (a : Fin M → Fin (N - (n + 1) + 1)) :
    ∫ ω, ∏ j, ((if n + 1 + (a j : ℕ) < N then empiricalRisk P ℓ ω (νstar ω) (n + 1 + a j + 1)
          else 1) - empiricalRisk P ℓ ω (νstar ω) (n + 1 + a j))
        ∂(MeasureTheory.Measure.pi fun _ : Fin N => P) =
      ∫ ω, ∏ j, ((if n + 1 + (a j : ℕ) < N then empiricalRisk P' ℓ' ω (νstar' ω) (n + 1 + a j + 1)
          else 1) - empiricalRisk P' ℓ' ω (νstar' ω) (n + 1 + a j))
        ∂(MeasureTheory.Measure.pi fun _ : Fin N => P') :=
  gap_moments_universal_aux P ℓ hconv hmeas hexu hnd νstar hνstar hνstar_meas
    P' ℓ' hconv' hmeas' hexu' hnd' νstar' hνstar' hνstar_meas' hN a
