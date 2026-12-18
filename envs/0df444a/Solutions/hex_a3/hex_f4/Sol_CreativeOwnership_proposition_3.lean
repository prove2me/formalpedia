-- Prove2me | solution 1 for CreativeOwnership.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:55:26.886541+00:00
-- url     : https://prove2.me/submissions/ce5efcbb-0cfa-4244-9dda-95396f5ead89

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

open CreativeOwnership

theorem perm_mem_iff {E : Type*} (g : Generator E) (C : Set E) (x : E) :
    x ∈ permissibleSet g C ↔ x ∈ g C ∧ ∀ c ∈ C, x ∈ g (C \ {c}) := by
  simp [permissibleSet, cPermissibleSet]

theorem viol_mem_iff {E : Type*} (g : Generator E) (C : Set E) (x : E) :
    x ∈ violationSet g C ↔ x ∈ g C ∧ ∃ c ∈ C, x ∉ g (C \ {c}) := by
  simp only [violationSet, cViolationSet, cPermissibleSet, Set.mem_iUnion, Set.mem_diff,
    exists_prop]
  constructor
  · rintro ⟨c, hc, h1, h2⟩; exact ⟨h1, c, hc, h2⟩
  · rintro ⟨h1, c, hc, h2⟩; exact ⟨c, hc, h1, h2⟩

theorem perm_incl {E : Type*} (g : Generator E) (C : Set E) (c : E) (hc : c ∉ C) :
    permissibleSet g C ⊆ permissibleSet g (C ∪ {c}) := by
  intro x hx
  rw [perm_mem_iff] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  refine ⟨g.monotone Set.subset_union_left h1, fun c' hc' => ?_⟩
  rcases hc' with hc' | hc'
  · have hsub : C \ {c'} ⊆ (C ∪ {c}) \ {c'} := fun y hy => ⟨Or.inl hy.1, hy.2⟩
    exact g.monotone hsub (h2 c' hc')
  · rw [Set.mem_singleton_iff] at hc'
    subst hc'
    have : (C ∪ {c'}) \ {c'} = C := by
      ext y; simp only [Set.mem_diff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · intro h; exact ⟨Or.inl h, fun e => hc (e ▸ h)⟩
    rw [this]; exact h1

theorem absorb {E : Type*} (g : Generator E) (T : Set E) (c : E) (hc : c ∈ g T) :
    g (T ∪ {c}) = g T := by
  apply le_antisymm
  · have : T ∪ {c} ⊆ g T := Set.union_subset (g.le_closure T)
      (Set.singleton_subset_iff.2 hc)
    have := g.monotone this
    rwa [g.idempotent] at this
  · exact g.monotone Set.subset_union_left

theorem part1 {E : Type*} (g : Generator E) (C : Set E) (c : E) (hc : c ∉ C) :
      ((c ∈ permissibleSet g C ∨ c ∈ violationSet g C ∨ c ∉ g C) ∧
        ¬ (c ∈ permissibleSet g C ∧ c ∈ violationSet g C) ∧
        ¬ (c ∈ permissibleSet g C ∧ c ∉ g C) ∧
        ¬ (c ∈ violationSet g C ∧ c ∉ g C)) ∧
      (c ∈ permissibleSet g C → permissibleSet g C = permissibleSet g (C ∪ {c})) ∧
      (c ∈ violationSet g C → permissibleSet g C ⊂ permissibleSet g (C ∪ {c})) ∧
      (c ∉ g C → permissibleSet g C ⊆ permissibleSet g (C ∪ {c})) := by
  have hdiff : ∀ c' ∈ C, (C ∪ {c}) \ {c'} = (C \ {c'}) ∪ {c} := by
    intro c' hc'
    ext y
    simp only [Set.mem_diff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h
    · rintro (⟨h, h'⟩ | h)
      · exact ⟨Or.inl h, h'⟩
      · refine ⟨Or.inr h, fun e => hc ?_⟩
        rw [← h, e]; exact hc'
  have hdel : (C ∪ {c}) \ {c} = C := by
    ext y; simp only [Set.mem_diff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h; exact ⟨Or.inl h, fun e => hc (e ▸ h)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ => perm_incl g C c hc⟩
  · by_cases h1 : c ∈ g C
    · by_cases h2 : ∀ c' ∈ C, c ∈ g (C \ {c'})
      · exact Or.inl ((perm_mem_iff g C c).2 ⟨h1, h2⟩)
      · push_neg at h2
        exact Or.inr (Or.inl ((viol_mem_iff g C c).2 ⟨h1, h2⟩))
    · exact Or.inr (Or.inr h1)
  · rintro ⟨hp, hv⟩
    rw [perm_mem_iff] at hp
    rw [viol_mem_iff] at hv
    obtain ⟨c', hc', hn⟩ := hv.2
    exact hn (hp.2 c' hc')
  · rintro ⟨hp, hn⟩
    exact hn ((perm_mem_iff g C c).1 hp).1
  · rintro ⟨hv, hn⟩
    exact hn ((viol_mem_iff g C c).1 hv).1
  · intro hp
    rw [perm_mem_iff] at hp
    apply le_antisymm (perm_incl g C c hc)
    intro x hx
    rw [perm_mem_iff] at hx ⊢
    refine ⟨?_, fun c' hc' => ?_⟩
    · have := hx.2 c (Or.inr rfl)
      rwa [hdel] at this
    · have := hx.2 c' (Or.inl hc')
      rwa [hdiff c' hc', absorb g _ c (hp.2 c' hc')] at this
  · intro hv
    refine (Set.ssubset_iff_of_subset (perm_incl g C c hc)).2 ⟨c, ?_, ?_⟩
    · rw [perm_mem_iff]
      refine ⟨g.le_closure _ (Or.inr rfl), fun c' hc' => ?_⟩
      rcases hc' with hc' | hc'
      · rw [hdiff c' hc']; exact g.le_closure _ (Or.inr rfl)
      · rw [Set.mem_singleton_iff] at hc'
        subst hc'
        rw [hdel]; exact ((viol_mem_iff g C _).1 hv).1
    · intro hp
      rw [perm_mem_iff] at hp
      rw [viol_mem_iff] at hv
      obtain ⟨c', hc', hn⟩ := hv.2
      exact hn (hp.2 c' hc')

theorem solution (d : ℕ) :
    (∀ (g : Generator (Creation d)) (C : Set (Creation d)) (c : Creation d), c ∉ C →
      ((c ∈ permissibleSet g C ∨ c ∈ violationSet g C ∨ c ∉ g C) ∧
        ¬ (c ∈ permissibleSet g C ∧ c ∈ violationSet g C) ∧
        ¬ (c ∈ permissibleSet g C ∧ c ∉ g C) ∧
        ¬ (c ∈ violationSet g C ∧ c ∉ g C)) ∧
      (c ∈ permissibleSet g C → permissibleSet g C = permissibleSet g (C ∪ {c})) ∧
      (c ∈ violationSet g C → permissibleSet g C ⊂ permissibleSet g (C ∪ {c})) ∧
      (c ∉ g C → permissibleSet g C ⊆ permissibleSet g (C ∪ {c}))) ∧
    (1 ≤ d →
      (∃ (C : Set (Creation d)) (c : Creation d), c ∉ C ∧ c ∉ gConv (Creation d) C ∧
        permissibleSet (gConv (Creation d)) C = permissibleSet (gConv (Creation d)) (C ∪ {c})) ∧
      (∃ (C : Set (Creation d)) (c : Creation d), c ∉ C ∧ c ∉ gConv (Creation d) C ∧
        permissibleSet (gConv (Creation d)) C ⊂ permissibleSet (gConv (Creation d)) (C ∪ {c}))) := by
  refine ⟨fun g C c hc => part1 g C c hc, fun hd => ⟨?_, ?_⟩⟩
  · refine ⟨∅, 0, Set.notMem_empty _, ?_, ?_⟩
    · show (0 : Creation d) ∉ convexHull ℝ (∅ : Set (Creation d))
      simp
    · have h0 : gConv (Creation d) ∅ = ∅ := by
        show convexHull ℝ (∅ : Set (Creation d)) = ∅
        simp
      have e1 : permissibleSet (gConv (Creation d)) ∅ = ∅ := by
        apply Set.eq_empty_of_subset_empty
        intro x hx
        rw [← h0]; exact ((perm_mem_iff _ _ x).1 hx).1
      have e2 : permissibleSet (gConv (Creation d)) (∅ ∪ {0}) = ∅ := by
        apply Set.eq_empty_of_subset_empty
        intro x hx
        have := ((perm_mem_iff _ _ x).1 hx).2 0 (Or.inr rfl)
        have e : ((∅ : Set (Creation d)) ∪ {0}) \ {0} = ∅ := by simp
        rw [e, h0] at this
        exact this
      rw [e1, e2]
  · let i : Fin d := ⟨0, hd⟩
    let v : Creation d := EuclideanSpace.single i 1
    have hv0 : v ≠ 0 := by
      intro h
      have := congrArg (fun w : Creation d => w i) h
      simp [v] at this
    have hv2 : (2 : ℝ) • v ≠ v := by
      intro h
      have := congrArg (fun w : Creation d => w i) h
      simp [v] at this
    have hv20 : (2 : ℝ) • v ≠ 0 := by
      intro h
      have := congrArg (fun w : Creation d => w i) h
      simp [v] at this
    have hmem : ∀ (T : Set (Creation d)) x, x ∈ T → x ∈ gConv (Creation d) T :=
      fun T x hx => (gConv (Creation d)).le_closure T hx
    refine ⟨{0, v}, (2 : ℝ) • v, ?_, ?_, ?_⟩
    · rintro (h | h)
      · exact hv20 h
      · exact hv2 h
    · show (2 : ℝ) • v ∉ convexHull ℝ ({0, v} : Set (Creation d))
      rw [convexHull_pair]
      rintro ⟨a, b, ha, hb, hab, h⟩
      have := congrArg (fun w : Creation d => w i) h
      simp [v] at this
      linarith
    · have hc : (2 : ℝ) • v ∉ ({0, v} : Set (Creation d)) := by
        rintro (h | h)
        · exact hv20 h
        · exact hv2 h
      refine (Set.ssubset_iff_of_subset (perm_incl _ _ _ hc)).2 ⟨v, ?_, ?_⟩
      · rw [perm_mem_iff]
        refine ⟨hmem _ _ (Or.inl (Or.inr rfl)), fun c' hc' => ?_⟩
        by_cases h1 : c' = v
        · rw [h1]
          have hseg : v ∈ segment ℝ (0 : Creation d) ((2 : ℝ) • v) :=
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
              rw [smul_zero, zero_add, smul_smul]; norm_num⟩
          have hsub : ({0, (2 : ℝ) • v} : Set (Creation d)) ⊆
              ({0, v} ∪ {(2 : ℝ) • v}) \ {v} := by
            intro y hy
            rcases hy with rfl | rfl
            · exact ⟨Or.inl (Or.inl rfl), fun e => hv0 (Set.mem_singleton_iff.1 e).symm⟩
            · exact ⟨Or.inr rfl, fun e => hv2 (Set.mem_singleton_iff.1 e)⟩
          have : v ∈ convexHull ℝ ({0, (2 : ℝ) • v} : Set (Creation d)) := by
            rw [convexHull_pair]; exact hseg
          exact (convexHull_mono hsub) this
        · apply hmem
          exact ⟨Or.inl (Or.inr rfl), fun e => h1 (Set.mem_singleton_iff.1 e).symm⟩
      · intro hp
        have := ((perm_mem_iff _ _ v).1 hp).2 v (Or.inr rfl)
        have e : ({0, v} : Set (Creation d)) \ {v} = {0} := by
          ext y
          simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact h
            · exact absurd h h'
          · intro h; exact ⟨Or.inl h, fun e => hv0 (h ▸ e).symm⟩
        rw [e] at this
        change v ∈ convexHull ℝ ({0} : Set (Creation d)) at this
        rw [convexHull_singleton] at this
        exact hv0 this
