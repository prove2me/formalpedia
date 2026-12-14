-- Prove2me | solution 1 for DCPSim.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:37:33.291651+00:00
-- url     : https://prove2.me/submissions/a3743c6b-37c4-4c9a-9af2-7488c30804cf

import Mathlib
import Definitions.hex_99.hex_7d.Def_DCPSim_Howell

open DCPSim

namespace P2M_8b59e0e5

variable {m d : ℕ}

lemma foldl_coord_eq (H : List ((Fin d → ZMod m) × Fin d)) (j : Fin d)
    (hj : ∀ p ∈ H, p.1 j = 0) (a : Fin d → ZMod m) :
    howellReduce H a j = a j := by
  induction H generalizing a with
  | nil => rfl
  | cons p H ih =>
    have := ih (fun q hq => hj q (List.mem_cons_of_mem _ hq))
      (a - (((a p.2).val / (p.1 p.2).val : ℕ) : ZMod m) • p.1)
    simp only [howellReduce, List.foldl_cons] at this ⊢
    rw [this]
    simp [hj p List.mem_cons_self]

lemma foldl_sub_mem (N : Submodule (ZMod m) (Fin d → ZMod m))
    (H : List ((Fin d → ZMod m) × Fin d))
    (hN : ∀ p ∈ H, p.1 ∈ N) (a : Fin d → ZMod m) :
    howellReduce H a - a ∈ N := by
  induction H generalizing a with
  | nil => simp [howellReduce]
  | cons p H ih =>
    have h1 := ih (fun q hq => hN q (List.mem_cons_of_mem _ hq))
      (a - (((a p.2).val / (p.1 p.2).val : ℕ) : ZMod m) • p.1)
    simp only [howellReduce, List.foldl_cons] at h1 ⊢
    have h2 := N.neg_mem (N.smul_mem (((a p.2).val / (p.1 p.2).val : ℕ) : ZMod m)
      (hN p List.mem_cons_self))
    convert N.add_mem h1 h2 using 1
    abel

lemma key_val [NeZero m] (x π : ZMod m) (hπ : π ≠ 0) :
    (x - ((x.val / π.val : ℕ) : ZMod m) * π).val < π.val := by
  have hπpos : 0 < π.val := by
    rcases Nat.eq_zero_or_pos π.val with h | h
    · exact absurd ((ZMod.val_eq_zero π).1 h) hπ
    · exact h
  have hle : x.val / π.val * π.val ≤ x.val := Nat.div_mul_le_self _ _
  have : x - ((x.val / π.val : ℕ) : ZMod m) * π = ((x.val % π.val : ℕ) : ZMod m) := by
    have e : ((x.val % π.val : ℕ) : ZMod m)
        = ((x.val : ℕ) : ZMod m) - ((x.val / π.val * π.val : ℕ) : ZMod m) := by
      rw [← Nat.cast_sub hle, Nat.mod_eq_sub_div_mul]
    rw [e, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [this, ZMod.val_natCast]
  have h1 : x.val % π.val < π.val := Nat.mod_lt _ hπpos
  have h2 : π.val < m := ZMod.val_lt π
  rw [Nat.mod_eq_of_lt (lt_trans h1 h2)]
  exact h1

lemma foldl_reduced [NeZero m] (H : List ((Fin d → ZMod m) × Fin d))
    (h1 : ∀ p ∈ H, p.1 p.2 ≠ 0 ∧ ∀ j, j < p.2 → p.1 j = 0)
    (h2 : H.Pairwise (fun p p' => p.2 < p'.2)) (a : Fin d → ZMod m) :
    HowellReduced H (howellReduce H a) := by
  induction H generalizing a with
  | nil => simp [HowellReduced]
  | cons p H ih =>
    rw [List.pairwise_cons] at h2
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · have hc := foldl_coord_eq H q.2
        (fun r hr => (h1 r (List.mem_cons_of_mem _ hr)).2 _ (h2.1 r hr))
        (a - (((a q.2).val / (q.1 q.2).val : ℕ) : ZMod m) • q.1)
      simp only [howellReduce, List.foldl_cons] at hc ⊢
      rw [hc]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact key_val _ _ (h1 q List.mem_cons_self).1
    · have := ih (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) h2.2
        (a - (((a p.2).val / (p.1 p.2).val : ℕ) : ZMod m) • p.1) q hq
      simpa [howellReduce, List.foldl_cons] using this

lemma pairwise_eq {α β : Type*} [LinearOrder β] (f : α → β) (H : List α)
    (h : H.Pairwise (fun p p' => f p < f p')) (p q : α) (hp : p ∈ H) (hq : q ∈ H)
    (hpq : f p = f q) : p = q := by
  induction H with
  | nil => simp at hp
  | cons a H ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd hpq (ne_of_lt (h.1 q hq'))
    · exact absurd hpq.symm (ne_of_lt (h.1 p hp'))
    · exact ih h.2 hp' hq'

lemma unique_aux [NeZero m] (N : Submodule (ZMod m) (Fin d → ZMod m))
    (H : List ((Fin d → ZMod m) × Fin d)) (hH : IsHowellNF N H) (b b' : Fin d → ZMod m)
    (hb : HowellReduced H b) (hb' : HowellReduced H b') (hc : b - b' ∈ N) : b = b' := by
  classical
  by_contra hne
  have hex : ∃ j, (b - b') j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (sub_eq_zero.1 (funext h))
  let S := Finset.univ.filter (fun j => (b - b') j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by simpa [S] using hj⟩
  set j := S.min' hS with hjdef
  have hj : (b - b') j ≠ 0 := by
    have := S.min'_mem hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hlt : ∀ j' < j, (b - b') j' = 0 := by
    intro j' hj'
    by_contra h
    have : j' ∈ S := by simpa [S] using h
    exact absurd (S.min'_le j' this) (not_le.2 hj')
  have hspan := (hH.2.2.2.2.2 j (b - b')).1 ⟨hc, hlt⟩
  by_cases hp0 : ∃ p0 ∈ H, p0.2 = j
  · obtain ⟨p0, hp0H, hp0j⟩ := hp0
    have hP : (p0.1 p0.2).val ∣ m := hH.2.2.2.1 p0 hp0H
    let φ := ZMod.castHom hP (ZMod (p0.1 p0.2).val)
    have hQ : ∀ c ∈ Submodule.span (ZMod m) {h | ∃ p ∈ H, j ≤ p.2 ∧ p.1 = h}, φ (c j) = 0 := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hpH, hjp, rfl⟩ := hx
        rcases lt_or_eq_of_le hjp with hlt' | heq
        · rw [(hH.2.1 p hpH).2 j hlt']
          simp
        · have : p = p0 := pairwise_eq (fun p => p.2) H hH.2.2.1 p p0 hpH hp0H
            (by simp [← heq, hp0j])
          subst this
          rw [← hp0j]
          simp only [φ, ZMod.castHom_apply]
          rw [ZMod.cast_eq_val]
          exact ZMod.natCast_self _
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx]
    have h0 := hQ _ hspan
    have hbj := hb p0 hp0H
    have hbj' := hb' p0 hp0H
    apply hj
    have hφ : φ (b p0.2) = φ (b' p0.2) := by
      have := h0
      rw [← hp0j] at this
      simp only [Pi.sub_apply, map_sub] at this
      exact sub_eq_zero.1 this
    simp only [φ, ZMod.castHom_apply] at hφ
    rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at hφ
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbj, Nat.mod_eq_of_lt hbj'] at hφ
    have : b p0.2 = b' p0.2 := ZMod.val_injective m hφ
    rw [hp0j] at this
    simp [this]
  · push Not at hp0
    have hQ : ∀ c ∈ Submodule.span (ZMod m) {h | ∃ p ∈ H, j ≤ p.2 ∧ p.1 = h}, c j = 0 := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hpH, hjp, rfl⟩ := hx
        have hlt' : j < p.2 := lt_of_le_of_ne hjp (fun h => hp0 p hpH h.symm)
        exact (hH.2.1 p hpH).2 j hlt'
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx]
    exact hj (hQ _ hspan)

end P2M_8b59e0e5

open P2M_8b59e0e5 in
theorem solution {m d : ℕ} [NeZero m] (N : Submodule (ZMod m) (Fin d → ZMod m))
    (H : List ((Fin d → ZMod m) × Fin d)) (hH : IsHowellNF N H) :
    (∀ a : Fin d → ZMod m, ∃! b : Fin d → ZMod m, b - a ∈ N ∧ HowellReduced H b) ∧
    (∀ a : Fin d → ZMod m, howellReduce H a - a ∈ N ∧ HowellReduced H (howellReduce H a)) := by
  have hN : ∀ p ∈ H, p.1 ∈ N := fun p hp => hH.1 ▸ Submodule.subset_span ⟨p, hp, rfl⟩
  have part2 : ∀ a, howellReduce H a - a ∈ N ∧ HowellReduced H (howellReduce H a) := fun a =>
    ⟨foldl_sub_mem N H hN a, foldl_reduced H hH.2.1 hH.2.2.1 a⟩
  refine ⟨fun a => ⟨howellReduce H a, part2 a, ?_⟩, part2⟩
  rintro b ⟨hb1, hb2⟩
  apply unique_aux N H hH b _ hb2 (part2 a).2
  have := N.sub_mem hb1 (part2 a).1
  simpa using this
