-- Prove2me | solution 1 for OnDemandCoord.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T01:01:36.553858+00:00
-- url     : https://prove2.me/submissions/2b7af859-fb34-41ca-be24-f8579ef64912

import Mathlib
import Definitions.hex_8e.hex_c3.Def_OnDemandCoord_Coordinates
import Definitions.hex_c7.hex_83.Def_Disjunctive_Polymatroids_Basic

open OnDemandCoord Disjunctive.Polymatroids Finset

namespace OnDemandCoordClaim3Aux

lemma mem_topSet_apply {n : ℕ} (j : Equiv.Perm (Fin n)) (l : ℕ) (m : Fin n) :
    j m ∈ topSet j l ↔ (m : ℕ) < l := by simp [topSet]

lemma topSet_mono {n : ℕ} (j : Equiv.Perm (Fin n)) {l l' : ℕ} (h : l ≤ l') :
    topSet j l ⊆ topSet j l' := by
  intro i hi
  obtain ⟨m, rfl⟩ := j.surjective i
  rw [mem_topSet_apply] at hi ⊢
  omega

lemma topSet_zero {n : ℕ} (j : Equiv.Perm (Fin n)) : topSet j 0 = ∅ := by
  ext i; simp [topSet]

lemma topSet_n {n : ℕ} (j : Equiv.Perm (Fin n)) : topSet j n = univ := by
  ext i; simp [topSet]

/-- Extension by zero of a function on `Fin n` to `ℕ`. -/
noncomputable def ext0 {n : ℕ} (f : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then f ⟨m, h⟩ else 0

lemma prefix_sum {n : ℕ} (j : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (l : ℕ) (hl : l ≤ n) :
    SumOver x (topSet j l) = ∑ m ∈ range l, ext0 (x ∘ j) m := by
  unfold SumOver
  rw [topSet, Finset.sum_filter, ← Equiv.sum_comp j]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  calc _ = ∑ m : Fin n, (fun m : ℕ => if m < l then ext0 (x ∘ j) m else 0) (m : ℕ) :=
        sum_congr rfl fun m _ => by simp [ext0]
    _ = ∑ m ∈ range n, if m < l then ext0 (x ∘ j) m else 0 :=
        Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < l then ext0 (x ∘ j) m else 0) n
    _ = _ := by rw [← sum_filter]; congr 1; ext m; simp; omega

lemma greedy_apply {n : ℕ} (g : Finset (Fin n) → ℝ) (j : Equiv.Perm (Fin n)) (k : ℕ) (m : Fin n) :
    greedyVector g j k (j m) =
      if (m : ℕ) < k then g (topSet j ((m : ℕ) + 1)) - g (topSet j m) else 0 := by
  simp [greedyVector]

end OnDemandCoordClaim3Aux

open OnDemandCoordClaim3Aux in
theorem solution {n : ℕ} (g : Finset (Fin n) → ℝ)
    (hg : Disjunctive.Polymatroids.IsPolymatroidRankFunction g)
    (a : Fin n → ℝ) (j : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n)
    (ha : Antitone (a ∘ j))
    (hpos : ∀ l : Fin n, (l : ℕ) < k → 0 < a (j l))
    (hnonpos : ∀ l : Fin n, k ≤ (l : ℕ) → a (j l) ≤ 0) :
    greedyVector g j k ∈ Disjunctive.Polymatroids.PolymatroidP g ∧
      ∀ x ∈ Disjunctive.Polymatroids.PolymatroidP g,
        ∑ i, a i * x i ≤ ∑ i, a i * greedyVector g j k i := by
  obtain ⟨hg0, hmono, hsub⟩ := hg
  set xs := greedyVector g j k with hxs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨m, rfl⟩ := j.surjective i
    show 0 ≤ xs (j m)
    rw [hxs, greedy_apply]
    split_ifs
    · exact sub_nonneg.2 (hmono _ _ (topSet_mono j (Nat.le_succ _)))
    · exact le_refl _
  · intro A
    have key : ∀ m : Fin n, (if j m ∈ A then xs (j m) else 0) ≤
        g (A ∩ topSet j ((m : ℕ) + 1)) - g (A ∩ topSet j m) := by
      intro m
      by_cases hA : j m ∈ A
      · rw [if_pos hA, hxs, greedy_apply]
        split_ifs with hkm
        · have hU : A ∩ topSet j ((m : ℕ) + 1) ∪ topSet j m = topSet j ((m : ℕ) + 1) := by
            ext i
            obtain ⟨m', rfl⟩ := j.surjective i
            simp only [mem_union, mem_inter, mem_topSet_apply]
            constructor
            · rintro (h | h) <;> omega
            · intro h
              by_cases hmm : m' = m
              · subst hmm; exact Or.inl ⟨hA, h⟩
              · have : (m' : ℕ) ≠ m := fun h' => hmm (Fin.ext h')
                right; omega
          have hI : A ∩ topSet j ((m : ℕ) + 1) ∩ topSet j m = A ∩ topSet j m := by
            ext i
            obtain ⟨m', rfl⟩ := j.surjective i
            simp only [mem_inter, mem_topSet_apply]
            constructor
            · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
          have := hsub (A ∩ topSet j ((m : ℕ) + 1)) (topSet j m)
          rw [hU, hI] at this
          linarith
        · exact sub_nonneg.2 (hmono _ _ (inter_subset_inter_left (topSet_mono j (Nat.le_succ _))))
      · rw [if_neg hA]
        have hE : A ∩ topSet j ((m : ℕ) + 1) = A ∩ topSet j m := by
          ext i
          obtain ⟨m', rfl⟩ := j.surjective i
          simp only [mem_inter, mem_topSet_apply]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            by_contra h3
            have : m' = m := Fin.ext (by omega)
            subst this; exact hA h1
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hE, sub_self]
    calc SumOver xs A = ∑ i, if i ∈ A then xs i else 0 := by
          unfold SumOver; rw [Finset.sum_ite_mem, univ_inter]
      _ = ∑ m : Fin n, if j m ∈ A then xs (j m) else 0 := (Equiv.sum_comp j _).symm
      _ ≤ ∑ m : Fin n, (g (A ∩ topSet j ((m : ℕ) + 1)) - g (A ∩ topSet j m)) :=
          sum_le_sum fun m _ => key m
      _ = ∑ m ∈ range n, (g (A ∩ topSet j (m + 1)) - g (A ∩ topSet j m)) :=
          Fin.sum_univ_eq_sum_range (fun m => g (A ∩ topSet j (m + 1)) - g (A ∩ topSet j m)) n
      _ = g (A ∩ topSet j n) - g (A ∩ topSet j 0) :=
          sum_range_sub (fun m => g (A ∩ topSet j m)) n
      _ = g A := by rw [topSet_n, topSet_zero, inter_univ, inter_empty, hg0, sub_zero]
  · intro x hx
    set b := ext0 (a ∘ j) with hb
    have hsum : ∀ z : Fin n → ℝ, ∑ i, a i * z i = ∑ m ∈ range n, b m * ext0 (z ∘ j) m := by
      intro z
      rw [← Equiv.sum_comp j, ← Fin.sum_univ_eq_sum_range (fun m => b m * ext0 (z ∘ j) m)]
      simp [hb, ext0]
    have hbpos : ∀ m, m < k → 0 < b m := by
      intro m hm
      have := hpos ⟨m, by omega⟩ hm
      simpa [hb, ext0, show m < n by omega] using this
    have hbanti : ∀ i, i + 1 < k → b (i + 1) ≤ b i := by
      intro i hi
      have := ha (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩ from by
        rw [Fin.mk_le_mk]; omega)
      simpa [hb, ext0, show i < n by omega, show i + 1 < n by omega] using this
    -- tail terms
    have htx : ∑ m ∈ Ico k n, b m * ext0 (x ∘ j) m ≤ 0 := by
      refine sum_nonpos fun m hm => ?_
      rw [mem_Ico] at hm
      have h1 : b m ≤ 0 := by
        have := hnonpos ⟨m, hm.2⟩ hm.1
        simpa [hb, ext0, hm.2] using this
      have h2 : 0 ≤ ext0 (x ∘ j) m := by
        simp only [ext0, dif_pos hm.2]; exact hx.1 _
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    have hts : ∑ m ∈ Ico k n, b m * ext0 (xs ∘ j) m = 0 := by
      refine sum_eq_zero fun m hm => ?_
      rw [mem_Ico] at hm
      have : ext0 (xs ∘ j) m = 0 := by
        simp only [ext0, dif_pos hm.2, Function.comp, hxs, greedy_apply]
        rw [if_neg (by simp; omega)]
      rw [this, mul_zero]
    -- prefix sums
    have hYx : ∀ l, l ≤ n → ∑ m ∈ range l, ext0 (x ∘ j) m ≤ g (topSet j l) := by
      intro l hl
      rw [← prefix_sum j x l hl]; exact hx.2 _
    have hYs : ∀ l, l ≤ k → ∑ m ∈ range l, ext0 (xs ∘ j) m = g (topSet j l) := by
      intro l hl
      have : ∀ m ∈ range l, ext0 (xs ∘ j) m = g (topSet j (m + 1)) - g (topSet j m) := by
        intro m hm
        rw [mem_range] at hm
        simp only [ext0, dif_pos (show m < n by omega), Function.comp, hxs, greedy_apply]
        rw [if_pos (by omega)]
      rw [sum_congr rfl this, sum_range_sub (fun m => g (topSet j m)), topSet_zero, hg0, sub_zero]
    have hmain : ∑ m ∈ range k, b m * ext0 (x ∘ j) m ≤ ∑ m ∈ range k, b m * ext0 (xs ∘ j) m := by
      have e1 := sum_range_by_parts (n := k) b (ext0 (x ∘ j))
      have e2 := sum_range_by_parts (n := k) b (ext0 (xs ∘ j))
      simp only [smul_eq_mul] at e1 e2
      rw [e1, e2]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; simp
      · rw [hYs k le_rfl]
        have h1 : b (k - 1) * ∑ m ∈ range k, ext0 (x ∘ j) m ≤ b (k - 1) * g (topSet j k) :=
          mul_le_mul_of_nonneg_left (hYx k hk) (hbpos _ (by omega)).le
        have h2 : ∑ i ∈ range (k - 1), (b (i + 1) - b i) * g (topSet j (i + 1)) ≤
            ∑ i ∈ range (k - 1), (b (i + 1) - b i) * ∑ m ∈ range (i + 1), ext0 (x ∘ j) m := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          exact mul_le_mul_of_nonpos_left (hYx (i + 1) (by omega))
            (sub_nonpos.2 (hbanti i (by omega)))
        have h3 : ∑ i ∈ range (k - 1), (b (i + 1) - b i) * ∑ m ∈ range (i + 1), ext0 (xs ∘ j) m =
            ∑ i ∈ range (k - 1), (b (i + 1) - b i) * g (topSet j (i + 1)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          rw [hYs (i + 1) (by omega)]
        rw [h3]
        linarith
    rw [hsum x, hsum xs, ← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico _ hk, hts]
    linarith
