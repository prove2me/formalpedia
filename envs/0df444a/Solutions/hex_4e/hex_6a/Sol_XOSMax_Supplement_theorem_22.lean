-- Prove2me | solution 1 for XOSMax.Supplement.theorem_22
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:53:47.206218+00:00
-- url     : https://prove2.me/submissions/c109e42e-261f-444f-b087-57b13e55dbf7

import Mathlib
import Definitions.hex_f7.hex_17.Def_XOSMax_Supplement_orderClassCount

open XOSMax
open XOSMax.Supplement

/-- **Theorem 22.** The number of order-equivalence classes of `k`-XOS functions on `[n]` is at
most `2^(C k² n²)` for one absolute constant `C`
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Theorem 22, pp.13–14).

**Formalization Note** The existential constant precedes both `k` and `n`. `orderClassCount`
counts realized comparison relations on the finite set of subsets, not the uncountable collection
of real-valued functions. -/
theorem solution :
    ∃ C : ℕ, 0 < C ∧ ∀ k n : ℕ,
      orderClassCount k n ≤ 2 ^ (C * k ^ 2 * n ^ 2) := by
        classical
        refine ⟨5, by norm_num, fun k n => ?_⟩
        let ev : Fin k × Finset (Fin n) × Fin k × Finset (Fin n) →
            Module.Dual ℝ (Fin k → Fin n → ℝ) := fun x =>
          { toFun := fun w => ∑ v ∈ x.2.2.2, w x.2.2.1 v - ∑ v ∈ x.2.1, w x.1 v
            map_add' := by
              intro a b
              simp only [Pi.add_apply, Finset.sum_add_distrib]
              ring
            map_smul' := by
              intro c a
              simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_sub] }
        have hev : ∀ x w, ev x w = ∑ v ∈ x.2.2.2, w x.2.2.1 v - ∑ v ∈ x.2.1, w x.1 v := fun _ _ => rfl
        let P : (Fin k → Fin n → ℝ) → Finset (Fin k × Finset (Fin n) × Fin k × Finset (Fin n)) :=
          fun w => Finset.univ.filter (fun x => 0 ≤ ev x w)
        let 𝒜 : Finset (Finset (Fin k × Finset (Fin n) × Fin k × Finset (Fin n))) :=
          Finset.univ.filter (fun s => ∃ w, P w = s)
        -- shattered sets are small
        have hsh : ∀ s, 𝒜.Shatters s → s.card ≤ k * n := by
          intro s hs
          by_contra hlt
          push Not at hlt
          have hnli : ¬ LinearIndependent ℝ (fun x : s => ev x) := by
            intro hli
            have := hli.fintype_card_le_finrank
            rw [Subspace.dual_finrank_eq] at this
            have hr : Module.finrank ℝ (Fin k → Fin n → ℝ) = k * n := by
              simp [Module.finrank_pi_fintype]
            rw [hr, Fintype.card_coe] at this
            omega
          rw [Fintype.not_linearIndependent_iff] at hnli
          obtain ⟨g0, hg0, i0, hi0⟩ := hnli
          obtain ⟨g, hg, i1, hi1⟩ : ∃ g : s → ℝ, ∑ i, g i • ev i = 0 ∧ ∃ i, g i < 0 := by
            rcases lt_or_gt_of_ne hi0 with h | h
            · exact ⟨g0, hg0, i0, h⟩
            · refine ⟨-g0, ?_, i0, by simp; linarith⟩
              have e : ∀ x : s, (-g0) x • ev x = -(g0 x • ev x) := fun x => by
                ext w; simp
              simp only [e, Finset.sum_neg_distrib, hg0, neg_zero]
          let T := s.filter (fun x => ∃ h : x ∈ s, 0 ≤ g ⟨x, h⟩)
          obtain ⟨u, hu, hsu⟩ := hs (Finset.filter_subset _ s : T ⊆ s)
          obtain ⟨w, rfl⟩ := (Finset.mem_filter.1 hu).2
          have key : ∀ i : s, (0 ≤ ev i w ↔ 0 ≤ g i) := by
            intro i
            have h1 : i.1 ∈ s ∩ P w ↔ i.1 ∈ T := by rw [hsu]
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, T, P] at h1
            constructor
            · intro h; obtain ⟨_, _, hh⟩ := h1.1 ⟨i.2, h⟩; exact hh
            · intro h; exact (h1.2 ⟨i.2, i.2, h⟩).2
          have hsum : ∑ i, g i * ev i w = 0 := by
            have := congrArg (fun φ => φ w) hg
            simpa [LinearMap.sum_apply] using this
          have hpos : 0 < ∑ i, g i * ev i w := by
            apply Finset.sum_pos' 
            · intro i _
              by_cases hgi : 0 ≤ g i
              · exact mul_nonneg hgi ((key i).2 hgi)
              · push Not at hgi
                have : ev i w < 0 := by
                  by_contra hc; push Not at hc; exact absurd ((key i).1 hc) (not_le.2 hgi)
                nlinarith
            · refine ⟨i1, Finset.mem_univ _, ?_⟩
              have : ev i1 w < 0 := by
                by_contra hc; push Not at hc; exact absurd ((key i1).1 hc) (not_le.2 hi1)
              nlinarith
          linarith
        have hvc : 𝒜.vcDim ≤ k * n := by
          unfold Finset.vcDim
          apply Finset.sup_le
          intro s hs
          exact hsh s (Finset.mem_shatterer.1 hs)
        have hcardA : 𝒜.card ≤ ∑ i ∈ Finset.Iic (k * n),
            (Fintype.card (Fin k × Finset (Fin n) × Fin k × Finset (Fin n))).choose i := by
          calc 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer _
            _ ≤ _ := Finset.card_shatterer_le_sum_vcDim
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hvc)
        -- the count is bounded by card 𝒜
        let Φ : Finset (Fin k × Finset (Fin n) × Fin k × Finset (Fin n)) →
            (Finset (Fin n) → Finset (Fin n) → Prop) :=
          fun s X Y => ∀ i, ∃ j, (i, X, j, Y) ∈ s
        have hsub : {R : Finset (Fin n) → Finset (Fin n) → Prop |
            ∃ f : Finset (Fin n) → ℝ, IsKXOS k f ∧ ∀ X Y, R X Y ↔ f X ≤ f Y} ⊆
            ↑(𝒜.image Φ) := by
          rintro R ⟨f, ⟨w, hw⟩, hR⟩
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          refine ⟨P w, Finset.mem_filter.2 ⟨Finset.mem_univ _, w, rfl⟩, ?_⟩
          funext X Y
          apply propext
          rw [hR]
          simp only [Φ, P, Finset.mem_filter, Finset.mem_univ, true_and, hev, sub_nonneg]
          constructor
          · intro h
            obtain ⟨i, hi⟩ := (hw X).1
            simp only at hi
            rw [← hi]
            obtain ⟨j, hj⟩ := h i
            exact le_trans hj ((hw Y).2 ⟨j, rfl⟩)
          · intro h i
            obtain ⟨j, hj⟩ := (hw Y).1
            refine ⟨j, ?_⟩
            simp only at hj
            rw [hj]
            exact le_trans ((hw X).2 ⟨i, rfl⟩) h
        have hcount : orderClassCount k n ≤ 𝒜.card := by
          unfold orderClassCount
          calc _ ≤ (↑(𝒜.image Φ) : Set _).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
            _ = (𝒜.image Φ).card := Set.ncard_coe_finset _
            _ ≤ 𝒜.card := Finset.card_image_le
        -- arithmetic
        have hm : Fintype.card (Fin k × Finset (Fin n) × Fin k × Finset (Fin n)) + 1 ≤ 4 ^ (k + n) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset]
          have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
          have hk2 : (k + 1) * (k + 1) ≤ 4 ^ k := by
            have : (4:ℕ) ^ k = 2 ^ k * 2 ^ k := by
              rw [show (4:ℕ) = 2 * 2 by norm_num, mul_pow]
            rw [this]; exact Nat.mul_le_mul hk hk
          have h4 : (4:ℕ) ^ n = 2 ^ n * 2 ^ n := by
            rw [show (4:ℕ) = 2 * 2 by norm_num, mul_pow]
          rw [pow_add, h4]
          have hpos : 1 ≤ 2 ^ n * 2 ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
          calc k * (2 ^ n * (k * 2 ^ n)) + 1 ≤ (k * k + 1) * (2 ^ n * 2 ^ n) := by nlinarith
            _ ≤ 4 ^ k * (2 ^ n * 2 ^ n) := Nat.mul_le_mul_right _ (by nlinarith)
        set m := Fintype.card (Fin k × Finset (Fin n) × Fin k × Finset (Fin n))
        have hsum : ∑ i ∈ Finset.Iic (k * n), m.choose i ≤ (k * n + 1) * (m + 1) ^ (k * n) := by
          calc ∑ i ∈ Finset.Iic (k * n), m.choose i ≤ ∑ i ∈ Finset.Iic (k * n), (m + 1) ^ (k * n) := by
                apply Finset.sum_le_sum
                intro i hi
                rw [Finset.mem_Iic] at hi
                calc m.choose i ≤ m ^ i := Nat.choose_le_pow _ _
                  _ ≤ (m + 1) ^ i := Nat.pow_le_pow_left (by omega) _
                  _ ≤ (m + 1) ^ (k * n) := Nat.pow_le_pow_right (by omega) hi
            _ = _ := by simp
        have hfin : (k * n + 1) * (m + 1) ^ (k * n) ≤ 2 ^ (5 * k ^ 2 * n ^ 2) := by
          have h1 : k * n + 1 ≤ 2 ^ (k * n) := Nat.lt_two_pow_self
          have h2 : (m + 1) ^ (k * n) ≤ (4 ^ (k + n)) ^ (k * n) := Nat.pow_le_pow_left hm _
          have h3 : (4 : ℕ) ^ (k + n) = 2 ^ (2 * (k + n)) := by
            rw [pow_mul]; norm_num
          calc (k * n + 1) * (m + 1) ^ (k * n) ≤ 2 ^ (k * n) * (4 ^ (k + n)) ^ (k * n) :=
                Nat.mul_le_mul h1 h2
            _ = 2 ^ (k * n + 2 * (k + n) * (k * n)) := by
                rw [h3, ← pow_mul, ← pow_add]
            _ ≤ 2 ^ (5 * k ^ 2 * n ^ 2) := by
                apply Nat.pow_le_pow_right (by norm_num)
                rcases Nat.eq_zero_or_pos k with hk | hk
                · subst hk; simp
                rcases Nat.eq_zero_or_pos n with hn | hn
                · subst hn; simp
                have a1 : k * n ≤ k ^ 2 * n ^ 2 := by
                  calc k * n ≤ (k * n) * (k * n) := Nat.le_mul_self _
                    _ = k ^ 2 * n ^ 2 := by ring
                have a2 : k * (k * n) ≤ k ^ 2 * n ^ 2 := by
                  calc k * (k * n) = k ^ 2 * n := by ring
                    _ ≤ k ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
                have a3 : n * (k * n) ≤ k ^ 2 * n ^ 2 := by
                  calc n * (k * n) = k * n ^ 2 := by ring
                    _ ≤ k ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
                have e : k * n + 2 * (k + n) * (k * n) = k * n + 2 * (k * (k * n)) + 2 * (n * (k * n)) := by
                  ring
                have e2 : 5 * k ^ 2 * n ^ 2 = 5 * (k ^ 2 * n ^ 2) := by ring
                rw [e, e2]
                omega
        omega
