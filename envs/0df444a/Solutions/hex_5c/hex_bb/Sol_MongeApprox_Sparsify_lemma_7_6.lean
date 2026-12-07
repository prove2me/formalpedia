-- Prove2me | solution 1 for MongeApprox.Sparsify.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T21:57:26.494905+00:00
-- url     : https://prove2.me/submissions/94251f0c-291f-4cea-adb7-b247ebf2b600

import Mathlib
import Definitions.hex_99.hex_39.Def_MongeApprox_Sparsify_Quadrant

open MongeApprox.Sparsify

/-- Points of `S` strictly below `z` in its column. -/
noncomputable def L76below (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun w => w.2 = z.2 ∧ z.1 < w.1

lemma L76_image_card (m : ℕ) (S T : Finset (ℤ × ℤ)) (hT : T ⊆ S)
    (hS : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 < m ∧ 0 ≤ z.2 ∧ z.2 < m) (f : ℤ × ℤ → ℤ)
    (hf : f = Prod.fst ∨ f = Prod.snd) : (T.image f).card ≤ m := by
  have : T.image f ⊆ Finset.Ico (0 : ℤ) m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have := hS z (hT hz)
    rcases hf with rfl | rfl <;> simp [Finset.mem_Ico] <;> omega
  simpa using Finset.card_le_card this

/-- Column fibers of the points with fewer than `k` points below them have at most `k` points. -/
lemma L76_colFiber (S : Finset (ℤ × ℤ)) (k : ℕ) (b : ℤ) :
    ((S.filter fun z => (L76below S z).card < k).filter fun z => z.2 = b).card ≤ k := by
  set F := (S.filter fun z => (L76below S z).card < k).filter fun z => z.2 = b
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨z, hz, hmin⟩ := F.exists_min_image Prod.fst h
  have hzF := hz
  simp only [F, Finset.mem_filter] at hz
  have hsub : F.erase z ⊆ L76below S z := by
    intro w hw
    have hne := Finset.ne_of_mem_erase hw
    have hwF := Finset.mem_of_mem_erase hw
    have hle := hmin w hwF
    simp only [F, Finset.mem_filter] at hwF
    simp only [L76below, Finset.mem_filter]
    refine ⟨hwF.1.1, by rw [hwF.2, hz.2], ?_⟩
    rcases lt_or_eq_of_le hle with h1 | h1
    · exact h1
    · exact absurd (Prod.ext h1.symm (by rw [hwF.2, hz.2])) hne
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hzF] at h1
  have := hz.1.2
  omega

open Classical in
/-- Row fibers of the points with at least `k` points below them have at most `k` points. -/
lemma L76_rowFiber (S : Finset (ℤ × ℤ)) (k : ℕ) (t : ℝ) (hk : t < (k : ℝ) * k)
    (hlow : ∀ z ∈ S,
      ((S.filter fun w => StrictlyLowerLeft w.1 w.2 z.1 z.2).card : ℝ) ≤ t) (a : ℤ) :
    ((S.filter fun z => ¬ (L76below S z).card < k).filter fun z => z.1 = a).card ≤ k := by
  set F := (S.filter fun z => ¬ (L76below S z).card < k).filter fun z => z.1 = a
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨z, hz, hmax⟩ := F.exists_max_image Prod.snd h
  have hzF := hz
  simp only [F, Finset.mem_filter] at hz
  have hsub : (F.erase z).biUnion (L76below S) ⊆
      S.filter fun w => StrictlyLowerLeft w.1 w.2 z.1 z.2 := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
    have hne := Finset.ne_of_mem_erase hw
    have hwF := Finset.mem_of_mem_erase hw
    have hle := hmax w hwF
    simp only [F, Finset.mem_filter] at hwF
    simp only [L76below, Finset.mem_filter] at hvw
    refine Finset.mem_filter.mpr ⟨hvw.1, by rw [hz.2, ← hwF.2]; exact hvw.2.2, ?_⟩
    rw [hvw.2.1]
    rcases lt_or_eq_of_le hle with h1 | h1
    · exact h1
    · exact absurd (Prod.ext (by rw [hwF.2, hz.2]) h1) hne
  have hdisj : Set.PairwiseDisjoint (↑(F.erase z)) (L76below S) := by
    intro w1 hw1 w2 hw2 hne
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe] at hw1 hw2
    have h1 := hw1.1
    have h2 := hw2.1
    simp only [F, Finset.mem_filter] at h1 h2
    have hcol : w1.2 ≠ w2.2 := fun hc => hne (Prod.ext (by rw [h1.2, h2.2]) hc)
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L76below, Finset.mem_filter] at hv1 hv2
    exact hcol (hv1.2.1.symm.trans hv2.2.1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  have hsum : (F.erase z).card * k ≤ ∑ w ∈ F.erase z, (L76below S w).card := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun w hw => ?_
    have := (Finset.mem_of_mem_erase hw)
    simp only [F, Finset.mem_filter] at this
    omega
  have hreal : ((F.erase z).card : ℝ) * k < (k : ℝ) * k := by
    have := hlow z hz.1.1
    exact_mod_cast (show (((F.erase z).card * k : ℕ) : ℝ) < k * k by
      push_cast
      calc ((F.erase z).card : ℝ) * k ≤ _ := by exact_mod_cast hsum.trans hcard
        _ ≤ t := this
        _ < _ := hk)
  have hkpos : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hreal
    · exact_mod_cast h0
  have : (F.erase z).card < k := by
    exact_mod_cast lt_of_mul_lt_mul_right hreal hkpos.le
  rw [Finset.card_erase_of_mem hzF] at this
  omega

open Classical in
theorem solution (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : 0 ≤ t) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 < m ∧ 0 ≤ z.2 ∧ z.2 < m)
    (hlow : ∀ z ∈ S,
      ((S.filter fun w => StrictlyLowerLeft w.1 w.2 z.1 z.2).card : ℝ) ≤ t) :
    (S.card : ℝ) ≤ 2 * m * (Real.sqrt t + 1) := by
  set k := ⌊Real.sqrt t⌋₊ + 1 with hkdef
  have hsq : Real.sqrt t < k := by
    rw [hkdef]; push_cast; exact Nat.lt_floor_add_one _
  have hk : t < (k : ℝ) * k := by
    have h0 := Real.sqrt_nonneg t
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht).symm
      _ < k * k := mul_self_lt_mul_self h0 hsq
  have hkle : (k : ℝ) ≤ Real.sqrt t + 1 := by
    rw [hkdef]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg t)]
  set A := S.filter fun z => (L76below S z).card < k
  set B := S.filter fun z => ¬ (L76below S z).card < k
  have hA : A.card ≤ m * k := by
    calc A.card ≤ k * (A.image Prod.snd).card :=
          Finset.card_le_mul_card_image A k fun b _ => L76_colFiber S k b
      _ ≤ k * m := Nat.mul_le_mul_left _
          (L76_image_card m S A (Finset.filter_subset _ _) hS _ (Or.inr rfl))
      _ = m * k := mul_comm _ _
  have hB : B.card ≤ m * k := by
    calc B.card ≤ k * (B.image Prod.fst).card :=
          Finset.card_le_mul_card_image B k fun a _ => L76_rowFiber S k t hk hlow a
      _ ≤ k * m := Nat.mul_le_mul_left _
          (L76_image_card m S B (Finset.filter_subset _ _) hS _ (Or.inl rfl))
      _ = m * k := mul_comm _ _
  have hS' : S.card ≤ 2 * (m * k) := by
    have hsplit : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    omega
  calc (S.card : ℝ) ≤ 2 * (m * k) := by exact_mod_cast hS'
    _ = 2 * m * k := by ring
    _ ≤ 2 * m * (Real.sqrt t + 1) := by
      apply mul_le_mul_of_nonneg_left hkle; positivity
