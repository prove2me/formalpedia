-- Prove2me | solution 1 for StaticProphetSec.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T19:25:22.755858+00:00
-- url     : https://prove2.me/submissions/d0a6740b-b4c2-4b9f-bdd4-06a5882b4d81

import Mathlib
import Definitions.hex_88.hex_24.Def_CommitteeVoting_SingleVoter_PoissonBinomial

open CommitteeVoting.SingleVoter (pbWeight pbPMF pbCDF)

private lemma pbWeight_nonneg {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S A : Finset ι)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (hAS : A ⊆ S) :
    0 ≤ pbWeight p S A := by
  unfold pbWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i hi => (hp i (hAS hi)).1
  · exact Finset.prod_nonneg fun i hi => by linarith [(hp i (Finset.sdiff_subset hi)).2]

private lemma pbPMF_nonneg {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (j : ℕ) :
    0 ≤ pbPMF p S j := by
  unfold pbPMF
  exact Finset.sum_nonneg fun A hA => pbWeight_nonneg p S A hp (Finset.mem_powersetCard.mp hA).1

private lemma pbPMF_empty {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (j : ℕ) :
    pbPMF p ∅ j = if j = 0 then 1 else 0 := by
  unfold pbPMF
  cases j with
  | zero => simp [pbWeight]
  | succ k =>
    have hempty : (∅ : Finset ι).powersetCard (k + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      rw [Finset.mem_powersetCard, Finset.subset_empty] at hA
      rcases hA with ⟨rfl, hc⟩
      simp at hc
    rw [hempty, Finset.sum_empty, if_neg (Nat.succ_ne_zero k)]

private lemma pbPMF_insert_zero {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) :
    pbPMF p (insert a S) 0 = (1 - p a) * pbPMF p S 0 := by
  unfold pbPMF pbWeight
  simp [Finset.prod_insert ha]

private lemma pbPMF_insert_succ {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) (j : ℕ) :
    pbPMF p (insert a S) (j + 1) =
      (1 - p a) * pbPMF p S (j + 1) + p a * pbPMF p S j := by
  unfold pbPMF
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro A hA
        have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
        have haA : a ∉ A := fun h => ha (hAS h)
        unfold pbWeight
        have hsdiff : insert a S \ A = insert a (S \ A) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxA⟩
          · rintro (rfl | ⟨hxS, hxA⟩)
            · exact ⟨Or.inl rfl, haA⟩
            · exact ⟨Or.inr hxS, hxA⟩
        rw [hsdiff, Finset.prod_insert (by simp [ha])]
        ring
      · apply Finset.sum_congr rfl
        intro A hA
        have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
        have haA : a ∉ A := fun h => ha (hAS h)
        unfold pbWeight
        have hsdiff : insert a S \ insert a A = S \ A := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hxS, fun hxA => hnot (Or.inr hxA)⟩
          · rintro ⟨hxS, hxA⟩
            exact ⟨Or.inr hxS, by rintro (rfl | h); exact ha hxS; exact hxA h⟩
        rw [hsdiff, Finset.prod_insert haA]
        ring
    · intro A hA B hB hAB
      have haA : a ∉ A := fun h => ha ((Finset.mem_powersetCard.mp hA).1 h)
      have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
      have := congrArg (fun s => Finset.erase s a) hAB
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
  · rw [Finset.disjoint_left]
    intro A hA hA'
    rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hA).1 (Finset.mem_insert_self a B))

private lemma pbPMF_support_interval {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ j : ℕ, 0 < pbPMF p S j ↔ a ≤ j ∧ j ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, le_rfl, fun j => ?_⟩
    rw [pbPMF_empty]
    cases j <;> simp
  | @insert x S hx ih =>
    have hpS : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    rcases ih hpS with ⟨a, b, hab_le, hab⟩
    have hpx := hp x (Finset.mem_insert_self x S)
    by_cases h0 : p x = 0
    · refine ⟨a, b, hab_le, fun j => ?_⟩
      cases j with
      | zero => rw [pbPMF_insert_zero p S x hx, h0]; simp [hab 0]
      | succ k => rw [pbPMF_insert_succ p S x hx, h0]; simp [hab (k + 1)]
    · by_cases h1 : p x = 1
      · refine ⟨a + 1, b + 1, by omega, fun j => ?_⟩
        cases j with
        | zero => rw [pbPMF_insert_zero p S x hx, h1]; simp
        | succ k =>
          rw [pbPMF_insert_succ p S x hx, h1]
          simp [hab k]
      · have hpos : 0 < p x := lt_of_le_of_ne hpx.1 (Ne.symm h0)
        have h1pos : 0 < 1 - p x := sub_pos.mpr (lt_of_le_of_ne hpx.2 h1)
        refine ⟨a, b + 1, by omega, fun j => ?_⟩
        cases j with
        | zero =>
          rw [pbPMF_insert_zero p S x hx]
          constructor
          · intro h
            have h0pos : 0 < pbPMF p S 0 := by nlinarith
            have := (hab 0).mp h0pos
            omega
          · intro h
            have h0pos : 0 < pbPMF p S 0 := (hab 0).mpr ⟨by omega, by omega⟩
            exact mul_pos h1pos h0pos
        | succ k =>
          rw [pbPMF_insert_succ p S x hx]
          have hnn1 : 0 ≤ pbPMF p S (k + 1) := pbPMF_nonneg p S hpS (k + 1)
          have hnn2 : 0 ≤ pbPMF p S k := pbPMF_nonneg p S hpS k
          constructor
          · intro h
            have hor : 0 < pbPMF p S (k + 1) ∨ 0 < pbPMF p S k := by
              by_contra hc; push Not at hc
              have h1z : pbPMF p S (k + 1) = 0 := le_antisymm hc.1 hnn1
              have h2z : pbPMF p S k = 0 := le_antisymm hc.2 hnn2
              rw [h1z, h2z] at h
              linarith
            rcases hor with h' | h'
            · have := (hab (k + 1)).mp h'; omega
            · have := (hab k).mp h'; omega
          · intro h
            by_cases hk : k + 1 ≤ b
            · have h' : 0 < pbPMF p S (k + 1) := (hab (k + 1)).mpr ⟨by omega, hk⟩
              nlinarith
            · have h' : 0 < pbPMF p S k := (hab k).mpr ⟨by omega, by omega⟩
              nlinarith

private lemma log_concave_cross (h : ℕ → ℝ) (hnn : ∀ j, 0 ≤ h j)
    (hsupp : ∃ a b : ℕ, a ≤ b ∧ ∀ j, 0 < h j ↔ a ≤ j ∧ j ≤ b)
    (hlc : ∀ j, h j * h (j + 2) ≤ h (j + 1) ^ 2) :
    ∀ i j : ℕ, i ≤ j → h i * h (j + 1) ≤ h (i + 1) * h j := by
  rcases hsupp with ⟨a, b, _, hab⟩
  intro i j hij
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; linarith
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; linarith
    · have hij' : i ≤ j := by omega
      by_cases hj1 : h (j + 1) = 0
      · have hzero : h i = 0 ∨ h (j + 2) = 0 := by
          by_contra hc; push Not at hc
          have hi_pos : 0 < h i := lt_of_le_of_ne (hnn i) (Ne.symm hc.1)
          have hj2_pos : 0 < h (j + 2) := lt_of_le_of_ne (hnn (j + 2)) (Ne.symm hc.2)
          have h1 := (hab i).mp hi_pos
          have h2 := (hab (j + 2)).mp hj2_pos
          have h3 : 0 < h (j + 1) := (hab (j + 1)).mpr ⟨by omega, by omega⟩
          linarith
        rcases hzero with h0 | h0
        · rw [h0, zero_mul]; exact mul_nonneg (hnn _) (hnn _)
        · rw [h0, mul_zero]; exact mul_nonneg (hnn _) (hnn _)
      · have hj1_pos : 0 < h (j + 1) := lt_of_le_of_ne (hnn (j + 1)) (Ne.symm hj1)
        by_cases hj0 : h j = 0
        · have hi0 : h i = 0 := by
            by_contra hc
            have hi_pos : 0 < h i := lt_of_le_of_ne (hnn i) (Ne.symm hc)
            have h1 := (hab i).mp hi_pos
            have h2 := (hab (j + 1)).mp hj1_pos
            have h3 : 0 < h j := (hab j).mpr ⟨by omega, by omega⟩
            linarith
          rw [hi0, zero_mul]; exact mul_nonneg (hnn _) (hnn _)
        · have hj0_pos : 0 < h j := lt_of_le_of_ne (hnn j) (Ne.symm hj0)
          have hih := ih hij'
          have hlcj := hlc j
          have hmul : (h i * h (j + 1)) * (h j * h (j + 2)) ≤
              (h (i + 1) * h j) * h (j + 1) ^ 2 :=
            mul_le_mul hih hlcj (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))
          have hpos : 0 < h j * h (j + 1) := mul_pos hj0_pos hj1_pos
          nlinarith

private lemma pbPMF_log_concave {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ j : ℕ, pbPMF p S j * pbPMF p S (j + 2) ≤ pbPMF p S (j + 1) ^ 2 ∧
      (0 < pbPMF p S (j + 1) →
        pbPMF p S j * pbPMF p S (j + 2) < pbPMF p S (j + 1) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j
    rw [pbPMF_empty, pbPMF_empty, pbPMF_empty]
    simp
  | @insert x S hx ih =>
    have hpS : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hih := ih hpS
    have hnn : ∀ j, 0 ≤ pbPMF p S j := pbPMF_nonneg p S hpS
    have hsupp := pbPMF_support_interval p S hpS
    have hcross := log_concave_cross (pbPMF p S) hnn hsupp (fun j => (hih j).1)
    have hpx := hp x (Finset.mem_insert_self x S)
    set α : ℝ := 1 - p x
    set β : ℝ := p x
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := hpx.1
    intro j
    cases j with
    | zero =>
      rw [pbPMF_insert_zero p S x hx, pbPMF_insert_succ p S x hx, pbPMF_insert_succ p S x hx]
      have h0 : 0 ≤ pbPMF p S 1 ^ 2 - pbPMF p S 0 * pbPMF p S 2 := by linarith [(hih 0).1]
      have h1 : 0 ≤ pbPMF p S 0 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ pbPMF p S 1 * pbPMF p S 0 := mul_nonneg (hnn 1) (hnn 0)
      have hid : (α * pbPMF p S 1 + β * pbPMF p S 0) ^ 2 -
          (α * pbPMF p S 0) * (α * pbPMF p S 2 + β * pbPMF p S 1) =
          α ^ 2 * (pbPMF p S 1 ^ 2 - pbPMF p S 0 * pbPMF p S 2) +
          β ^ 2 * pbPMF p S 0 ^ 2 +
          α * β * (pbPMF p S 1 * pbPMF p S 0) := by ring
      constructor
      · have : 0 ≤ α ^ 2 * (pbPMF p S 1 ^ 2 - pbPMF p S 0 * pbPMF p S 2) +
            β ^ 2 * pbPMF p S 0 ^ 2 + α * β * (pbPMF p S 1 * pbPMF p S 0) := by
          positivity
        linarith
      · intro hpos
        have hor : (0 < α ∧ 0 < pbPMF p S 1) ∨ (0 < β ∧ 0 < pbPMF p S 0) := by
          by_contra hc; push Not at hc
          have hA : α * pbPMF p S 1 = 0 := by
            rcases eq_or_lt_of_le hα with ha0 | ha
            · rw [← ha0, zero_mul]
            · have : pbPMF p S 1 = 0 := le_antisymm (hc.1 ha) (hnn 1)
              simp [this]
          have hB : β * pbPMF p S 0 = 0 := by
            rcases eq_or_lt_of_le hβ with hb0 | hb
            · rw [← hb0, zero_mul]
            · have : pbPMF p S 0 = 0 := le_antisymm (hc.2 hb) (hnn 0)
              simp [this]
          linarith
        rcases hor with ⟨ha, h1p⟩ | ⟨hb, h0p⟩
        · have hs : 0 < pbPMF p S 1 ^ 2 - pbPMF p S 0 * pbPMF p S 2 := by linarith [(hih 0).2 h1p]
          have : 0 < α ^ 2 * (pbPMF p S 1 ^ 2 - pbPMF p S 0 * pbPMF p S 2) := by positivity
          have : 0 ≤ β ^ 2 * pbPMF p S 0 ^ 2 := by positivity
          have : 0 ≤ α * β * (pbPMF p S 1 * pbPMF p S 0) := by positivity
          linarith
        · have : 0 < β ^ 2 * pbPMF p S 0 ^ 2 := by positivity
          have : 0 ≤ α ^ 2 * (pbPMF p S 1 ^ 2 - pbPMF p S 0 * pbPMF p S 2) := by positivity
          have : 0 ≤ α * β * (pbPMF p S 1 * pbPMF p S 0) := by positivity
          linarith
    | succ k =>
      rw [pbPMF_insert_succ p S x hx, pbPMF_insert_succ p S x hx, pbPMF_insert_succ p S x hx]
      have h0 : 0 ≤ pbPMF p S (k + 2) ^ 2 - pbPMF p S (k + 1) * pbPMF p S (k + 3) := by
        linarith [(hih (k + 1)).1]
      have h1 : 0 ≤ pbPMF p S (k + 1) ^ 2 - pbPMF p S k * pbPMF p S (k + 2) := by
        linarith [(hih k).1]
      have h2 : 0 ≤ pbPMF p S (k + 1) * pbPMF p S (k + 2) - pbPMF p S k * pbPMF p S (k + 3) := by
        have := hcross k (k + 2) (by omega)
        linarith
      have hid : (α * pbPMF p S (k + 2) + β * pbPMF p S (k + 1)) ^ 2 -
          (α * pbPMF p S (k + 1) + β * pbPMF p S k) *
            (α * pbPMF p S (k + 3) + β * pbPMF p S (k + 2)) =
          α ^ 2 * (pbPMF p S (k + 2) ^ 2 - pbPMF p S (k + 1) * pbPMF p S (k + 3)) +
          β ^ 2 * (pbPMF p S (k + 1) ^ 2 - pbPMF p S k * pbPMF p S (k + 2)) +
          α * β * (pbPMF p S (k + 1) * pbPMF p S (k + 2) - pbPMF p S k * pbPMF p S (k + 3)) := by
        ring
      constructor
      · have : 0 ≤ α ^ 2 * (pbPMF p S (k + 2) ^ 2 - pbPMF p S (k + 1) * pbPMF p S (k + 3)) +
            β ^ 2 * (pbPMF p S (k + 1) ^ 2 - pbPMF p S k * pbPMF p S (k + 2)) +
            α * β * (pbPMF p S (k + 1) * pbPMF p S (k + 2) - pbPMF p S k * pbPMF p S (k + 3)) := by
          positivity
        linarith
      · intro hpos
        have hor : (0 < α ∧ 0 < pbPMF p S (k + 2)) ∨ (0 < β ∧ 0 < pbPMF p S (k + 1)) := by
          by_contra hc; push Not at hc
          have hA : α * pbPMF p S (k + 2) = 0 := by
            rcases eq_or_lt_of_le hα with ha0 | ha
            · rw [← ha0, zero_mul]
            · have : pbPMF p S (k + 2) = 0 := le_antisymm (hc.1 ha) (hnn (k + 2))
              simp [this]
          have hB : β * pbPMF p S (k + 1) = 0 := by
            rcases eq_or_lt_of_le hβ with hb0 | hb
            · rw [← hb0, zero_mul]
            · have : pbPMF p S (k + 1) = 0 := le_antisymm (hc.2 hb) (hnn (k + 1))
              simp [this]
          linarith
        rcases hor with ⟨ha, h2p⟩ | ⟨hb, h1p⟩
        · have hs : 0 < pbPMF p S (k + 2) ^ 2 - pbPMF p S (k + 1) * pbPMF p S (k + 3) := by
            linarith [(hih (k + 1)).2 h2p]
          have : 0 < α ^ 2 * (pbPMF p S (k + 2) ^ 2 - pbPMF p S (k + 1) * pbPMF p S (k + 3)) := by
            positivity
          have : 0 ≤ β ^ 2 * (pbPMF p S (k + 1) ^ 2 - pbPMF p S k * pbPMF p S (k + 2)) := by
            positivity
          have : 0 ≤ α * β * (pbPMF p S (k + 1) * pbPMF p S (k + 2) -
              pbPMF p S k * pbPMF p S (k + 3)) := by positivity
          linarith
        · have hs : 0 < pbPMF p S (k + 1) ^ 2 - pbPMF p S k * pbPMF p S (k + 2) := by
            linarith [(hih k).2 h1p]
          have : 0 < β ^ 2 * (pbPMF p S (k + 1) ^ 2 - pbPMF p S k * pbPMF p S (k + 2)) := by
            positivity
          have : 0 ≤ α ^ 2 * (pbPMF p S (k + 2) ^ 2 - pbPMF p S (k + 1) * pbPMF p S (k + 3)) := by
            positivity
          have : 0 ≤ α * β * (pbPMF p S (k + 1) * pbPMF p S (k + 2) -
              pbPMF p S k * pbPMF p S (k + 3)) := by positivity
          linarith

private lemma pbPMF_cdf_hazard {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (j : ℕ) :
    pbCDF p Finset.univ j * pbPMF p Finset.univ (j + 1) ≤
      pbCDF p Finset.univ (j + 1) * pbPMF p Finset.univ j := by
  have hpU : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p i ∧ p i ≤ 1 := fun i _ => hp i
  have hnn : ∀ k, 0 ≤ pbPMF p Finset.univ k := pbPMF_nonneg p Finset.univ hpU
  have hcross := log_concave_cross (pbPMF p Finset.univ) hnn
    (pbPMF_support_interval p Finset.univ hpU) (fun k => (pbPMF_log_concave p Finset.univ hpU k).1)
  unfold pbCDF
  conv_rhs => rw [Finset.sum_range_succ']
  rw [Finset.sum_mul, add_mul, Finset.sum_mul]
  have h0 : 0 ≤ pbPMF p Finset.univ 0 * pbPMF p Finset.univ j := mul_nonneg (hnn 0) (hnn j)
  have hsum : ∑ i ∈ Finset.range (j + 1), pbPMF p Finset.univ i * pbPMF p Finset.univ (j + 1) ≤
      ∑ i ∈ Finset.range (j + 1), pbPMF p Finset.univ (i + 1) * pbPMF p Finset.univ j := by
    apply Finset.sum_le_sum
    intro i hi
    exact hcross i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  linarith

private lemma pbPMF_congr_set {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) (S : Finset ι)
    (h : ∀ i ∈ S, p i = q i) (j : ℕ) :
    pbPMF p S j = pbPMF q S j := by
  unfold pbPMF pbWeight
  apply Finset.sum_congr rfl
  intro A hA
  have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  congr 1
  · exact Finset.prod_congr rfl fun i hi => h i (hAS hi)
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.sdiff_subset hi)]

private lemma pbPMF_two_var {n : ℕ} (q : Fin n → ℝ) (i1 i2 : Fin n) (hne : i1 ≠ i2) (k : ℕ) :
    ∃ c0 c1 c2 : ℝ, ∀ x y : ℝ,
      pbPMF (Function.update (Function.update q i1 x) i2 y) Finset.univ k =
        c0 + c1 * (x + y) + c2 * (x * y) := by
  classical
  set S : Finset (Fin n) := (Finset.univ.erase i1).erase i2
  have hi2S : i2 ∉ S := Finset.notMem_erase i2 _
  have hi1S : i1 ∉ S := fun h => (Finset.notMem_erase i1 _) (Finset.mem_of_mem_erase h)
  have hi1_ins : i1 ∉ insert i2 S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hne, hi1S⟩
  have huniv : Finset.univ = insert i1 (insert i2 S) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_erase, true_iff]
    by_cases h1 : a = i1
    · exact Or.inl h1
    · by_cases h2 : a = i2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
  cases k with
  | zero =>
    refine ⟨pbPMF q S 0, -pbPMF q S 0, pbPMF q S 0, fun x y => ?_⟩
    set r := Function.update (Function.update q i1 x) i2 y
    have hr1 : r i1 = x := by
      dsimp [r]; rw [Function.update_of_ne hne, Function.update_self]
    have hr2 : r i2 = y := by dsimp [r]; rw [Function.update_self]
    have hrS : pbPMF r S 0 = pbPMF q S 0 := by
      apply pbPMF_congr_set
      intro a ha
      have ha2 : a ≠ i2 := (Finset.mem_erase.mp ha).1
      have ha1 : a ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
      dsimp [r]; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
    rw [huniv, pbPMF_insert_zero r _ i1 hi1_ins, pbPMF_insert_zero r S i2 hi2S, hr1, hr2, hrS]
    ring
  | succ k =>
    cases k with
    | zero =>
      refine ⟨pbPMF q S 1, pbPMF q S 0 - pbPMF q S 1, pbPMF q S 1 - 2 * pbPMF q S 0, fun x y => ?_⟩
      set r := Function.update (Function.update q i1 x) i2 y
      have hr1 : r i1 = x := by
        dsimp [r]; rw [Function.update_of_ne hne, Function.update_self]
      have hr2 : r i2 = y := by dsimp [r]; rw [Function.update_self]
      have hrS : ∀ m, pbPMF r S m = pbPMF q S m := fun m => by
        apply pbPMF_congr_set
        intro a ha
        have ha2 : a ≠ i2 := (Finset.mem_erase.mp ha).1
        have ha1 : a ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
        dsimp [r]; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
      rw [huniv, pbPMF_insert_succ r _ i1 hi1_ins, pbPMF_insert_succ r S i2 hi2S,
        pbPMF_insert_zero r S i2 hi2S, hr1, hr2, hrS 0, hrS 1]
      ring
    | succ k =>
      refine ⟨pbPMF q S (k + 2), pbPMF q S (k + 1) - pbPMF q S (k + 2),
        pbPMF q S (k + 2) - 2 * pbPMF q S (k + 1) + pbPMF q S k, fun x y => ?_⟩
      set r := Function.update (Function.update q i1 x) i2 y
      have hr1 : r i1 = x := by
        dsimp [r]; rw [Function.update_of_ne hne, Function.update_self]
      have hr2 : r i2 = y := by dsimp [r]; rw [Function.update_self]
      have hrS : ∀ m, pbPMF r S m = pbPMF q S m := fun m => by
        apply pbPMF_congr_set
        intro a ha
        have ha2 : a ≠ i2 := (Finset.mem_erase.mp ha).1
        have ha1 : a ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
        dsimp [r]; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
      rw [huniv, pbPMF_insert_succ r _ i1 hi1_ins, pbPMF_insert_succ r S i2 hi2S,
        pbPMF_insert_succ r S i2 hi2S, hr1, hr2, hrS k, hrS (k + 1), hrS (k + 2)]
      ring

private lemma pbPMF_three_valued {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1) :
    ∀ k : ℕ, pbPMF q S k =
      let d := (S.filter (fun i => q i = 1)).card
      let m := (S.filter (fun i => q i = r)).card
      if k < d then 0
      else (Nat.choose m (k - d) : ℝ) * r ^ (k - d) * (1 - r) ^ (m - (k - d)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rw [pbPMF_empty]
    cases k <;> simp
  | @insert a S ha ih =>
    have hqS : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1 :=
      fun i hi => hq i (Finset.mem_insert_of_mem hi)
    have hih := ih hqS
    set d := (S.filter (fun i => q i = 1)).card
    set m := (S.filter (fun i => q i = r)).card
    have hqa := hq a (Finset.mem_insert_self a S)
    rcases hqa with h0 | hr | h1
    · have hd : ((insert a S).filter (fun i => q i = 1)).card = d := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      have hm : ((insert a S).filter (fun i => q i = r)).card = m := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      intro k
      simp only [hd, hm]
      cases k with
      | zero => rw [pbPMF_insert_zero q S a ha, h0]; simpa using hih 0
      | succ k => rw [pbPMF_insert_succ q S a ha, h0]; simpa using hih (k + 1)
    · have hd : ((insert a S).filter (fun i => q i = 1)).card = d := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      have hm : ((insert a S).filter (fun i => q i = r)).card = m + 1 := by
        rw [Finset.filter_insert, if_pos hr, Finset.card_insert_of_notMem (by simp [ha])]
      intro k
      simp only [hd, hm]
      cases k with
      | zero =>
        rw [pbPMF_insert_zero q S a ha, hr, hih 0]
        dsimp only
        by_cases hlt : 0 < d
        · simp only [if_pos hlt, mul_zero]
        · simp only [if_neg hlt, Nat.zero_sub, pow_zero, Nat.choose_zero_right, Nat.cast_one,
            mul_one, one_mul, Nat.sub_zero, pow_succ]
          ring
      | succ k =>
        rw [pbPMF_insert_succ q S a ha, hr, hih (k + 1), hih k]
        dsimp only
        by_cases hlt1 : k + 1 < d
        · have hlt0 : k < d := by omega
          simp only [if_pos hlt1, if_pos hlt0, mul_zero, add_zero]
        · simp only [if_neg hlt1]
          by_cases hlt0 : k < d
          · have hkd : k + 1 = d := by omega
            simp only [if_pos hlt0, hkd, Nat.sub_self, pow_zero, Nat.choose_zero_right,
              Nat.cast_one, mul_one, one_mul, Nat.sub_zero, mul_zero, add_zero, pow_succ]
            ring
          · simp only [if_neg hlt0]
            set t := k - d
            have ht : k + 1 - d = t + 1 := by omega
            rw [ht]
            by_cases htm : m < t + 1
            · have h2 : Nat.choose m (t + 1) = 0 := Nat.choose_eq_zero_of_lt htm
              rw [h2]
              by_cases heq : m = t
              · rw [heq, Nat.choose_self, Nat.choose_self, Nat.sub_self, Nat.sub_self]
                simp [pow_succ]; ring
              · have h1 : Nat.choose (m + 1) (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                have h3 : Nat.choose m t = 0 := Nat.choose_eq_zero_of_lt (by omega)
                rw [h1, h3]; ring
            · have hle : t + 1 ≤ m := not_lt.mp htm
              have hsub1 : m + 1 - (t + 1) = m - t := by omega
              have hsub2 : m - t = (m - (t + 1)) + 1 := by omega
              rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ, pow_succ]
              ring
    · have hd : ((insert a S).filter (fun i => q i = 1)).card = d + 1 := by
        rw [Finset.filter_insert, if_pos h1, Finset.card_insert_of_notMem (by simp [ha])]
      have hm : ((insert a S).filter (fun i => q i = r)).card = m := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      intro k
      simp only [hd, hm]
      cases k with
      | zero => rw [pbPMF_insert_zero q S a ha, h1]; simp
      | succ k =>
        rw [pbPMF_insert_succ q S a ha, h1, hih k]
        simp [Nat.succ_sub_succ_eq_sub]

private lemma sum_three_valued {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1) :
    ∑ i ∈ S, q i =
      ((S.filter (fun i => q i = 1)).card : ℝ) +
      ((S.filter (fun i => q i = r)).card : ℝ) * r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hqS : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1 :=
      fun i hi => hq i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ih hqS]
    rcases hq a (Finset.mem_insert_self a S) with h0 | hr | h1
    · rw [Finset.filter_insert, if_neg (by linarith), Finset.filter_insert, if_neg (by linarith), h0]
      ring
    · rw [Finset.filter_insert, if_neg (by linarith), Finset.filter_insert, if_pos hr,
        Finset.card_insert_of_notMem (by simp [ha]), hr]
      push_cast; ring
    · rw [Finset.filter_insert, if_pos h1, Finset.card_insert_of_notMem (by simp [ha]),
        Finset.filter_insert, if_neg (by linarith), h1]
      push_cast; ring

private lemma continuous_pbPMF {n : ℕ} (k : ℕ) :
    Continuous (fun q : Fin n → ℝ => pbPMF q Finset.univ k) := by
  unfold pbPMF pbWeight
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun i _ => continuous_apply i
  · exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)

private lemma pbPMF_dec_of_mean_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (j : ℕ) (hmean : ∑ i, p i ≤ (j : ℝ)) :
    pbPMF p Finset.univ (j + 1) ≤ pbPMF p Finset.univ j := by
  classical
  set lam : ℝ := ∑ i, p i
  set K : Set (Fin n → ℝ) := {q | (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = lam}
  have hK_ne : K.Nonempty := ⟨p, hp, rfl⟩
  have hK_compact : IsCompact K := by
    have hcube : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {q : Fin n → ℝ | ∑ i, q i = lam} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hEq : K = (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) ∩
        {q : Fin n → ℝ | ∑ i, q i = lam} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
        Set.mem_ofPred_eq, K]
    rw [hEq]
    exact hcube.inter_right hclosed
  set F : (Fin n → ℝ) → ℝ := fun q => pbPMF q Finset.univ j - pbPMF q Finset.univ (j + 1)
  have hF_cont : Continuous F := (continuous_pbPMF j).sub (continuous_pbPMF (j + 1))
  rcases hK_compact.exists_isMinOn hK_ne hF_cont.continuousOn with ⟨q0, hq0K, hq0min⟩
  -- Among minimizers in K, maximize the number of {0, 1} coordinates
  set bdCount : (Fin n → ℝ) → ℕ := fun q =>
    (Finset.univ.filter (fun i : Fin n => q i = 0 ∨ q i = 1)).card
  have hS_ne : (∃ m : ℕ, ∃ q ∈ K, F q = F q0 ∧ bdCount q = m) :=
    ⟨bdCount q0, q0, hq0K, rfl, rfl⟩
  have hS_ub : ∀ m, (∃ q ∈ K, F q = F q0 ∧ bdCount q = m) → m ≤ n := by
    rintro m ⟨q, _, _, rfl⟩
    exact (Finset.card_le_univ _).trans (by simp)
  set P : ℕ → Prop := fun m => ∃ q ∈ K, F q = F q0 ∧ bdCount q = m
  set M := Nat.findGreatest P n
  have hPM : P M := Nat.findGreatest_spec (m := bdCount q0)
    (hS_ub _ ⟨q0, hq0K, rfl, rfl⟩) ⟨q0, hq0K, rfl, rfl⟩
  rcases hPM with ⟨qs, hqsK, hqs_eq, hqs_cnt⟩
  have hqs_min : ∀ q ∈ K, F qs ≤ F q := fun q hq => by rw [hqs_eq]; exact hq0min hq
  -- All interior coordinates of qs must be equal
  have hinter_eq : ∀ i1 i2 : Fin n,
      0 < qs i1 → qs i1 < 1 → 0 < qs i2 → qs i2 < 1 → qs i1 = qs i2 := by
    intro i1 i2 h10 h11 h20 h21
    by_contra hne_val
    have hne : i1 ≠ i2 := fun h => hne_val (congrArg qs h)
    rcases pbPMF_two_var qs i1 i2 hne j with ⟨a0, a1, a2, ha⟩
    rcases pbPMF_two_var qs i1 i2 hne (j + 1) with ⟨b0, b1, b2, hb⟩
    set B2 : ℝ := a2 - b2
    set c : ℝ := qs i1 + qs i2
    have hF_upd : ∀ x y : ℝ, x + y = c →
        F (Function.update (Function.update qs i1 x) i2 y) - F qs =
        B2 * (x * y - qs i1 * qs i2) := by
      intro x y hxy
      have hself : Function.update (Function.update qs i1 (qs i1)) i2 (qs i2) = qs := by
        simp
      have hqsF : F qs = (a0 - b0) + (a1 - b1) * c + B2 * (qs i1 * qs i2) := by
        have h1 := ha (qs i1) (qs i2)
        have h2 := hb (qs i1) (qs i2)
        rw [hself] at h1 h2
        dsimp [F, B2, c]; linarith
      have hxyF : F (Function.update (Function.update qs i1 x) i2 y) =
          (a0 - b0) + (a1 - b1) * c + B2 * (x * y) := by
        have h1 := ha x y
        have h2 := hb x y
        dsimp [F, B2]; rw [hxy] at *; linarith
      linarith
    have hupd_K : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x + y = c →
        Function.update (Function.update qs i1 x) i2 y ∈ K := by
      intro x y hx0 hx1 hy0 hy1 hxy
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi2 : i = i2
        · subst hi2; simp [hy0, hy1]
        · rw [Function.update_of_ne hi2]
          by_cases hi1 : i = i1
          · subst hi1; simp [hx0, hx1]
          · rw [Function.update_of_ne hi1]; exact hqsK.1 i
      · have hsum_diff :
            (∑ i : Fin n, Function.update (Function.update qs i1 x) i2 y i) -
              (∑ i : Fin n, qs i) = (x + y) - (qs i1 + qs i2) := by
          have h1 := Finset.add_sum_erase Finset.univ
            (Function.update (Function.update qs i1 x) i2 y) (Finset.mem_univ i2)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i2)
            (Function.update (Function.update qs i1 x) i2 y)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)
          have h3 := Finset.add_sum_erase Finset.univ qs (Finset.mem_univ i2)
          have h4 := Finset.add_sum_erase (Finset.univ.erase i2) qs
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)
          have hrest :
              ∑ i ∈ (Finset.univ.erase i2).erase i1,
                Function.update (Function.update qs i1 x) i2 y i =
              ∑ i ∈ (Finset.univ.erase i2).erase i1, qs i := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
            have hi2 : i ≠ i2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
          have hr1 : Function.update (Function.update qs i1 x) i2 y i1 = x := by
            rw [Function.update_of_ne hne, Function.update_self]
          have hr2 : Function.update (Function.update qs i1 x) i2 y i2 = y := by
            rw [Function.update_self]
          linarith
        linarith [hqsK.2]
    rcases lt_trichotomy B2 0 with hB2 | hB2 | hB2
    · -- Equalize: x = y = c / 2
      have hmem := hupd_K (c / 2) (c / 2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by ring)
      have hdiff := hF_upd (c / 2) (c / 2) (by ring)
      have hsq : 0 < (qs i1 - qs i2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_val)
      have hlt : F (Function.update (Function.update qs i1 (c / 2)) i2 (c / 2)) < F qs := by
        dsimp [c] at hdiff; nlinarith
      linarith [hqs_min _ hmem]
    · -- B2 = 0: move one to boundary {0, 1}, strictly increasing bdCount
      set x : ℝ := max 0 (c - 1)
      set y : ℝ := min 1 c
      have hxy : x + y = c := by
        dsimp [x, y]; by_cases hc : c ≤ 1
        · rw [max_eq_left (by linarith), min_eq_right hc]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have hx0 : 0 ≤ x := le_max_left _ _
      have hx1 : x ≤ 1 := max_le (by norm_num) (by linarith)
      have hy0 : 0 ≤ y := le_min (by norm_num) (by linarith)
      have hy1 : y ≤ 1 := min_le_left _ _
      have hmem := hupd_K x y hx0 hx1 hy0 hy1 hxy
      have hFeq : F (Function.update (Function.update qs i1 x) i2 y) = F q0 := by
        have := hF_upd x y hxy
        rw [hB2, zero_mul] at this
        linarith
      set q' := Function.update (Function.update qs i1 x) i2 y
      have hsub : Finset.univ.filter (fun i : Fin n => qs i = 0 ∨ qs i = 1) ⊂
          Finset.univ.filter (fun i : Fin n => q' i = 0 ∨ q' i = 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hi1 : i ≠ i1 := by rintro rfl; rcases hi with h | h <;> linarith
          have hi2 : i ≠ i2 := by rintro rfl; rcases hi with h | h <;> linarith
          dsimp [q']; rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
          exact hi
        · intro heq
          have hor : q' i1 = 0 ∨ q' i2 = 1 := by
            have hq1 : q' i1 = x := by dsimp [q']; rw [Function.update_of_ne hne, Function.update_self]
            have hq2 : q' i2 = y := by dsimp [q']; rw [Function.update_self]
            rw [hq1, hq2]; dsimp [x, y]
            by_cases hc : c ≤ 1
            · exact Or.inl (max_eq_left (by linarith))
            · exact Or.inr (min_eq_left (by linarith))
          rcases hor with h0 | h1
          · have hmem' : i1 ∈ Finset.univ.filter (fun i : Fin n => q' i = 0 ∨ q' i = 1) := by
              simp [h0]
            rw [← heq] at hmem'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
            rcases hmem' with h | h <;> linarith
          · have hmem' : i2 ∈ Finset.univ.filter (fun i : Fin n => q' i = 0 ∨ q' i = 1) := by
              simp [h1]
            rw [← heq] at hmem'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
            rcases hmem' with h | h <;> linarith
      have hgt : M < bdCount q' := by
        rw [← hqs_cnt]; exact Finset.card_lt_card hsub
      have hle : bdCount q' ≤ M :=
        Nat.le_findGreatest (hS_ub _ ⟨q', hmem, hFeq, rfl⟩) ⟨q', hmem, hFeq, rfl⟩
      omega
    · -- B2 > 0: move one to boundary {0, 1}, strictly decreasing x * y
      set x : ℝ := max 0 (c - 1)
      set y : ℝ := min 1 c
      have hxy : x + y = c := by
        dsimp [x, y]; by_cases hc : c ≤ 1
        · rw [max_eq_left (by linarith), min_eq_right hc]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have hx0 : 0 ≤ x := le_max_left _ _
      have hx1 : x ≤ 1 := max_le (by norm_num) (by linarith)
      have hy0 : 0 ≤ y := le_min (by norm_num) (by linarith)
      have hy1 : y ≤ 1 := min_le_left _ _
      have hmem := hupd_K x y hx0 hx1 hy0 hy1 hxy
      have hdiff := hF_upd x y hxy
      have hprod_lt : x * y < qs i1 * qs i2 := by
        dsimp [x, y]
        by_cases hc : c ≤ 1
        · rw [max_eq_left (by linarith), zero_mul]; exact mul_pos h10 h20
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
          dsimp [c]; nlinarith
      have hlt : F (Function.update (Function.update qs i1 x) i2 y) < F qs := by nlinarith
      linarith [hqs_min _ hmem]
  -- Now evaluate F qs ≥ 0 using three-valued representation
  have hFqs_nonneg : 0 ≤ F qs := by
    by_cases hex : ∃ i : Fin n, 0 < qs i ∧ qs i < 1
    · rcases hex with ⟨i0, hr0, hr1⟩
      set r := qs i0
      have h3 : ∀ i ∈ (Finset.univ : Finset (Fin n)), qs i = 0 ∨ qs i = r ∨ qs i = 1 := by
        intro i _
        rcases eq_or_lt_of_le (hqsK.1 i).1 with h0 | hpos
        · exact Or.inl h0.symm
        · rcases eq_or_lt_of_le (hqsK.1 i).2 with h1 | hlt
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl (hinter_eq i i0 hpos hlt hr0 hr1))
      have hpmf := pbPMF_three_valued qs Finset.univ r hr0 hr1 h3
      have hsum := sum_three_valued qs Finset.univ r hr0 hr1 h3
      set d := (Finset.univ.filter (fun i : Fin n => qs i = 1)).card
      set m := (Finset.univ.filter (fun i : Fin n => qs i = r)).card
      have hdm : (d : ℝ) + (m : ℝ) * r ≤ (j : ℝ) := by linarith [hqsK.2]
      have hd_le_j : d ≤ j := by
        have : (d : ℝ) ≤ (j : ℝ) := by nlinarith
        exact_mod_cast this
      dsimp [F]
      rw [hpmf j, hpmf (j + 1)]
      rw [if_neg (not_lt.mpr hd_le_j), if_neg (by omega : ¬ j + 1 < d)]
      set j' := j - d
      have hj'1 : j + 1 - d = j' + 1 := by omega
      rw [hj'1]
      by_cases hjm : m ≤ j'
      · have hch : Nat.choose m (j' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch]; simp; positivity
      · have hj'lt : j' < m := not_le.mp hjm
        have hmr : (m : ℝ) * r ≤ (j' : ℝ) := by
          have : (j' : ℝ) = (j : ℝ) - (d : ℝ) := by
            dsimp [j']; rw [Nat.cast_sub hd_le_j]
          linarith
        have hch : ((j' + 1 : ℕ) : ℝ) * (Nat.choose m (j' + 1) : ℝ) =
            ((m - j' : ℕ) : ℝ) * (Nat.choose m j' : ℝ) := by
          have hn : (j' + 1) * Nat.choose m (j' + 1) = (m - j') * Nat.choose m j' := by
            have := Nat.choose_succ_right_eq m j'
            linarith
          exact_mod_cast hn
        have hpow : m - j' = (m - (j' + 1)) + 1 := by omega
        have hpos_j1 : (0 : ℝ) < (j' + 1 : ℕ) := by positivity
        have hcoef : ((m - j' : ℕ) : ℝ) * r ≤ ((j' + 1 : ℕ) : ℝ) * (1 - r) := by
          rw [Nat.cast_sub (le_of_lt hj'lt)]
          push_cast; nlinarith
        have hfac : 0 ≤ (Nat.choose m j' : ℝ) * r ^ j' * (1 - r) ^ (m - (j' + 1)) := by
          have : 0 ≤ 1 - r := by linarith
          positivity
        have hmul_le : ((j' + 1 : ℕ) : ℝ) *
            ((Nat.choose m (j' + 1) : ℝ) * r ^ (j' + 1) * (1 - r) ^ (m - (j' + 1))) ≤
            ((j' + 1 : ℕ) : ℝ) *
            ((Nat.choose m j' : ℝ) * r ^ j' * (1 - r) ^ (m - j')) := by
          rw [hpow, pow_succ, pow_succ]
          have hL : ((j' + 1 : ℕ) : ℝ) *
              ((Nat.choose m (j' + 1) : ℝ) * (r ^ j' * r) * (1 - r) ^ (m - (j' + 1))) =
              (((j' + 1 : ℕ) : ℝ) * (Nat.choose m (j' + 1) : ℝ)) *
                (r ^ j' * (1 - r) ^ (m - (j' + 1)) * r) := by ring
          rw [hL, hch]
          have hL2 : ((m - j' : ℕ) : ℝ) * (Nat.choose m j' : ℝ) *
              (r ^ j' * (1 - r) ^ (m - (j' + 1)) * r) =
              (((m - j' : ℕ) : ℝ) * r) *
                ((Nat.choose m j' : ℝ) * r ^ j' * (1 - r) ^ (m - (j' + 1))) := by ring
          have hR2 : ((j' + 1 : ℕ) : ℝ) *
              ((Nat.choose m j' : ℝ) * r ^ j' * ((1 - r) ^ (m - (j' + 1)) * (1 - r))) =
              (((j' + 1 : ℕ) : ℝ) * (1 - r)) *
                ((Nat.choose m j' : ℝ) * r ^ j' * (1 - r) ^ (m - (j' + 1))) := by ring
          rw [hL2, hR2]
          exact mul_le_mul_of_nonneg_right hcoef hfac
        nlinarith
    · -- All coordinates of qs are in {0, 1}
      push Not at hex
      have h01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), qs i = 0 ∨ qs i = (1 / 2 : ℝ) ∨ qs i = 1 := by
        intro i _
        rcases eq_or_lt_of_le (hqsK.1 i).1 with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr (Or.inr (le_antisymm (hqsK.1 i).2 (hex i hpos)))
      have hpmf := pbPMF_three_valued qs Finset.univ (1 / 2) (by norm_num) (by norm_num) h01
      have hsum := sum_three_valued qs Finset.univ (1 / 2) (by norm_num) (by norm_num) h01
      set d := (Finset.univ.filter (fun i : Fin n => qs i = 1)).card
      have hm0 : (Finset.univ.filter (fun i : Fin n => qs i = (1 / 2 : ℝ))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        rcases eq_or_lt_of_le (hqsK.1 i).1 with h0 | hpos
        · linarith
        · linarith [hex i hpos]
      have hd_le_j : d ≤ j := by
        rw [hm0] at hsum; simp at hsum
        have : (d : ℝ) ≤ (j : ℝ) := by linarith [hqsK.2]
        exact_mod_cast this
      dsimp [F]
      rw [hpmf j, hpmf (j + 1)]
      simp only [hm0, if_neg (not_lt.mpr hd_le_j), if_neg (by omega : ¬ j + 1 < d)]
      have hch : Nat.choose 0 (j + 1 - d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch]; simp
  have hFp := hqs_min p ⟨hp, rfl⟩
  dsimp [F] at hFp hFqs_nonneg
  linarith

private lemma pbPMF_complement {n : ℕ} (p : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    pbPMF (fun i => 1 - p i) Finset.univ k = pbPMF p Finset.univ (n - k) := by
  unfold pbPMF
  refine Finset.sum_bij (fun A _ => Finset.univ \ A) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA.2]
  · intro A _ B _ hAB
    have := congrArg (fun s => Finset.univ \ s) hAB
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  · intro B hB
    refine ⟨Finset.univ \ B, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hB ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB.2]
      omega
    · exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)
  · intro A _
    unfold pbWeight
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A), mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by ring

theorem solution {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    Set.OrdConnected {j : ℕ | 0 < pbPMF p Finset.univ j} ∧
    (∀ j : ℕ, pbPMF p Finset.univ j * pbPMF p Finset.univ (j + 2)
        ≤ pbPMF p Finset.univ (j + 1) ^ 2 ∧
      (0 < pbPMF p Finset.univ (j + 1) →
        pbPMF p Finset.univ j * pbPMF p Finset.univ (j + 2)
          < pbPMF p Finset.univ (j + 1) ^ 2)) ∧
    ((∀ j : ℕ, j < ⌊∑ i, p i⌋₊ → pbPMF p Finset.univ j ≤ pbPMF p Finset.univ (j + 1)) ∧
      (∀ j : ℕ, ⌈∑ i, p i⌉₊ ≤ j → pbPMF p Finset.univ (j + 1) ≤ pbPMF p Finset.univ j)) ∧
    (∀ j : ℕ, pbCDF p Finset.univ j * pbPMF p Finset.univ (j + 1)
        ≤ pbCDF p Finset.univ (j + 1) * pbPMF p Finset.univ j) := by
  have hpU : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p i ∧ p i ≤ 1 := fun i _ => hp i
  refine ⟨?_, pbPMF_log_concave p Finset.univ hpU, ⟨?_, ?_⟩, pbPMF_cdf_hazard p hp⟩
  · rcases pbPMF_support_interval p Finset.univ hpU with ⟨a, b, _, hab⟩
    refine ⟨fun x hx y hy z hz => ?_⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have h1 := (hab x).mp hx
    have h2 := (hab y).mp hy
    exact (hab z).mpr ⟨le_trans h1.1 hz.1, le_trans hz.2 h2.2⟩
  · intro j hj
    have hmean_nn : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => (hp i).1
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ∑ i, p i :=
      (Nat.le_floor_iff hmean_nn).mp (Nat.succ_le_of_lt hj)
    have hsum_le : ∑ i, p i ≤ (n : ℝ) := by
      calc ∑ i : Fin n, p i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
        _ = (n : ℝ) := by simp
    have hj1_le_n : j + 1 ≤ n := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := le_trans hj_le hsum_le
      exact_mod_cast this
    set q : Fin n → ℝ := fun i => 1 - p i
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => ⟨by linarith [(hp i).2], by linarith [(hp i).1]⟩
    have hq_mean : ∑ i, q i ≤ ((n - 1 - j : ℕ) : ℝ) := by
      have hqs : ∑ i : Fin n, q i = (n : ℝ) - ∑ i, p i := by
        simp [q, Finset.sum_sub_distrib]
      rw [hqs, Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast at hj_le ⊢
      linarith
    have hdec := pbPMF_dec_of_mean_le q hq (n - 1 - j) hq_mean
    have hc1 := pbPMF_complement p (n - 1 - j + 1) (by omega)
    have hc2 := pbPMF_complement p (n - 1 - j) (by omega)
    have heq1 : n - (n - 1 - j + 1) = j := by omega
    have heq2 : n - (n - 1 - j) = j + 1 := by omega
    rw [heq1] at hc1; rw [heq2] at hc2
    dsimp [q] at hdec
    linarith
  · intro j hj
    have hmean : ∑ i, p i ≤ (j : ℝ) := Nat.ceil_le.mp hj
    exact pbPMF_dec_of_mean_le p hp j hmean
