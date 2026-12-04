-- Prove2me | solution 1 for PostedPriceLimits.FullRevelation.lemma_3_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:02:13.172554+00:00
-- url     : https://prove2.me/submissions/f139b1c0-5342-4cc2-b00a-bb5b7dba1c24

import Mathlib
import Definitions.hex_99.hex_4c.Def_PostedPriceLimits_FullRevelation_Prelim

open PostedPriceLimits.FullRevelation

namespace PostedPriceLimits.FullRevelation.L314

def IsConv (K : Finset ℕ) : Prop := ∀ x ∈ K, ∀ z ∈ K, ∀ y, x ≤ y → y ≤ z → y ∈ K

noncomputable def F (𝒦 : Finset (Finset ℕ)) : ℝ := ∑ K ∈ 𝒦, Real.sqrt (K.card : ℝ)

lemma piece_conv (K : Finset ℕ) (hK : IsConv K) (k : ℕ) : IsConv (geomPiece K k) := by
  intro x hx z hz y hxy hyz
  simp only [geomPiece, Finset.mem_filter] at *
  refine ⟨hK x hx.1 z hz.1 y hxy hyz, ?_⟩
  apply le_antisymm
  · rw [← hx.2]; exact Nat.log_mono_right (by omega)
  · rw [← hz.2]; exact Nat.log_mono_right (by omega)

lemma group_card (K : Finset ℕ) (i : ℕ) :
    (K.filter (fun j => Nat.log 2 (K.sup id - j + 1) = i)).card ≤ 2 ^ i := by
  have h := Finset.card_le_card_of_injOn (fun j => K.sup id - j + 1)
    (s := K.filter (fun j => Nat.log 2 (K.sup id - j + 1) = i)) (t := Finset.Ico (2 ^ i) (2 ^ (i + 1))) ?_ ?_
  · simpa [Nat.card_Ico, pow_succ, mul_two] using h
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_Ico, Set.mem_Ico]
    rw [← hj.2]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    have h1 : a ≤ K.sup id := Finset.le_sup (f := id) ha.1
    have h2 : b ≤ K.sup id := Finset.le_sup (f := id) hb.1
    simp only at hab
    omega

lemma geo (L : ℕ) : ∑ i ∈ Finset.range (L + 1), Real.sqrt ((2 : ℝ) ^ i) ≤ 4 * Real.sqrt ((2 : ℝ) ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ, Real.sqrt_mul (by positivity)]
    have hs : (4 : ℝ) / 3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.sqrt_nonneg _
    nlinarith

lemma F_geom (K : Finset ℕ) (hK : IsConv K) (hne : K.Nonempty) :
    F (geomPartition K) ≤ 5 * Real.sqrt (K.card : ℝ) := by
  set b := K.sup id
  set G : ℕ → Finset ℕ := fun i => K.filter (fun j => Nat.log 2 (b - j + 1) = i)
  set L := Nat.log 2 K.card
  have hb : b ∈ K := by
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_sup K hne id
    simpa [b, hc'] using hc
  have hsub : geomPartition K ⊆ (Finset.range (L + 1)).image G := by
    intro P hP
    simp only [geomPartition, Finset.mem_image] at hP
    obtain ⟨k, hk, rfl⟩ := hP
    refine Finset.mem_image.mpr ⟨Nat.log 2 (b - k + 1), ?_, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    have hkb : k ≤ b := Finset.le_sup (f := id) hk
    have : Finset.Icc k b ⊆ K := fun y hy => by
      rw [Finset.mem_Icc] at hy; exact hK k hk b hb y hy.1 hy.2
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    omega
  unfold F
  calc ∑ P ∈ geomPartition K, Real.sqrt (P.card : ℝ)
      ≤ ∑ P ∈ (Finset.range (L + 1)).image G, Real.sqrt (P.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (L + 1), Real.sqrt ((G i).card : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (L + 1), Real.sqrt ((2 : ℝ) ^ i) := by
        apply Finset.sum_le_sum; intro i _
        apply Real.sqrt_le_sqrt
        exact_mod_cast group_card K i
    _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ L) := geo L
    _ ≤ 5 * Real.sqrt (K.card : ℝ) := by
        have h1 : Real.sqrt ((2 : ℝ) ^ L) ≤ Real.sqrt (K.card : ℝ) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hne)
        nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ L)]

lemma sum_biUnion_le' (𝒦 : Finset (Finset ℕ)) (g : Finset ℕ → Finset (Finset ℕ))
    (f : Finset ℕ → ℝ) (hf : ∀ P, 0 ≤ f P) :
    ∑ P ∈ 𝒦.biUnion g, f P ≤ ∑ K ∈ 𝒦, ∑ P ∈ g K, f P := by
  classical
  induction 𝒦 using Finset.induction_on with
  | empty => simp
  | insert a 𝒦 ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := g a) (s₂ := 𝒦.biUnion g) (f := f)
    have h0 : 0 ≤ ∑ P ∈ g a ∩ 𝒦.biUnion g, f P := Finset.sum_nonneg (fun _ _ => hf _)
    linarith

def Good (𝒦 : Finset (Finset ℕ)) : Prop := ∀ K ∈ 𝒦, IsConv K ∧ K.Nonempty

lemma refine_good (𝒦 : Finset (Finset ℕ)) (h : Good 𝒦) : Good (refinePartition 𝒦) := by
  intro P hP
  simp only [refinePartition, Finset.mem_biUnion, geomPartition, Finset.mem_image] at hP
  obtain ⟨K, hK, k, hk, rfl⟩ := hP
  refine ⟨piece_conv K (h K hK).1 k, k, ?_⟩
  simp [geomPiece, hk]

lemma refine_F (𝒦 : Finset (Finset ℕ)) (h : Good 𝒦) : F (refinePartition 𝒦) ≤ 5 * F 𝒦 := by
  unfold refinePartition
  calc F (𝒦.biUnion geomPartition) ≤ ∑ K ∈ 𝒦, F (geomPartition K) := by
        unfold F
        exact sum_biUnion_le' _ _ _ (fun _ => Real.sqrt_nonneg _)
    _ ≤ ∑ K ∈ 𝒦, 5 * Real.sqrt (K.card : ℝ) :=
        Finset.sum_le_sum (fun K hK => F_geom K (h K hK).1 (h K hK).2)
    _ = 5 * F 𝒦 := by rw [F, Finset.mul_sum]

lemma main (κ s : ℕ) : Good (rankPartition κ s) ∧ F (rankPartition κ s) ≤ 5 ^ s * Real.sqrt κ := by
  induction s with
  | zero =>
    simp only [rankPartition, Function.iterate_zero, id, pow_zero, one_mul]
    constructor
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_singleton] at hK
      obtain ⟨rfl, hne⟩ := hK
      refine ⟨?_, hne⟩
      intro x hx z hz y h1 h2
      simp only [rankRange, Finset.mem_Icc] at *
      omega
    · unfold F
      calc _ ≤ ∑ K ∈ ({rankRange κ} : Finset (Finset ℕ)), Real.sqrt (K.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Real.sqrt_nonneg _)
        _ = Real.sqrt κ := by simp [rankRange]
  | succ s ih =>
    have e : rankPartition κ (s + 1) = refinePartition (rankPartition κ s) := by
      simp only [rankPartition, Function.iterate_succ_apply']
    rw [e]
    refine ⟨refine_good _ ih.1, ?_⟩
    calc _ ≤ 5 * F (rankPartition κ s) := refine_F _ ih.1
      _ ≤ 5 * (5 ^ s * Real.sqrt κ) := by linarith [ih.2]
      _ = 5 ^ (s + 1) * Real.sqrt κ := by ring

end PostedPriceLimits.FullRevelation.L314

open PostedPriceLimits.FullRevelation.L314 in
theorem solution (κ s : ℕ) :
    ((PostedPriceLimits.FullRevelation.rankPartition κ s).card : ℝ) ≤ 5 ^ s * Real.sqrt κ := by
  obtain ⟨hg, hF⟩ := main κ s
  refine le_trans ?_ hF
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, F]
  apply Finset.sum_le_sum
  intro K hK
  rw [Nat.cast_one, Real.one_le_sqrt]
  exact_mod_cast Finset.card_pos.mpr (hg K hK).2
