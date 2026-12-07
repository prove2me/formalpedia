-- Prove2me | solution 1 for SSNonExt.lemma_3_3_bitstrings
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:19:22.958579+00:00
-- url     : https://prove2.me/submissions/eee67034-6ebb-40a7-90ff-01ef94e18a0c

import Mathlib
import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Definitions.hex_20.hex_6b.Def_SSNonExt_Hsum
import Definitions.hex_5f.hex_ee.Def_SSNonExt_bitScheme

namespace SSNonExt

theorem sum_Omega {b : ℕ} {M : Type*} [AddCommMonoid M] (f : Key b → M) (T : Finset (V b)) :
    ∑ k ∈ Omega T, f k =
      ∑ i ∈ T, f (Branch.C, i) + ∑ i ∈ Tᶜ, (f (Branch.L, i) + f (Branch.R, i)) := by
  classical
  unfold Omega
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_image,
    Finset.sum_add_distrib, add_assoc]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; grind
  · rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; grind

theorem card_Omega {b : ℕ} (T : Finset (V b)) :
    (Omega T).card = T.card + 2 * Tᶜ.card := by
  rw [Finset.card_eq_sum_ones, sum_Omega (fun _ => (1 : ℕ))]
  simp; ring

theorem vDiff_cases {b : ℕ} (Ext : Key b → Bool) (i : V b) :
    vDiff Ext i = 1 ∨ vDiff Ext i = 3 ∨ vDiff Ext i = -1 ∨ vDiff Ext i = -3 := by
  unfold vDiff hSign
  split_ifs <;> norm_num

theorem Hsum_diff {b : ℕ} (Ext : Key b → Bool) (T : Finset (V b)) :
    Hsum Ext T - Hsum Ext Tᶜ = ∑ i ∈ T, vDiff Ext i - ∑ i ∈ Tᶜ, vDiff Ext i := by
  unfold Hsum vDiff
  rw [sum_Omega, sum_Omega, compl_compl]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem card_V {b : ℕ} (hb : 2 ≤ b) : Fintype.card (V b) = 2 ^ b := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 b (by omega)

theorem display_4_proof (b : ℕ) (hb : 2 ≤ b) (Ext : Key b → Bool) :
    (∀ i : V b, Odd (vDiff Ext i) ∧ 1 ≤ |vDiff Ext i|) ∧
      (posSet Ext)ᶜ = Finset.univ.filter (fun i => vDiff Ext i < 0) ∧
      (∀ i ∈ posSet Ext, vDiff Ext i = 1 ∨ vDiff Ext i = 3) ∧
      (∀ i ∈ (posSet Ext)ᶜ, vDiff Ext i = -1 ∨ vDiff Ext i = -3) ∧
      Hsum Ext (posSet Ext) - Hsum Ext (posSet Ext)ᶜ =
        ∑ i ∈ posSet Ext, vDiff Ext i - ∑ i ∈ (posSet Ext)ᶜ, vDiff Ext i ∧
      ∑ i ∈ posSet Ext, vDiff Ext i - ∑ i ∈ (posSet Ext)ᶜ, vDiff Ext i = ∑ i, |vDiff Ext i| ∧
      (2 : ℤ) ^ b ≤ ∑ i, |vDiff Ext i| ∧
      (Omega (posSet Ext)).card + (Omega (posSet Ext)ᶜ).card = 3 * 2 ^ b ∧
      (|(Hsum Ext (posSet Ext) : ℝ)| + |(Hsum Ext (posSet Ext)ᶜ : ℝ)|) /
          (((Omega (posSet Ext)).card : ℝ) + ((Omega (posSet Ext)ᶜ).card : ℝ)) ≤
        max (|(Hsum Ext (posSet Ext) : ℝ)| / ((Omega (posSet Ext)).card : ℝ))
          (|(Hsum Ext (posSet Ext)ᶜ : ℝ)| / ((Omega (posSet Ext)ᶜ).card : ℝ)) ∧
      ((Hsum Ext (posSet Ext) : ℝ) - (Hsum Ext (posSet Ext)ᶜ : ℝ)) / (3 * 2 ^ b) ≤
        (|(Hsum Ext (posSet Ext) : ℝ)| + |(Hsum Ext (posSet Ext)ᶜ : ℝ)|) /
          (((Omega (posSet Ext)).card : ℝ) + ((Omega (posSet Ext)ᶜ).card : ℝ)) ∧
      (1 / 3 : ℝ) ≤
        ((Hsum Ext (posSet Ext) : ℝ) - (Hsum Ext (posSet Ext)ᶜ : ℝ)) / (3 * 2 ^ b) := by
  set T := posSet Ext with hT
  have hc : ∀ i, vDiff Ext i = 1 ∨ vDiff Ext i = 3 ∨ vDiff Ext i = -1 ∨ vDiff Ext i = -3 :=
    vDiff_cases Ext
  have hmem : ∀ i, i ∈ T ↔ 0 < vDiff Ext i := by intro i; simp [hT, posSet]
  have h1 : ∀ i : V b, Odd (vDiff Ext i) ∧ 1 ≤ |vDiff Ext i| := by
    intro i
    rcases hc i with h | h | h | h <;> rw [h] <;> decide
  have h2 : Tᶜ = Finset.univ.filter (fun i => vDiff Ext i < 0) := by
    ext i; simp only [Finset.mem_compl, hmem, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc i with h | h | h | h <;> rw [h] <;> decide
  have h3 : ∀ i ∈ T, vDiff Ext i = 1 ∨ vDiff Ext i = 3 := by
    intro i hi; rw [hmem] at hi; rcases hc i with h | h | h | h <;> rw [h] at hi ⊢ <;> omega
  have h4 : ∀ i ∈ Tᶜ, vDiff Ext i = -1 ∨ vDiff Ext i = -3 := by
    intro i hi; rw [Finset.mem_compl, hmem] at hi
    rcases hc i with h | h | h | h <;> rw [h] at hi ⊢ <;> omega
  have h5 := Hsum_diff Ext T
  have h6 : ∑ i ∈ T, vDiff Ext i - ∑ i ∈ Tᶜ, vDiff Ext i = ∑ i, |vDiff Ext i| := by
    rw [← Finset.sum_add_sum_compl T (fun i => |vDiff Ext i|), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_pos ((hmem i).1 hi)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_compl, hmem] at hi
      rw [abs_of_nonpos (by omega)]
  have h7 : (2 : ℤ) ^ b ≤ ∑ i, |vDiff Ext i| := by
    have : ∑ _i : V b, (1 : ℤ) ≤ ∑ i, |vDiff Ext i| :=
      Finset.sum_le_sum fun i _ => (h1 i).2
    simpa [Finset.card_univ, card_V hb] using this
  have h8 : (Omega T).card + (Omega Tᶜ).card = 3 * 2 ^ b := by
    rw [card_Omega, card_Omega, compl_compl]
    have := Finset.card_add_card_compl T
    rw [card_V hb] at this
    omega
  have hZT : (0 : ℝ) < (Omega T).card := by
    rw [card_Omega]; have := Finset.card_add_card_compl T
    rw [card_V hb] at this
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast (by omega : 0 < T.card + 2 * Tᶜ.card)
  have hZTc : (0 : ℝ) < (Omega Tᶜ).card := by
    rw [card_Omega, compl_compl]; have := Finset.card_add_card_compl T
    rw [card_V hb] at this
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast (by omega : 0 < Tᶜ.card + 2 * T.card)
  have h8R : ((Omega T).card : ℝ) + ((Omega Tᶜ).card : ℝ) = 3 * 2 ^ b := by
    exact_mod_cast h8
  have hdiff : (2 : ℝ) ^ b ≤ (Hsum Ext T : ℝ) - (Hsum Ext Tᶜ : ℝ) := by
    have : (2 : ℤ) ^ b ≤ Hsum Ext T - Hsum Ext Tᶜ := by rw [h5, h6]; exact h7
    exact_mod_cast this
  have hB : (0 : ℝ) < 2 ^ b := by positivity
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_⟩
  · set x := |(Hsum Ext T : ℝ)|
    set y := |(Hsum Ext Tᶜ : ℝ)|
    set p := ((Omega T).card : ℝ)
    set q := ((Omega Tᶜ).card : ℝ)
    have hx : 0 ≤ x := abs_nonneg _
    have hy : 0 ≤ y := abs_nonneg _
    rw [div_le_iff₀ (by positivity)]
    rcases le_total (x / p) (y / q) with h | h
    · rw [max_eq_right h]
      have hx' : x ≤ y / q * p := (div_le_iff₀ hZT).1 h
      have : y = y / q * q := by field_simp
      nlinarith
    · rw [max_eq_left h]
      have hy' : y ≤ x / p * q := (div_le_iff₀ hZTc).1 h
      have : x = x / p * p := by field_simp
      nlinarith
  · rw [h8R]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := le_abs_self (Hsum Ext T : ℝ)
    have := neg_abs_le (Hsum Ext Tᶜ : ℝ)
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem map_apply_toReal {b : ℕ} (Ext : Key b → Bool) (T : Finset (V b)) (c : Bool) :
    (((srcP T).map Ext) c).toReal =
      (((Omega T).filter fun k => Ext k = c).card : ℝ) / ((Omega T).card : ℝ) := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, srcP,
    PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.toReal_div]
  simp

theorem tv_identity {b : ℕ} (Ext : Key b → Bool) (T : Finset (V b)) :
    TV ((srcP T).map Ext) (PMF.uniformOfFintype Bool) =
      |(Hsum Ext T : ℝ)| / (2 * ((Omega T).card : ℝ)) := by
  classical
  have hZ : (0 : ℝ) < (Omega T).card := by exact_mod_cast (Omega_nonempty T).card_pos
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Omega T) (p := fun k => Ext k = true)
  have hH : (Hsum Ext T : ℝ) = (((Omega T).filter fun k => Ext k = false).card : ℝ) -
      (((Omega T).filter fun k => Ext k = true).card : ℝ) := by
    unfold Hsum hSign
    push_cast
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp
    ring
  unfold TV IsingLTL.BeliefProp.tvDist
  rw [Fintype.sum_bool]; beta_reduce
  rw [map_apply_toReal, map_apply_toReal, hH]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool]
  have hs : (((Omega T).filter fun k => Ext k = false).card : ℝ) =
      (Omega T).card - (((Omega T).filter fun k => Ext k = true).card : ℝ) := by
    have : ((Omega T).filter fun k => ¬ Ext k = true) = (Omega T).filter fun k => Ext k = false := by
      ext k; simp
    rw [this] at hsplit
    rw [← hsplit]; push_cast; ring
  rw [hs]
  set n := (((Omega T).filter fun k => Ext k = true).card : ℝ)
  set Z := ((Omega T).card : ℝ)
  norm_num
  have e1 : n / Z - 1 / 2 = (n * 2 - Z) / (2 * Z) := by field_simp
  have e2 : (Z - n) / Z - 1 / 2 = -((n * 2 - Z) / (2 * Z)) := by field_simp; ring
  have e3 : Z - n - n = -(n * 2 - Z) := by ring
  rw [e1, e2, e3, abs_neg, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Z)]
  ring

theorem lemma_3_3_proof (b : ℕ) (hb : 2 ≤ b) (Ext : Key b → Bool) :
    ∃ T : Finset (V b),
      (1 / 6 : ℝ) ≤ TV ((srcP T).map Ext) (PMF.uniformOfFintype Bool) ∨
        (1 / 6 : ℝ) ≤ TV ((srcP Tᶜ).map Ext) (PMF.uniformOfFintype Bool) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10, h11⟩ := display_4_proof b hb Ext
  refine ⟨posSet Ext, ?_⟩
  rw [tv_identity, tv_identity]
  have hm : (1 / 3 : ℝ) ≤ max (|(Hsum Ext (posSet Ext) : ℝ)| / ((Omega (posSet Ext)).card : ℝ))
      (|(Hsum Ext (posSet Ext)ᶜ : ℝ)| / ((Omega (posSet Ext)ᶜ).card : ℝ)) :=
    h11.trans (h10.trans h9)
  rcases le_max_iff.1 hm with h | h
  · left; rw [mul_comm, ← div_div]; linarith
  · right; rw [mul_comm, ← div_div]; linarith

theorem bitP_map {b : ℕ} (ι : V b ≃ (Fin b → Bool)) (Ext : BitKey b → Bool) (T : Finset (V b)) :
    (bitP ι T).map Ext = (srcP T).map (Ext ∘ encKey ι) := by
  rw [bitP, PMF.map_comp]

end SSNonExt

open SSNonExt in
theorem solution (b : ℕ) (hb : 2 ≤ b) (ι : V b ≃ (Fin b → Bool))
    (Ext : BitKey b → Bool) :
    ∃ T : Finset (V b),
      (1 / 6 : ℝ) ≤ TV ((bitP ι T).map Ext) (PMF.uniformOfFintype Bool) ∨
        (1 / 6 : ℝ) ≤ TV ((bitP ι Tᶜ).map Ext) (PMF.uniformOfFintype Bool) := by
  simpa only [bitP_map] using lemma_3_3_proof b hb (Ext ∘ encKey ι)
