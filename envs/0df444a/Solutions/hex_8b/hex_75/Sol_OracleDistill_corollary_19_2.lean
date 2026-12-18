-- Prove2me | solution 1 for OracleDistill.corollary_19_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:52:48.808378+00:00
-- url     : https://prove2.me/submissions/536cede0-12c4-49e8-b5db-002b06096a00

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol
import Theorems.hex_dd.hex_5a.Thm_OracleDistill_lemma_19
import Theorems.hex_96.hex_7d.Thm_OracleDistill_lemma_20
import Theorems.hex_30.hex_d4.Thm_OracleDistill_lemma_21
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W42C2
noncomputable def odSg (b : Bool) : ℝ := if b then -1 else 1

noncomputable def odPsi {n : ℕ} (T : Finset (Fin n)) (z : Bits n) : ℝ :=
  ∏ i, if i ∈ T then odSg (z i) else 1

noncomputable def odSupp {n : ℕ} (a : Bits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

lemma odPsi_mul {n : ℕ} (T U : Finset (Fin n)) (z : Bits n) :
    odPsi T z * odPsi U z = odPsi (symmDiff T U) z := by
  unfold odPsi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [Finset.mem_symmDiff, hT, hU, odSg]
  split_ifs <;> norm_num

lemma odSum_psi {n : ℕ} (T : Finset (Fin n)) :
    ∑ z : Bits n, odPsi T z = if T = ∅ then (2 : ℝ) ^ n else 0 := by
  unfold odPsi
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if i ∈ T then odSg b else (1 : ℝ))).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, odSg]

lemma odChi_eq {n : ℕ} (a z : Bits n) : (-1 : ℝ) ^ dotB a z = odPsi (odSupp a) z := by
  unfold dotB odPsi odSupp
  have : ∀ i : Fin n, (if i ∈ Finset.univ.filter (fun i => a i = true) then odSg (z i) else 1)
      = if (a i && z i) = true then (-1 : ℝ) else 1 := by
    intro i
    cases h1 : a i <;> cases h2 : z i <;> simp [odSg, h1, h2]
  simp_rw [this]
  rw [Finset.prod_ite]
  simp

lemma odSupp_inj {n : ℕ} (a b : Bits n) : odSupp a = odSupp b ↔ a = b := by
  constructor
  · intro h
    funext i
    have := Finset.ext_iff.mp h i
    simp only [odSupp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; rw [h]

lemma odSupp_card {n : ℕ} (a : Bits n) : (odSupp a).card = weight a := rfl

lemma odSupp_empty {n : ℕ} (a : Bits n) (h : 0 < weight a) : odSupp a ≠ ∅ := by
  intro h'
  rw [← odSupp_card, h'] at h
  simp at h

lemma odChi_symm {n : ℕ} (a z : Bits n) : (-1 : ℝ) ^ dotB a z = (-1 : ℝ) ^ dotB z a := by
  unfold dotB
  congr 2
  ext i
  simp [Bool.and_comm]

lemma odCard_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have hc := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← hc]
  apply Finset.card_nbij' (fun a => odSupp a) (fun s i => decide (i ∈ s))
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    simp [Finset.mem_powersetCard, odSupp_card, ha]
  · intro s hs
    have hs' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)
    have hf : (Finset.univ.filter fun i => decide (i ∈ s) = true) = s := by ext i; simp
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    unfold weight
    rw [hf]; exact hs'.2
  · intro a ha
    funext i
    simp [odSupp]
  · intro s hs
    ext i
    simp [odSupp]

lemma odCard_le {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a ≤ k).card = Mr n k := by
  unfold Mr
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Bits n => weight a)
    (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [← odCard_weight (n := n) j]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    omega
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
end W42C2

namespace W42C2

lemma Mr_pos (n k : ℕ) : 0 < (Mr n k : ℝ) := by
  norm_cast; unfold Mr
  apply Finset.sum_pos'
  · intro i _; exact Nat.zero_le _
  · exact ⟨0, by simp, by simp⟩

noncomputable def NN (n r : ℕ) (z : Bits n) : ℝ :=
  ∑ a : Bits n, if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0

noncomputable def dd (n r : ℕ) (z : Bits n) : ℝ := (1 + ((Mr n (2 * r) : ℝ))⁻¹ * NN n r z) / 2 ^ n

lemma c2Seed_eq (n r : ℕ) (z : Bits n) : c2Seed n r z = ((Real.sqrt (dd n r z) : ℝ) : ℂ) := rfl

lemma NN_low (n r : ℕ) (z : Bits n) : -(Mr n (2 * r) : ℝ) ≤ NN n r z := by
  have h1 : NN n r z = (∑ a : Bits n, (-1 : ℝ) ^ dotB a z) -
      ∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0 := by
    unfold NN
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 2 * r < weight a
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have h2 : 0 ≤ ∑ a : Bits n, (-1 : ℝ) ^ dotB a z := by
    simp_rw [odChi_symm _ z, odChi_eq, odSum_psi]
    split_ifs <;> positivity
  have h3 : (∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0) ≤ Mr n (2 * r) := by
    calc (∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0)
        ≤ ∑ a : Bits n, if weight a ≤ 2 * r then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro a _
          split_ifs
          · rcases neg_one_pow_eq_or ℝ (dotB a z) with h | h <;> rw [h] <;> norm_num
          · exact le_refl _
      _ = Mr n (2 * r) := by
          rw [Finset.sum_boole, odCard_le]
  linarith

lemma dd_nonneg (n r : ℕ) (z : Bits n) : 0 ≤ dd n r z := by
  unfold dd
  apply div_nonneg _ (by positivity)
  have := NN_low n r z
  have hM := Mr_pos n (2 * r)
  have h4 : ((Mr n (2 * r) : ℝ))⁻¹ * NN n r z ≥ ((Mr n (2 * r) : ℝ))⁻¹ * (-(Mr n (2 * r) : ℝ)) :=
    mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hM.le)
  rw [mul_neg, inv_mul_cancel₀ hM.ne'] at h4
  linarith

lemma odSupp_eq_empty (n : ℕ) (c : Bits n) : odSupp c = ∅ ↔ c = zeroB n := by
  constructor
  · intro h
    funext i
    have : i ∉ odSupp c := by rw [h]; exact Finset.notMem_empty i
    simp [odSupp] at this
    simp [zeroB, this]
  · rintro rfl
    ext i; simp [odSupp, zeroB]

lemma sum_chi (n : ℕ) (c : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB c z = if c = zeroB n then (2 : ℝ) ^ n else 0 := by
  simp_rw [odChi_eq, odSum_psi]
  by_cases h : c = zeroB n
  · rw [if_pos ((odSupp_eq_empty n c).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((odSupp_eq_empty n c).mp h')), if_neg h]

lemma sum_chi_NN (n r : ℕ) (c : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * NN n r z = if 2 * r < weight c then (2 : ℝ) ^ n else 0 := by
  unfold NN
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : Bits n, (∑ z : Bits n, (-1 : ℝ) ^ dotB c z *
      (if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0)) =
        if a = c ∧ 2 * r < weight c then 2 ^ n else 0 := by
    intro a
    by_cases h : 2 * r < weight a
    · simp only [h, if_true]
      simp_rw [odChi_eq, odPsi_mul, odSum_psi]
      by_cases hae : a = c
      · subst hae; simp [h]
      · rw [if_neg (show ¬ (a = c ∧ 2 * r < weight c) from fun h' => hae h'.1), if_neg]
        intro h'
        rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h'
        exact hae ((odSupp_inj _ _).mp h').symm
    · have : ¬ (a = c ∧ 2 * r < weight c) := by rintro ⟨rfl, h'⟩; exact h h'
      simp [h, this]
  simp_rw [this]
  by_cases hc : 2 * r < weight c
  · simp [hc]
  · simp [hc]

lemma sum_chi_dd (n r : ℕ) (c : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * dd n r z =
      (if c = zeroB n then 1 else 0) + (if 2 * r < weight c then ((Mr n (2 * r) : ℝ))⁻¹ else 0) := by
  have e : ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * dd n r z =
      (∑ z : Bits n, (-1 : ℝ) ^ dotB c z + ((Mr n (2 * r) : ℝ))⁻¹ *
        ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * NN n r z) / 2 ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp only [dd]; ring
  rw [e, sum_chi, sum_chi_NN]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [add_div, mul_div_assoc]
  congr 1
  · split_ifs <;> simp [h2]
  · split_ifs <;> simp [h2]

lemma ip_c2 (n r : ℕ) (c : Bits n) :
    ip (c2Seed n r) (zStr c *ᵥ c2Seed n r) =
      (((if c = zeroB n then 1 else 0) +
        (if 2 * r < weight c then ((Mr n (2 * r) : ℝ))⁻¹ else 0) : ℝ) : ℂ) := by
  have hterm : ∀ z, star (c2Seed n r z) * (zStr c *ᵥ c2Seed n r) z
      = (((-1 : ℝ) ^ dotB c z * dd n r z : ℝ) : ℂ) := by
    intro z
    rw [zStr, Matrix.mulVec_diagonal, c2Seed_eq]
    simp only [sgn, Complex.star_def, Complex.conj_ofReal]
    push_cast
    have : ((Real.sqrt (dd n r z) : ℝ) : ℂ) * ((Real.sqrt (dd n r z) : ℝ) : ℂ) =
        ((dd n r z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dd_nonneg n r z)]
    linear_combination ((-1 : ℂ) ^ dotB c z) * this
  unfold ip
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, sum_chi_dd]

end W42C2

namespace W42C2

lemma norm_c2_sq (n r : ℕ) (z : Bits n) : ‖c2Seed n r z‖ ^ 2 = dd n r z := by
  rw [c2Seed_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (dd_nonneg n r z)]

lemma c2_unit (n r : ℕ) : IsUnitVec (c2Seed n r) := by
  unfold IsUnitVec
  simp_rw [norm_c2_sq]
  have h := sum_chi_dd n r (zeroB n)
  have hw : ¬ 2 * r < weight (zeroB n) := by simp [weight, zeroB]
  simp only [if_true, hw, if_false, add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl; intro z _
  simp [dotB, zeroB]

lemma weight_xor_le' {k : ℕ} (a b : Bits k) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight xorB
  calc (Finset.univ.filter fun i => xor (a i) (b i) = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases a i <;> cases b i <;> simp
    _ ≤ _ := Finset.card_union_le _ _

lemma zStr_mul' {k : ℕ} (a b : Bits k) : zStr a * zStr b = zStr (xorB a b) := by
  unfold zStr
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext z
  unfold sgn dotB xorB
  rw [← pow_add]
  rw [← Finset.card_union_add_card_inter]
  have h1 : (Finset.univ.filter fun i => (a i && z i) = true) ∪
      (Finset.univ.filter fun i => (b i && z i) = true) =
      (Finset.univ.filter fun i => (xor (a i) (b i) && z i) = true) ∪
        ((Finset.univ.filter fun i => (a i && z i) = true) ∩
          (Finset.univ.filter fun i => (b i && z i) = true)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    cases a i <;> cases b i <;> cases z i <;> simp
  have h2 : Disjoint (Finset.univ.filter fun i => (xor (a i) (b i) && z i) = true)
      ((Finset.univ.filter fun i => (a i && z i) = true) ∩
        (Finset.univ.filter fun i => (b i && z i) = true)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hi hi'
    revert hi hi'
    cases a i <;> cases b i <;> cases z i <;> simp
  rw [h1, Finset.card_union_of_disjoint h2, add_assoc, ← two_mul, pow_add, pow_mul]
  simp

lemma xorB_eq_zero' {k : ℕ} (a b : Bits k) : xorB a b = zeroB k ↔ a = b := by
  constructor
  · intro h; funext i; have := congrFun h i
    unfold xorB zeroB at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · rintro rfl; funext i; unfold xorB zeroB; cases a i <;> rfl

lemma c2_EOC (n r : ℕ) : EOC (c2Seed n r) r := by
  intro a b ha hb
  rw [zStr_mul', ip_c2]
  have hw : ¬ 2 * r < weight (xorB a b) := by
    have := weight_xor_le' a b; omega
  simp only [hw, if_false, add_zero]
  by_cases hab : a = b
  · rw [if_pos ((xorB_eq_zero' a b).mpr hab), if_pos hab]; simp
  · rw [if_neg (fun h => hab ((xorB_eq_zero' a b).mp h)), if_neg hab]; simp

lemma NN_zero (n r : ℕ) : NN n r (zeroB n) = 2 ^ n - (Mr n (2 * r) : ℝ) := by
  unfold NN
  have h1 : ∀ a : Bits n, (if 2 * r < weight a then (-1 : ℝ) ^ dotB a (zeroB n) else 0) =
      1 - (if weight a ≤ 2 * r then 1 else 0) := by
    intro a
    have : dotB a (zeroB n) = 0 := by simp [dotB, zeroB]
    rw [this, pow_zero]
    by_cases h : 2 * r < weight a
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, odCard_le]
  simp

lemma c2_matched (n r : ℕ) : matchedPower (c2Seed n r) = ((Mr n (2 * r) : ℝ))⁻¹ := by
  unfold matchedPower
  rw [norm_c2_sq]
  unfold dd
  rw [NN_zero]
  have hM := Mr_pos n (2 * r)
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

lemma c2_matched_pos (n r : ℕ) : 0 < matchedPower (c2Seed n r) := by
  rw [c2_matched]; exact inv_pos.mpr (Mr_pos n (2 * r))

lemma bDecay_c2_ge (n r rseq : ℕ) :
    ((Real.logb 2 (Mr n (2 * r)) / n : ℝ) : EReal) ≤ bDecay (c2Seed n r) r rseq := by
  unfold bDecay
  simp only
  split_ifs with hS hM
  · exfalso
    obtain ⟨a, ha⟩ := hS
    have hval : ∀ b ∈ Finset.univ.filter (fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rseq) n),
        ‖ip (c2Seed n r) (zStr b *ᵥ c2Seed n r)‖ = ((Mr n (2 * r) : ℝ))⁻¹ := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hb0 : b ≠ zeroB n := by
        rintro rfl; simp [weight, zeroB] at hb
      rw [ip_c2, if_neg hb0, if_pos hb.1, zero_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Mr_pos n (2 * r)))]
    have := Finset.le_sup' (fun b => ‖ip (c2Seed n r) (zStr b *ᵥ c2Seed n r)‖) ha
    rw [hM, hval a ha] at this
    have := inv_pos.mpr (Mr_pos n (2 * r))
    linarith
  · have hval : ∀ b ∈ Finset.univ.filter (fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rseq) n),
        ‖ip (c2Seed n r) (zStr b *ᵥ c2Seed n r)‖ = ((Mr n (2 * r) : ℝ))⁻¹ := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hb0 : b ≠ zeroB n := by
        rintro rfl; simp [weight, zeroB] at hb
      rw [ip_c2, if_neg hb0, if_pos hb.1, zero_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Mr_pos n (2 * r)))]
    have hsup : (Finset.univ.filter (fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rseq) n)).sup' hS
        (fun b => ‖ip (c2Seed n r) (zStr b *ᵥ c2Seed n r)‖) = ((Mr n (2 * r) : ℝ))⁻¹ := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun b hb => le_of_eq (hval b hb))
      · obtain ⟨a, ha⟩ := hS
        rw [← hval a ha]
        exact Finset.le_sup' (fun b => ‖ip (c2Seed n r) (zStr b *ᵥ c2Seed n r)‖) ha
    rw [hsup, Real.logb_inv, neg_neg]
  · exact le_top

end W42C2

namespace W42C2

lemma two_mul_ereal_ge (x : EReal) (c : ℝ) (h : (c : EReal) ≤ x) :
    ((2 * c : ℝ) : EReal) ≤ 2 * x := by
  by_cases hx : x = ⊤
  · rw [hx, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
      EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_top
  · have hxb : x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) h
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, (y : EReal) = x := ⟨x.toReal, EReal.coe_toReal hx hxb⟩
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (by have := EReal.coe_le_coe_iff.mp h; linarith)

lemma two_floor_le (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) (n : ℕ) :
    ((2 * ⌊α * n⌋₊ : ℕ) : ℝ) ≤ 2 * α * n := by
  push_cast
  have := Nat.floor_le (by positivity : (0 : ℝ) ≤ α * n)
  linarith

lemma two_floor_le_n (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) (n : ℕ) : 2 * ⌊α * n⌋₊ ≤ n := by
  have h := two_floor_le α hα0 hα1 n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have : ((2 * ⌊α * n⌋₊ : ℕ) : ℝ) ≤ n := by nlinarith
  exact_mod_cast this

lemma limsup_eta (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    limsup (fun n : ℕ => ((Real.logb 2 (1 / matchedPower (c2Seed n ⌊α * n⌋₊)) / n : ℝ) : EReal))
      atTop ≤ ((H2 (2 * α) : ℝ) : EReal) := by
  refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply EReal.coe_le_coe_iff.mpr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [c2_matched, one_div, inv_inv]
  have hM := Mr_pos n (2 * ⌊α * n⌋₊)
  have h4 := (lemma_4 n hn).2.1 (2 * α) (by linarith) (by linarith) (2 * ⌊α * n⌋₊)
    (by have := two_floor_le α hα0 hα1 n; linarith)
  have hlog : Real.logb 2 (Mr n (2 * ⌊α * n⌋₊)) ≤ n * H2 (2 * α) := by
    calc Real.logb 2 (Mr n (2 * ⌊α * n⌋₊)) ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * H2 (2 * α))) :=
          Real.logb_le_logb_of_le (by norm_num) hM h4
      _ = n * H2 (2 * α) := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [div_le_iff₀ hn']
  linarith

lemma logb_succ_div_tendsto :
    Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h3 := (h.comp h2).div_const (Real.log 2)
  rw [zero_div] at h3
  apply h3.congr
  intro n
  simp only [Function.comp, pow_one, one_mul, Real.logb]
  rw [show ((n : ℝ) + 1 + -1) = n by ring]
  ring

lemma H2_floor_tendsto (α : ℝ) (hα0 : 0 < α) :
    Tendsto (fun n : ℕ => H2 (2 * (⌊α * n⌋₊ : ℝ) / n)) atTop (𝓝 (H2 (2 * α))) := by
  have h1 : Tendsto (fun n : ℕ => (⌊α * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα0.le).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2 * ((⌊α * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 (2 * α)) :=
    h1.const_mul 2
  have hc : Continuous H2 := by
    unfold H2; exact Real.binEntropy_continuous.div_const _
  have h3 := (hc.tendsto (2 * α)).comp h2
  apply h3.congr
  intro n
  simp only [Function.comp]
  congr 1
  ring

lemma liminf_b (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    ((2 * H2 (2 * α) : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      2 * bDecay (c2Seed n ⌊α * n⌋₊) ⌊α * n⌋₊ ⌊αseq * n⌋₊) atTop := by
  set v : ℕ → ℝ := fun n => 2 * (H2 (2 * (⌊α * n⌋₊ : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) / n)
    with hv
  have hvt : Tendsto v atTop (𝓝 (2 * H2 (2 * α))) := by
    have := ((H2_floor_tendsto α hα0).sub logb_succ_div_tendsto).const_mul 2
    rw [sub_zero] at this
    exact this
  have hvE : Tendsto (fun n => ((v n : ℝ) : EReal)) atTop (𝓝 ((2 * H2 (2 * α) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hvt
  rw [← hvE.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply two_mul_ereal_ge
  refine le_trans ?_ (bDecay_c2_ge n ⌊α * n⌋₊ ⌊αseq * n⌋₊)
  apply EReal.coe_le_coe_iff.mpr
  -- logb M ≥ n H(2r/n) - logb (n+1)
  have hw := two_floor_le_n α hα0 hα1 n
  have h4 := (lemma_4 n hn).1 (2 * ⌊α * n⌋₊) hw
  have hC : ((n.choose (2 * ⌊α * n⌋₊) : ℕ) : ℝ) ≤ Mr n (2 * ⌊α * n⌋₊) := by
    unfold Mr
    have := Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.self_mem_range_succ (2 * ⌊α * n⌋₊))
    push_cast
    exact this
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * H2 (((2 * ⌊α * n⌋₊ : ℕ) : ℝ) / n)) / (n + 1) := by positivity
  have hlog : (n : ℝ) * H2 (((2 * ⌊α * n⌋₊ : ℕ) : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) ≤
      Real.logb 2 (Mr n (2 * ⌊α * n⌋₊)) := by
    calc (n : ℝ) * H2 (((2 * ⌊α * n⌋₊ : ℕ) : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1)
        = Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * H2 (((2 * ⌊α * n⌋₊ : ℕ) : ℝ) / n)) / (n + 1)) := by
          rw [Real.logb_div (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (Mr n (2 * ⌊α * n⌋₊)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos (h4.trans hC)
  have e : ((2 * ⌊α * n⌋₊ : ℕ) : ℝ) / n = 2 * (⌊α * n⌋₊ : ℝ) / n := by push_cast; ring
  rw [e] at hlog
  rw [le_div_iff₀ hn']
  have : (H2 (2 * (⌊α * n⌋₊ : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) / n) * n =
      n * H2 (2 * (⌊α * n⌋₊ : ℝ) / n) - Real.logb 2 ((n : ℝ) + 1) := by
    field_simp
  linarith

end W42C2

namespace W42C2

lemma decayRate_nonneg (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) : 0 ≤ ν := by
  have h : (0 : EReal) ≤ decayRate ϵ := by
    unfold decayRate
    refine Filter.le_limsup_of_frequently_le ?_
    apply Filter.Frequently.of_forall
    intro n
    apply EReal.coe_nonneg.mpr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ (hϵ n).1]
    exact (hϵ n).2.le
  rw [hν] at h
  exact EReal.coe_nonneg.mp h

lemma H2_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 0 < H2 x :=
  div_pos (Real.binEntropy_pos h0 h1) (Real.log_pos (by norm_num))

lemma H2_lt_one (x : ℝ) (hx : x ≠ 1 / 2) : H2 x < 1 := by
  unfold H2
  rw [div_lt_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_lt_log_two.mpr (by rw [← one_div]; exact hx)

theorem main_c19_2 (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    (hαs : (α < αseq ∧ αseq ≤ 1 / 2) ∨ (αseq = 1 ∧ α < 1 / 4)) (ϵ : ℕ → ℝ)
    (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ)
    (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < p2th α αseq ν) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (ord : List (Bits n)), AdmissibleOrder n (Nat.floor (αseq * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c2Seed n (Nat.floor (α * n))) ord p (ϵ n) (iidDepolOracle p f) -
            boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c2Seed n (Nat.floor (α * n)))) (m n) (ϵ n) ≤
        2 * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 *
          (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) * Real.log (12 * (m n) / ϵ n))) ∧
    (∃! q : ℝ, q ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν q) ∧
    ThrSolves α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν (p2th α αseq ν) := by
  have hν0 := decayRate_nonneg ϵ hϵ ν hν
  have hh : 0 < H2 (2 * α) := H2_pos _ (by linarith) (by linarith)
  have hB : 0 ≤ 2 * H2 (2 * α) := by linarith
  have hcond : (0 < α ∧ α < αseq ∧ αseq ≤ 1 / 2) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ αseq = 1 ∧ 2 * H2 (2 * α) - 1 < H2 (2 * α) + ν) := by
    rcases hαs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨hα0, h1, h2⟩
    · right
      refine ⟨hα0, by linarith, h1, ?_⟩
      have : H2 (2 * α) < 1 := H2_lt_one _ (by intro h; linarith)
      linarith
  obtain ⟨huniq, -, hthr, -⟩ :=
    lemma_20 α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν hh hB hν0 hcond
  refine ⟨?_, huniq, hthr⟩
  have hαseq : α < αseq ∧ αseq ≤ 1 := by
    rcases hαs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  obtain ⟨n₀, hn₀⟩ := lemma_21 α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν hh hB hcond ϵ hϵ hν m hm1 hm
    (fun n => c2Seed n ⌊α * n⌋₊) (fun n => c2_EOC n _) (fun n => c2_matched_pos n _)
    (limsup_eta α hα0 hα1) (liminf_b α αseq hα0 hα1) p hp0 hp
  refine ⟨max (max n₀ 1) (Nat.ceil (1 / (αseq - α))), fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnc : 1 / (αseq - α) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  obtain ⟨hp34, hpeff, h35⟩ := hn₀ n hn0
  refine ⟨fun ord hord f => ?_, ?_⟩
  · exact lemma_19 (hm1 n) α αseq hα0 (by linarith) hαseq.1 hαseq.2 hnc (c2Seed n ⌊α * n⌋₊)
      (c2_unit n _) (c2_EOC n _) (c2_matched_pos n _) (ϵ n) (hϵ n).1 p hp0 hp34 hpeff h35 ord
      hord f
  · unfold Liid
    apply Nat.mul_le_mul_left
    apply Nat.ceil_mono
    unfold L0iid
    rw [c2_matched, one_div, inv_inv]
    have hM4 := (lemma_4 n hn1).2.1 (2 * α) (by linarith) (by linarith) (2 * ⌊α * n⌋₊)
      (by have := two_floor_le α hα0 hα1 n; linarith)
    have hc : 0 ≤ 16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 := by
      have : 0 ≤ 3 - 2 * (2 * p / 3) := by linarith
      positivity
    have hlog : 0 ≤ Real.log (12 * (m n) / ϵ n) := by
      apply Real.log_nonneg
      have hm' : (1 : ℝ) ≤ m n := by exact_mod_cast hm1 n
      rw [le_div_iff₀ (hϵ n).1]
      nlinarith [(hϵ n).2]
    have := mul_le_mul_of_nonneg_left hM4 hc
    have := mul_le_mul_of_nonneg_right this hlog
    linarith

end W42C2

/-- **Corollary 19.2** (Distillation under i.i.d. depolarizing noise via Construction 2;
arXiv:2609.31596v1, Corollary 19.2, p. 58). For constants `0 < α ≤ 1/4` and either
`α < α_seq ≤ 1/2`, or `α_seq = 1` and `α < 1/4`, any precision `ϵ(n) ∈ (0,1)` with finite decay rate
`ν`, any `m` with `log₂ m = o(n)`, any constant `p < p^(2)_th(α, α_seq, ν)` and all sufficiently
large `n`, the two-stage protocol with the query states of Construction 2, the sequential recovery
with `r_seq = ⌊α_seq n⌋` and `L` of (C34) distills `Õ^iid_F` into `O_F` with precision `ϵ` and query
complexity `T_OD = 2⌈(16(3 − 2p_t)/(1 − 2p_t)²) N^{H(2α)} ln(12m/ϵ)⌉` (C47). The threshold
`p^(2)_th(α, α_seq, ν)` is the unique solution of `min{2H(2α) + E₀, D(α_seq‖p_eff)} = H(2α) + ν`
with `p_eff < α_seq` (C48).
Reading: the query complexity `2L` of the protocol is at most (C47). Encoded: `p ≥ 0`, `ν` real,
`m(n) ≥ 1`; every admissible test order. -/
theorem solution (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    (hαs : (α < αseq ∧ αseq ≤ 1 / 2) ∨ (αseq = 1 ∧ α < 1 / 4)) (ϵ : ℕ → ℝ)
    (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ)
    (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < p2th α αseq ν) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (ord : List (Bits n)), AdmissibleOrder n (Nat.floor (αseq * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c2Seed n (Nat.floor (α * n))) ord p (ϵ n) (iidDepolOracle p f) -
            boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c2Seed n (Nat.floor (α * n)))) (m n) (ϵ n) ≤
        2 * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 *
          (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) * Real.log (12 * (m n) / ϵ n))) ∧
    (∃! q : ℝ, q ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν q) ∧
    ThrSolves α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν (p2th α αseq ν) :=
  W42C2.main_c19_2 α αseq hα0 hα1 hαs ϵ hϵ ν hν m hm1 hm p hp0 hp
