-- Prove2me | solution 1 for OracleDistill.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:20:03.307755+00:00
-- url     : https://prove2.me/submissions/d06bdec3-840a-49b7-a96e-4519c33718e7

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder
open OracleDistill

attribute [local instance] Classical.propDecidable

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

theorem solution (n r : ℕ) (e : Bits n) (he : 2 * r < weight e) :
    ip (c2Seed n r) (zStr e *ᵥ c2Seed n r) = ((Mr n (2 * r) : ℝ) : ℂ)⁻¹ := by
  set M : ℝ := (Mr n (2 * r) : ℝ) with hM
  have hMpos : 0 < M := by
    rw [hM]; norm_cast
    unfold Mr
    apply Finset.sum_pos'
    · intro i _; exact Nat.zero_le _
    · exact ⟨0, by simp, by simp⟩
  set N : Bits n → ℝ := fun z => ∑ a : Bits n, if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0
    with hN
  set d : Bits n → ℝ := fun z => (1 + M⁻¹ * N z) / 2 ^ n with hd
  have hNlow : ∀ z, -M ≤ N z := by
    intro z
    have h1 : N z = (∑ a : Bits n, (-1 : ℝ) ^ dotB a z) -
        ∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0 := by
      rw [hN, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : 2 * r < weight a
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    have h2 : 0 ≤ ∑ a : Bits n, (-1 : ℝ) ^ dotB a z := by
      simp_rw [odChi_symm _ z, odChi_eq, odSum_psi]
      split_ifs <;> positivity
    have h3 : (∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0) ≤ M := by
      calc (∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0)
          ≤ ∑ a : Bits n, if weight a ≤ 2 * r then (1 : ℝ) else 0 := by
            apply Finset.sum_le_sum
            intro a _
            split_ifs
            · rcases neg_one_pow_eq_or ℝ (dotB a z) with h | h <;> rw [h] <;> norm_num
            · exact le_refl _
        _ = M := by
            rw [Finset.sum_boole, odCard_le]
    linarith
  have hd0 : ∀ z, 0 ≤ d z := by
    intro z
    apply div_nonneg _ (by positivity)
    have := hNlow z
    have h4 : M⁻¹ * N z ≥ M⁻¹ * (-M) := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hMpos.le)
    rw [mul_neg, inv_mul_cancel₀ hMpos.ne'] at h4
    linarith
  have hseed : ∀ z, c2Seed n r z = ((Real.sqrt (d z) : ℝ) : ℂ) := fun z => rfl
  have hterm : ∀ z, star (c2Seed n r z) * (zStr e *ᵥ c2Seed n r) z
      = (((-1 : ℝ) ^ dotB e z * d z : ℝ) : ℂ) := by
    intro z
    rw [zStr, Matrix.mulVec_diagonal, hseed]
    simp only [sgn, Complex.star_def, Complex.conj_ofReal]
    push_cast
    have : ((Real.sqrt (d z) : ℝ) : ℂ) * ((Real.sqrt (d z) : ℝ) : ℂ) = ((d z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd0 z)]
    linear_combination ((-1 : ℂ) ^ dotB e z) * this
  unfold ip
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_inv]
  congr 1
  have hesupp : odSupp e ≠ ∅ := odSupp_empty e (by omega)
  have hA : ∑ z : Bits n, (-1 : ℝ) ^ dotB e z = 0 := by
    simp_rw [odChi_eq, odSum_psi, if_neg hesupp]
  have hB : ∑ z : Bits n, (-1 : ℝ) ^ dotB e z * N z = 2 ^ n := by
    simp_rw [hN, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ a : Bits n, (∑ z : Bits n, (-1 : ℝ) ^ dotB e z *
        (if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0)) = if a = e then 2 ^ n else 0 := by
      intro a
      by_cases h : 2 * r < weight a
      · simp only [h, if_true]
        simp_rw [odChi_eq, odPsi_mul, odSum_psi]
        by_cases hae : a = e
        · subst hae; simp
        · rw [if_neg hae, if_neg]
          intro h'
          rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h'
          exact hae ((odSupp_inj _ _).mp h').symm
      · have hae : a ≠ e := by rintro rfl; exact h he
        simp [h, hae]
    simp_rw [this]
    simp
  calc ∑ z : Bits n, (-1 : ℝ) ^ dotB e z * d z
      = (∑ z : Bits n, (-1 : ℝ) ^ dotB e z + M⁻¹ * ∑ z : Bits n, (-1 : ℝ) ^ dotB e z * N z)
          / 2 ^ n := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro z _
        simp only [hd]; ring
    _ = M⁻¹ := by
        rw [hA, hB]; field_simp; ring
