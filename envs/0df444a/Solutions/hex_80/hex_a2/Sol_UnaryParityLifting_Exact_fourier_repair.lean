-- Prove2me | solution 1 for UnaryParityLifting.Exact.fourier_repair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:02.746454+00:00
-- url     : https://prove2.me/submissions/ecdd39bb-9ccd-4de8-b45f-544c4e1e06d8

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff
import Theorems.hex_27.hex_9a.Thm_UnaryParityLifting_Exact_Aux_multilinear_eq_of_cube_eq
import Theorems.hex_6a.hex_c6.Thm_UnaryParityLifting_Exact_Aux_junta_representation
import Theorems.hex_53.hex_40.Thm_UnaryParityLifting_Exact_Aux_conical_combination
import Theorems.hex_30.hex_1c.Thm_UnaryParityLifting_Exact_Aux_conical_polynomial_basics
import Theorems.hex_4b.hex_f0.Thm_UnaryParityLifting_Exact_Aux_fourier_inversion_real
import Theorems.hex_64.hex_ec.Thm_UnaryParityLifting_Exact_Aux_fourierCoeff_walsh
import Theorems.hex_ac.hex_78.Thm_UnaryParityLifting_Exact_Aux_fourierCoeff_eq_zero_of_indep

open UnaryParityLifting.Exact FourierEntropyApprox

namespace REPAux

lemma fourierCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ)
    (S : Finset (Fin n)) :
    FourierEntropyApprox.fourierCoeff (fun z => ∑ i ∈ s, f i z) S = ∑ i ∈ s, FourierEntropyApprox.fourierCoeff (f i) S := by
  unfold FourierEntropyApprox.fourierCoeff avg
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

lemma abs_walsh {n : ℕ} (U : Finset (Fin n)) (z : Cube n) : |walsh U z| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold spin; split_ifs <;> simp

lemma sum_walsh {n : ℕ} (U : Finset (Fin n)) :
    ∑ x : Cube n, walsh U x = (2 : ℝ) ^ n * (if U = ∅ then 1 else 0) := by
  have h := UnaryParityLifting.Exact.Aux.fourierCoeff_walsh U ∅
  unfold FourierEntropyApprox.fourierCoeff avg at h
  have hw : ∀ x : Cube n, walsh (∅ : Finset (Fin n)) x = 1 := by
    intro x; simp [walsh]
  simp only [hw, RCLike.ofReal_one, mul_one] at h
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← h]
  field_simp

end REPAux

open REPAux in
theorem solution (N R : ℕ) (hR : 1 ≤ R) (hRN : R ≤ N)
    (E : MvPolynomial (Fin N) ℝ) (hE : Multilinear E) (hdeg : E.totalDegree ≤ R) :
    let K := FourierEntropyApprox.spectralNorm (fun z : Fin N → Bool => MvPolynomial.eval (fun i => realBit (z i)) E)
    ∃ J : ConicalRepresentation (Fin N),
      J.DegreeLE R ∧ J.mass ≤ (2 : ℝ) ^ R * K ∧
      J.polynomial = E + MvPolynomial.C K := by
  intro K
  set e : Cube N → ℝ := fun z => MvPolynomial.eval (fun i => realBit (z i)) E with he
  set a : Finset (Fin N) → ℝ := fun U => FourierEntropyApprox.fourierCoeff e U with ha
  have hK : K = ∑ U, |a U| := rfl
  -- high coefficients vanish
  have hvan : ∀ U : Finset (Fin N), R < U.card → a U = 0 := by
    intro U hU
    have hexp : e = fun z => ∑ d ∈ E.support,
        MvPolynomial.coeff d E * ∏ i ∈ d.support, realBit (z i) ^ d i := by
      funext z; simp only [he]; rw [MvPolynomial.eval_eq]
    simp only [ha]
    rw [hexp, fourierCoeff_sum]
    apply Finset.sum_eq_zero
    intro d hd
    have hcard : d.support.card ≤ R := by
      have h1 := MvPolynomial.le_totalDegree hd
      have h2 : d.support.card ≤ d.sum (fun _ e => e) := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      omega
    obtain ⟨i, hiU, hid⟩ : ∃ i ∈ U, i ∉ d.support := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (show U ⊆ d.support from hcon)
      omega
    apply UnaryParityLifting.Exact.Aux.fourierCoeff_eq_zero_of_indep _ U i hiU
    intro z
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := fun h => hid (h ▸ hj)
    rw [Function.update_of_ne this]
  -- the pieces
  set f : Finset (Fin N) → Cube N → ℝ := fun U z => a U * walsh U z + |a U| with hf
  have hfnn : ∀ U z, 0 ≤ f U z := by
    intro U z
    simp only [hf]
    have h1 : |a U * walsh U z| = |a U| := by rw [abs_mul, abs_walsh, mul_one]
    have := neg_abs_le (a U * walsh U z)
    linarith
  have hfdep : ∀ U (x y : Cube N), (∀ v ∈ U, x v = y v) → f U x = f U y := by
    intro U x y hxy
    simp only [hf, walsh]
    congr 2
    exact Finset.prod_congr rfl (fun i hi => by rw [hxy i hi])
  choose JU hJdeg hJval hJmass using fun U =>
    UnaryParityLifting.Exact.Aux.junta_representation U (f U) (hfnn U) (hfdep U)
  have hmassU : ∀ U : Finset (Fin N), U.card ≤ R → (JU U).mass ≤ (2 : ℝ) ^ R * |a U| := by
    intro U hU
    have h := hJmass U
    simp only [Fintype.card_fin] at h
    have hsum : ∑ x, f U x = a U * ((2 : ℝ) ^ N * (if U = ∅ then 1 else 0)) +
        (2 : ℝ) ^ N * |a U| := by
      simp only [hf]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_walsh]
      simp [Finset.card_univ, Fintype.card_bool]
    rw [hsum] at h
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hm : (JU U).mass = (2 : ℝ) ^ U.card * (a U * (if U = ∅ then 1 else 0) + |a U|) := by
      apply mul_right_cancel₀ (ne_of_gt h2N)
      rw [h]; ring
    rw [hm]
    have hpow : (2 : ℝ) ^ U.card ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hU
    have habs := abs_nonneg (a U)
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [if_true, Finset.card_empty, pow_zero, one_mul, mul_one]
      have h2R : (2 : ℝ) ≤ (2 : ℝ) ^ R := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hR
      have := le_abs_self (a ∅)
      nlinarith
    · simp only [hU0, if_false, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right hpow habs
  set s : Finset (Finset (Fin N)) := Finset.univ.filter (fun U => U.card ≤ R) with hs
  obtain ⟨J, hJv, hJm, hJd, hJp⟩ :=
    UnaryParityLifting.Exact.Aux.conical_combination s (fun _ => (1 : NNReal)) JU
  have hval : ∀ x, J.value x = e x + K := by
    intro x
    rw [hJv]
    simp only [NNReal.coe_one, one_mul, hJval]
    simp only [hf]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ U ∈ s, a U * walsh U x = ∑ U, a U * walsh U x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro U _ hU
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hU
      rw [hvan U hU, zero_mul]
    have h2 : ∑ U ∈ s, |a U| = ∑ U, |a U| := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro U _ hU
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hU
      rw [hvan U hU, abs_zero]
    rw [h1, h2, ← hK]
    have hinv := (UnaryParityLifting.Exact.Aux.fourier_inversion_real e x).1
    rw [hinv]
  refine ⟨J, ?_, ?_, ?_⟩
  · apply hJd R
    intro U hU _ t ht
    have := hJdeg U t ht
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    omega
  · rw [hJm]
    simp only [NNReal.coe_one, one_mul]
    calc ∑ U ∈ s, (JU U).mass ≤ ∑ U ∈ s, (2 : ℝ) ^ R * |a U| := by
          apply Finset.sum_le_sum
          intro U hU
          simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact hmassU U hU
      _ ≤ ∑ U, (2 : ℝ) ^ R * |a U| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro U _ _; positivity
      _ = (2 : ℝ) ^ R * K := by rw [← Finset.mul_sum, hK]
  · apply UnaryParityLifting.Exact.Aux.multilinear_eq_of_cube_eq
    · exact (UnaryParityLifting.Exact.Aux.conical_polynomial_basics J).1
    · intro d hd v
      have hd' := MvPolynomial.support_add hd
      rcases Finset.mem_union.mp hd' with h | h
      · exact hE d h v
      · rw [MvPolynomial.support_C] at h
        split_ifs at h
        · simp at h
        · rw [Finset.mem_singleton] at h; subst h; simp
    · intro x
      rw [((UnaryParityLifting.Exact.Aux.conical_polynomial_basics J).2.2 x).1, hval]
      simp [he]
