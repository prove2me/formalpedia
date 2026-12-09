-- Prove2me | solution 1 for QCapNoEncoding.example_high_entropy
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:51:42.443837+00:00
-- url     : https://prove2.me/submissions/d183f53e-e290-423f-8433-bb28fe2f8762

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace ExampleHighEntropyProof

private lemma proj_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma proj_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma proj_mul_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext i j
  simp only [proj, Matrix.mul_apply, dotProduct, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]

private lemma real_smul_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (c : ℝ) :
    ((c : ℂ) • P).IsHermitian := by
  change ((c : ℂ) • P)ᴴ = (c : ℂ) • P
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hP.eq]

private lemma cfc_of_two_ortho_proj {ι : Type} [Fintype ι] [DecidableEq ι]
    (P₀ P₁ : Matrix ι ι ℂ) (hP₀H : P₀.IsHermitian) (hP₁H : P₁.IsHermitian)
    (hP₀ : P₀ * P₀ = P₀) (hP₁ : P₁ * P₁ = P₁) (hP₀₁ : P₀ * P₁ = 0)
    (c₀ c₁ : ℝ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f ((c₀ : ℂ) • P₀ + (c₁ : ℂ) • P₁) =
      (f c₀ : ℂ) • P₀ + (f c₁ : ℂ) • P₁ := by
  set ρ : Matrix ι ι ℂ := (c₀ : ℂ) • P₀ + (c₁ : ℂ) • P₁
  set M : Matrix ι ι ℂ := (f c₀ : ℂ) • P₀ + (f c₁ : ℂ) • P₁
  have hP₁₀ : P₁ * P₀ = 0 := by
    have := congr_arg Matrix.conjTranspose hP₀₁
    simpa [Matrix.conjTranspose_mul, hP₀H.eq, hP₁H.eq] using this
  have hρH : ρ.IsHermitian :=
    (real_smul_isHermitian hP₀H c₀).add (real_smul_isHermitian hP₁H c₁)
  have hP₀ρ : P₀ * ρ = (c₀ : ℂ) • P₀ := by
    simp [ρ, mul_add, hP₀, hP₀₁]
  have hP₁ρ : P₁ * ρ = (c₁ : ℂ) • P₁ := by
    simp [ρ, mul_add, hP₁, hP₁₀]
  have hP₂ρ : (1 - P₀ - P₁) * ρ = 0 := by
    rw [sub_mul, sub_mul, one_mul, hP₀ρ, hP₁ρ]
    simp [ρ]
  let U : Matrix ι ι ℂ := hρH.eigenvectorUnitary
  have hU_mul_star : U * (star hρH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hρH.eigenvectorUnitary
  have hU_star_mul : (star hρH.eigenvectorUnitary : Matrix ι ι ℂ) * U = 1 :=
    Unitary.coe_star_mul_self hρH.eigenvectorUnitary
  -- Check equality on every eigenvector of ρ
  have heig : ∀ j : ι,
      cfc f ρ *ᵥ (hρH.eigenvectorBasis j).ofLp = M *ᵥ (hρH.eigenvectorBasis j).ofLp := by
    intro j
    set v : ι → ℂ := (hρH.eigenvectorBasis j).ofLp
    set lam : ℝ := hρH.eigenvalues j
    have hv_eig : ρ *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, Complex.real_smul] using hρH.mulVec_eigenvectorBasis j
    have hcfc_v : cfc f ρ *ᵥ v = (f lam : ℂ) • v := by
      have hU : U *ᵥ (Pi.single j (1 : ℂ)) = v := by
        ext i
        simp [U, v, Matrix.mulVec_single]
      have hUstar : (star hρH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v = Pi.single j 1 := by
        rw [← hU, Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec]
      rw [hρH.cfc_eq]
      change (U * diagonal (RCLike.ofReal ∘ f ∘ hρH.eigenvalues) *
        (star hρH.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ v = (f lam : ℂ) • v
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUstar]
      have hdiag : diagonal (RCLike.ofReal ∘ f ∘ hρH.eigenvalues) *ᵥ Pi.single j (1 : ℂ) =
          (f lam : ℂ) • Pi.single j (1 : ℂ) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [Matrix.mulVec_diagonal, lam]
        · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hij]
      rw [hdiag, Matrix.mulVec_smul, hU]
    rw [hcfc_v]
    have h0 : (c₀ : ℂ) • (P₀ *ᵥ v) = (lam : ℂ) • (P₀ *ᵥ v) := by
      calc (c₀ : ℂ) • (P₀ *ᵥ v) = ((c₀ : ℂ) • P₀) *ᵥ v := by rw [Matrix.smul_mulVec]
        _ = (P₀ * ρ) *ᵥ v := by rw [hP₀ρ]
        _ = P₀ *ᵥ (ρ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = P₀ *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
        _ = (lam : ℂ) • (P₀ *ᵥ v) := by rw [Matrix.mulVec_smul]
    have h1 : (c₁ : ℂ) • (P₁ *ᵥ v) = (lam : ℂ) • (P₁ *ᵥ v) := by
      calc (c₁ : ℂ) • (P₁ *ᵥ v) = ((c₁ : ℂ) • P₁) *ᵥ v := by rw [Matrix.smul_mulVec]
        _ = (P₁ * ρ) *ᵥ v := by rw [hP₁ρ]
        _ = P₁ *ᵥ (ρ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = P₁ *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
        _ = (lam : ℂ) • (P₁ *ᵥ v) := by rw [Matrix.mulVec_smul]
    have h2' : (lam : ℂ) • ((1 - P₀ - P₁) *ᵥ v) = 0 := by
      calc (lam : ℂ) • ((1 - P₀ - P₁) *ᵥ v)
          = (1 - P₀ - P₁) *ᵥ ((lam : ℂ) • v) := by rw [Matrix.mulVec_smul]
        _ = (1 - P₀ - P₁) *ᵥ (ρ *ᵥ v) := by rw [hv_eig]
        _ = ((1 - P₀ - P₁) * ρ) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
        _ = 0 *ᵥ v := by rw [hP₂ρ]
        _ = 0 := Matrix.zero_mulVec v
    have hf0_term : (f lam : ℂ) • (P₀ *ᵥ v) = (f c₀ : ℂ) • (P₀ *ᵥ v) := by
      by_cases hPv : P₀ *ᵥ v = 0
      · simp [hPv]
      · have hcl : (c₀ : ℂ) = (lam : ℂ) := by
          have : ((c₀ : ℂ) - (lam : ℂ)) • (P₀ *ᵥ v) = 0 := by
            rw [sub_smul, h0, sub_self]
          rcases smul_eq_zero.mp this with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hPv
        have : c₀ = lam := Complex.ofReal_injective hcl
        rw [this]
    have hf1_term : (f lam : ℂ) • (P₁ *ᵥ v) = (f c₁ : ℂ) • (P₁ *ᵥ v) := by
      by_cases hPv : P₁ *ᵥ v = 0
      · simp [hPv]
      · have hcl : (c₁ : ℂ) = (lam : ℂ) := by
          have : ((c₁ : ℂ) - (lam : ℂ)) • (P₁ *ᵥ v) = 0 := by
            rw [sub_smul, h1, sub_self]
          rcases smul_eq_zero.mp this with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hPv
        have : c₁ = lam := Complex.ofReal_injective hcl
        rw [this]
    have hf2_term : (f lam : ℂ) • ((1 - P₀ - P₁) *ᵥ v) = 0 := by
      by_cases hPv : (1 - P₀ - P₁) *ᵥ v = 0
      · simp [hPv]
      · rcases smul_eq_zero.mp h2' with h | h
        · have hlam0 : lam = 0 := Complex.ofReal_eq_zero.mp h
          simp [hlam0, hf0]
        · exact absurd h hPv
    have hv_decomp : v = P₀ *ᵥ v + P₁ *ᵥ v + (1 - P₀ - P₁) *ᵥ v := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    calc (f lam : ℂ) • v
        = (f lam : ℂ) • (P₀ *ᵥ v + P₁ *ᵥ v + (1 - P₀ - P₁) *ᵥ v) := by rw [← hv_decomp]
      _ = (f lam : ℂ) • (P₀ *ᵥ v) + (f lam : ℂ) • (P₁ *ᵥ v) +
            (f lam : ℂ) • ((1 - P₀ - P₁) *ᵥ v) := by simp [smul_add]
      _ = (f c₀ : ℂ) • (P₀ *ᵥ v) + (f c₁ : ℂ) • (P₁ *ᵥ v) + 0 := by
            rw [hf0_term, hf1_term, hf2_term]
      _ = M *ᵥ v := by simp [M, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hmul : cfc f ρ * U = M * U := by
    ext i j
    have hj := congr_fun (heig j) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hj
  calc cfc f ρ = cfc f ρ * (U * (star hρH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        rw [hU_mul_star, Matrix.mul_one]
    _ = (cfc f ρ * U) * (star hρH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [Matrix.mul_assoc]
    _ = (M * U) * (star hρH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hmul]
    _ = M * (U * (star hρH.eigenvectorUnitary : Matrix ι ι ℂ)) := by rw [Matrix.mul_assoc]
    _ = M := by rw [hU_mul_star, Matrix.mul_one]

end ExampleHighEntropyProof

open ExampleHighEntropyProof in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) (ψ : ι → ℂ) (hψ : IsUnitVec ψ) (e : Fin n → ι → ℂ)
    (he : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (hψe : ∀ i, star ψ ⬝ᵥ e i = 0) :
    entropy (((1 - ε : ℝ) : ℂ) • proj ψ + ((ε / n : ℝ) : ℂ) • ∑ i, proj (e i)) =
        binEntropy2 ε + ε * Real.logb 2 n ∧
      expect ψ (((1 - ε : ℝ) : ℂ) • proj ψ + ((ε / n : ℝ) : ℂ) • ∑ i, proj (e i)) = 1 - ε := by
  set P₀ : Matrix ι ι ℂ := proj ψ
  set P₁ : Matrix ι ι ℂ := ∑ i : Fin n, proj (e i)
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := hψ
  have heψ : ∀ i, star (e i) ⬝ᵥ ψ = 0 := by
    intro i
    have h := congr_arg star (hψe i)
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at h ⊢
    exact Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _) h
  have hP₀H : P₀.IsHermitian := proj_isHermitian ψ
  have hP₁H : P₁.IsHermitian := by
    change (∑ i : Fin n, proj (e i))ᴴ = ∑ i : Fin n, proj (e i)
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (proj_isHermitian (e i)).eq
  have hP₀ : P₀ * P₀ = P₀ := by
    change proj ψ * proj ψ = proj ψ
    rw [proj_mul_proj, hψ1, one_smul]
    rfl
  have hP₁ : P₁ * P₁ = P₁ := by
    simp only [P₁, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [proj_mul_proj, he i i]
      simp [proj]
    · intro j _ hji
      rw [proj_mul_proj, he j i]
      simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hP₀₁ : P₀ * P₁ = 0 := by
    simp only [P₀, P₁, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [proj_mul_proj, hψe i, zero_smul]
  constructor
  · unfold entropy
    rw [cfc_of_two_ortho_proj P₀ P₁ hP₀H hP₁H hP₀ hP₁ hP₀₁ (1 - ε) (ε / n)
      Real.negMulLog Real.negMulLog_zero]
    have htr0 : P₀.trace = 1 := by
      simp [P₀, trace_proj, hψ1]
    have htr1 : P₁.trace = (n : ℂ) := by
      simp [P₁, Matrix.trace_sum, trace_proj, he]
    have htr : ((Real.negMulLog (1 - ε) : ℂ) • P₀ + (Real.negMulLog (ε / n) : ℂ) • P₁).trace =
        ((Real.negMulLog (1 - ε) + (n : ℝ) * Real.negMulLog (ε / n) : ℝ) : ℂ) := by
      simp [Matrix.trace_add, Matrix.trace_smul, htr0, htr1]
      ring
    rw [htr, Complex.ofReal_re]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : (n : ℝ) * Real.negMulLog (ε / (n : ℝ)) =
        Real.negMulLog ε + ε * Real.log (n : ℝ) := by
      by_cases hεz : ε = 0
      · simp [hεz]
      · have hεp : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
        simp only [Real.negMulLog]
        rw [Real.log_div (ne_of_gt hεp) (ne_of_gt hn_pos)]
        field_simp [ne_of_gt hn_pos]
        ring
    rw [hterm]
    unfold binEntropy2 Real.binEntropy Real.logb
    simp only [Real.negMulLog, Real.log_inv]
    ring
  · unfold expect
    have hP₀ψ : P₀ *ᵥ ψ = ψ := by
      change proj ψ *ᵥ ψ = ψ
      rw [proj_mulVec, hψ1, one_smul]
    have hP₁ψ : P₁ *ᵥ ψ = 0 := by
      simp only [P₁, Matrix.sum_mulVec]
      apply Finset.sum_eq_zero
      intro i _
      rw [proj_mulVec, heψ i, zero_smul]
    have hρψ : (((1 - ε : ℝ) : ℂ) • P₀ + ((ε / n : ℝ) : ℂ) • P₁) *ᵥ ψ =
        ((1 - ε : ℝ) : ℂ) • ψ := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hP₀ψ, hP₁ψ, smul_zero,
        add_zero]
    rw [hρψ, dotProduct_smul, hψ1]
    simp
