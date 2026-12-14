-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:49:41.369176+00:00
-- url     : https://prove2.me/submissions/f32958ad-a2d0-44d2-ae7b-40df7ad5b15b

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P2M_8734a2c3

/-! ## Real analysis -/

lemma holder_conc {ι : Type*} [Fintype ι] (c l : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hl : ∀ i, 0 ≤ l i) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ i, c i * l i ^ θ ≤ (∑ i, c i) ^ (1 - θ) * (∑ i, c i * l i) ^ θ := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := θ⁻¹)
    ((one_le_inv₀ hθ0).mpr hθ1) c (fun i => l i ^ θ) hc (fun i => Real.rpow_nonneg (hl i) θ)
  simp only [inv_inv] at h
  have e : ∀ i, (l i ^ θ) ^ θ⁻¹ = l i := fun i => Real.rpow_rpow_inv (hl i) hθ0.ne'
  simp only [e] at h
  exact h

lemma tail_bound {ι : Type*} [Fintype ι] (l a : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hl1 : ∑ i, l i = 1) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (M B : ℝ) (hM : 1 ≤ M)
    (hMB : M ≤ B) (hsa : ∑ i, a i ≤ M) (hsb : ∑ i, (1 - a i) ≤ B) (δ : ℝ)
    (hla : 1 - δ ≤ ∑ i, l i * a i) (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) :
    (1 - θ)⁻¹ * Real.log (∑ i, l i ^ θ) ≤ Real.log M + 2 * (B / M) * δ ^ θ := by
  have hθ1 : θ ≤ 1 := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hMpos : 0 < M := by linarith
  have hBpos : 0 < B := by linarith
  have hal : ∑ i, a i * l i ≤ 1 := by
    calc ∑ i, a i * l i ≤ ∑ i, l i :=
          Finset.sum_le_sum (fun i _ => by nlinarith [ha1 i, hl i])
      _ = 1 := hl1
  have hal0 : 0 ≤ ∑ i, a i * l i := Finset.sum_nonneg (fun i _ => mul_nonneg (ha0 i) (hl i))
  have hbl : ∑ i, (1 - a i) * l i ≤ δ := by
    have : ∑ i, (1 - a i) * l i = 1 - ∑ i, l i * a i := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hl1]
      congr 1; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    linarith
  have hbl0 : 0 ≤ ∑ i, (1 - a i) * l i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [ha1 i]) (hl i))
  have hδ0 : 0 ≤ δ := le_trans hbl0 hbl
  have hsa0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha0 i)
  have hsb0 : 0 ≤ ∑ i, (1 - a i) := Finset.sum_nonneg (fun i _ => by linarith [ha1 i])
  have hA := holder_conc a l ha0 hl θ hθ0 hθ1
  have hB := holder_conc (fun i => 1 - a i) l (fun i => by linarith [ha1 i]) hl θ hθ0 hθ1
  have hA' : ∑ i, a i * l i ^ θ ≤ M ^ (1 - θ) := by
    calc ∑ i, a i * l i ^ θ ≤ (∑ i, a i) ^ (1 - θ) * (∑ i, a i * l i) ^ θ := hA
      _ ≤ M ^ (1 - θ) * 1 := by
        apply mul_le_mul (Real.rpow_le_rpow hsa0 hsa h1θ.le) (Real.rpow_le_one hal0 hal hθ0.le)
          (Real.rpow_nonneg hal0 _) (Real.rpow_nonneg hMpos.le _)
      _ = M ^ (1 - θ) := mul_one _
  have hB' : ∑ i, (1 - a i) * l i ^ θ ≤ B ^ (1 - θ) * δ ^ θ := by
    calc ∑ i, (1 - a i) * l i ^ θ ≤
          (∑ i, (1 - a i)) ^ (1 - θ) * (∑ i, (1 - a i) * l i) ^ θ := hB
      _ ≤ B ^ (1 - θ) * δ ^ θ := by
        apply mul_le_mul (Real.rpow_le_rpow hsb0 hsb h1θ.le) (Real.rpow_le_rpow hbl0 hbl hθ0.le)
          (Real.rpow_nonneg hbl0 _) (Real.rpow_nonneg hBpos.le _)
  have hT : ∑ i, l i ^ θ ≤ M ^ (1 - θ) + B ^ (1 - θ) * δ ^ θ := by
    have : ∑ i, l i ^ θ = ∑ i, a i * l i ^ θ + ∑ i, (1 - a i) * l i ^ θ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  obtain ⟨i0, hi0⟩ : ∃ i, l i ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hl1
  have hTpos : 0 < ∑ i, l i ^ θ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_of_le_of_ne (hl i0) (Ne.symm hi0)) θ)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hl j) θ) (Finset.mem_univ i0))
  set T := ∑ i, l i ^ θ with hTdef
  have hMθ : 0 < M ^ (1 - θ) := Real.rpow_pos_of_pos hMpos _
  have hlogT : Real.log T ≤ (1 - θ) * Real.log M + (B / M) * δ ^ θ := by
    have h1 : Real.log T - Real.log (M ^ (1 - θ)) ≤ T / M ^ (1 - θ) - 1 := by
      rw [← Real.log_div hTpos.ne' hMθ.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hTpos hMθ)
    have h2 : T / M ^ (1 - θ) - 1 ≤ (B / M) ^ (1 - θ) * δ ^ θ := by
      rw [Real.div_rpow hBpos.le hMpos.le, sub_le_iff_le_add, div_le_iff₀ hMθ]
      calc T ≤ M ^ (1 - θ) + B ^ (1 - θ) * δ ^ θ := hT
        _ = (B ^ (1 - θ) / M ^ (1 - θ) * δ ^ θ + 1) * M ^ (1 - θ) := by field_simp; ring
    have h3 : (B / M) ^ (1 - θ) ≤ B / M := by
      have hBM : 1 ≤ B / M := by rw [le_div_iff₀ hMpos]; linarith
      calc (B / M) ^ (1 - θ) ≤ (B / M) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hBM (by linarith)
        _ = B / M := Real.rpow_one _
    have h4 : (B / M) ^ (1 - θ) * δ ^ θ ≤ (B / M) * δ ^ θ :=
      mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hδ0 _)
    rw [Real.log_rpow hMpos] at h1
    linarith
  have hBMδ : 0 ≤ (B / M) * δ ^ θ :=
    mul_nonneg (div_nonneg hBpos.le hMpos.le) (Real.rpow_nonneg hδ0 _)
  rw [inv_mul_eq_div, div_le_iff₀ h1θ]
  have h5 := mul_nonneg hBMδ (by linarith : (0:ℝ) ≤ 1 - 2 * θ)
  nlinarith

/-! ## Matrix lemmas -/

section Mat
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def nsq (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma star_dot_self (v : n → ℂ) : star v ⬝ᵥ v = ((nsq v : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, nsq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.conj_mul']
  rfl

lemma cs (a b : n → ℂ) : ‖star a ⬝ᵥ b‖ ≤ Real.sqrt (nsq a) * Real.sqrt (nsq b) := by
  calc ‖star a ⬝ᵥ b‖ = ‖∑ i, star (a i) * b i‖ := rfl
    _ ≤ ∑ i, ‖star (a i) * b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖b i‖ := by simp
    _ ≤ Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma trace_eq_sum_cols (A U : Matrix n n ℂ) (hU' : U * star U = 1) :
    A.trace = ∑ j, star (fun i => U i j) ⬝ᵥ (A *ᵥ (fun i => U i j)) := by
  have h : A.trace = (star U * A * U).trace := by
    rw [trace_mul_cycle, hU', Matrix.one_mul]
  rw [h]
  simp only [trace, diag, mul_apply, dotProduct, mulVec, star_apply, Pi.star_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma traceNorm_dual (Y Δ : Matrix n n ℂ) (hY : Y * Yᴴ = 1) :
    ‖(Y * Δ).trace‖ ≤ traceNorm Δ := by
  set hQ := isHermitian_conjTranspose_mul_self Δ
  set e := hQ.eigenvalues with he
  set U : Matrix n n ℂ := (hQ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set u : n → n → ℂ := fun j i => U i j with hu
  have hu_eig : ∀ j, (Δᴴ * Δ) *ᵥ u j = e j • u j := by
    intro j
    have h := hQ.mulVec_eigenvectorBasis j
    have hfun : ⇑(hQ.eigenvectorBasis j) = u j := by funext i; rfl
    rw [hfun] at h
    exact h
  have hu_norm : ∀ j, star (u j) ⬝ᵥ u j = 1 := by
    intro j
    have := congrFun (congrFun hU j) j
    simpa [mul_apply, star_apply, dotProduct, one_apply] using this
  rw [trace_eq_sum_cols (Y * Δ) U hU']
  calc ‖∑ j, star (u j) ⬝ᵥ ((Y * Δ) *ᵥ u j)‖ ≤ ∑ j, ‖star (u j) ⬝ᵥ ((Y * Δ) *ᵥ u j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, Real.sqrt (e j) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 : star (u j) ⬝ᵥ ((Y * Δ) *ᵥ u j) = star (Yᴴ *ᵥ u j) ⬝ᵥ (Δ *ᵥ u j) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
      have h2 : nsq (Yᴴ *ᵥ u j) = 1 := by
        have : ((nsq (Yᴴ *ᵥ u j) : ℝ) : ℂ) = 1 := by
          rw [← star_dot_self, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
            mulVec_mulVec, hY, one_mulVec, hu_norm]
        exact_mod_cast this
      have h3 : nsq (Δ *ᵥ u j) = e j := by
        have : ((nsq (Δ *ᵥ u j) : ℝ) : ℂ) = (e j : ℂ) := by
          rw [← star_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu_eig,
            dotProduct_smul, hu_norm, Complex.real_smul, mul_one]
        exact_mod_cast this
      rw [h1]
      refine (cs _ _).trans ?_
      rw [h2, h3, Real.sqrt_one, one_mul]
    _ = traceNorm Δ := rfl

end Mat


theorem main2 (b M : ℕ) (ρ σ : Matrix (Fin b) (Fin b) ℂ) (hρ : IsState ρ) (hσ : IsState σ)
    (hM1 : 1 ≤ M) (hMb : M < b) (hrank : σ.rank ≤ M)
    (δ : ℝ) (hδ : traceNorm (ρ - σ) / 2 ≤ δ) (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) :
    renyi (θ : WithTop ℝ) ρ ≤ Real.log M + 2 * ((b : ℝ) / M) * δ ^ θ := by
  -- spectral data of σ and the support projector P
  have hσh : σ.IsHermitian := hσ.1.isHermitian
  set μ := hσh.eigenvalues with hμ
  set U : Matrix (Fin b) (Fin b) ℂ := (hσh.eigenvectorUnitary : Matrix (Fin b) (Fin b) ℂ)
    with hUdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hσspec : σ = U * diagonal (RCLike.ofReal ∘ μ) * star U := by
    have := hσh.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at this; exact this
  set d : Fin b → ℂ := fun j => if μ j = 0 then 0 else 1 with hd
  set P := U * diagonal d * star U with hP
  have hconj : ∀ e e' : Fin b → ℂ, (U * diagonal e * star U) * (U * diagonal e' * star U) =
      U * diagonal (fun j => e j * e' j) * star U := by
    intro e e'
    calc (U * diagonal e * star U) * (U * diagonal e' * star U)
        = U * diagonal e * (star U * U) * diagonal e' * star U := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j => e j * e' j) * star U := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal e) (diagonal e'),
          diagonal_mul_diagonal]
  have hd0 : ∀ j, (0 : ℂ) ≤ d j := by intro j; simp only [hd]; split_ifs <;> simp
  have hd1 : ∀ j, (0 : ℂ) ≤ 1 - d j := by intro j; simp only [hd]; split_ifs <;> simp
  have hPpsd : P.PosSemidef := by
    have := (PosSemidef.diagonal (fun j => hd0 j) :
      (diagonal d).PosSemidef).mul_mul_conjTranspose_same U
    rwa [← star_eq_conjTranspose] at this
  have h1P : 1 - P = U * diagonal (fun j => 1 - d j) * star U := by
    have e1 : diagonal (fun j => 1 - d j) = 1 - diagonal d := by
      rw [← diagonal_one, diagonal_sub]
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', hP]
  have h1Ppsd : (1 - P).PosSemidef := by
    have := (PosSemidef.diagonal (fun j => hd1 j) :
      (diagonal (fun j => 1 - d j)).PosSemidef).mul_mul_conjTranspose_same U
    rw [← star_eq_conjTranspose] at this
    rw [h1P]; exact this
  have hPσ : P * σ = σ := by
    have hfun : (fun j => d j * (RCLike.ofReal ∘ μ) j) = RCLike.ofReal ∘ μ := by
      funext j
      simp only [hd, Function.comp_apply]
      split_ifs with h
      · rw [h]; simp
      · rw [one_mul]
    have : P * (U * diagonal (RCLike.ofReal ∘ μ) * star U) =
        U * diagonal (RCLike.ofReal ∘ μ) * star U := by
      rw [hP, hconj, hfun]
    rw [← hσspec] at this
    exact this
  have hPP : P * P = P := by
    have hfun : (fun j => d j * d j) = d := by
      funext j; simp only [hd]; split_ifs <;> simp
    rw [hP, hconj, hfun]
  have hPh : Pᴴ = P := hPpsd.isHermitian
  have hY : (P + P - 1) * (P + P - 1)ᴴ = 1 := by
    rw [conjTranspose_sub, conjTranspose_add, hPh, conjTranspose_one]
    have : (P + P - 1) * (P + P - 1) = (P * P + P * P + P * P + P * P) - (P + P + P + P) + 1 := by
      noncomm_ring
    rw [this, hPP]; abel
  have htrY : ((P + P - 1) * (ρ - σ)).trace = 2 * (P * ρ).trace - 2 := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, hPσ, trace_sub,
      trace_add, hρ.2, hσ.2]
    ring
  have hdual := traceNorm_dual (P + P - 1) (ρ - σ) hY
  rw [htrY] at hdual
  have hre : 1 - δ ≤ ((P * ρ).trace).re := by
    have h1 := Complex.abs_re_le_norm (2 * (P * ρ).trace - 2)
    have h2 : (2 * (P * ρ).trace - 2).re = 2 * ((P * ρ).trace).re - 2 := by simp
    rw [h2] at h1
    have h3 := abs_le.mp (h1.trans hdual)
    linarith [h3.1]
  have htrP : (P.trace).re = (σ.rank : ℝ) := by
    have e1 : P.trace = ∑ j, d j := by
      rw [hP, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
    rw [e1, Complex.re_sum, hσh.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
      Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : hσh.eigenvalues j = 0
    · simp [hd, hμ, h]
    · simp [hd, hμ, h]
  -- spectral data of ρ
  have hρh : ρ.IsHermitian := hρ.1.isHermitian
  set lam := hρh.eigenvalues with hlam
  set V : Matrix (Fin b) (Fin b) ℂ := (hρh.eigenvectorUnitary : Matrix (Fin b) (Fin b) ℂ)
    with hVdef
  have hV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have hρspec : ρ = V * diagonal (RCLike.ofReal ∘ lam) * star V := by
    have := hρh.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at this; exact this
  set Bm := star V * P * V with hBm
  have hBpsd : Bm.PosSemidef := by
    have := hPpsd.conjTranspose_mul_mul_same V
    rwa [← star_eq_conjTranspose] at this
  have hB'psd : (1 - Bm).PosSemidef := by
    have := h1Ppsd.conjTranspose_mul_mul_same V
    rw [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV] at this
    exact this
  set a : Fin b → ℝ := fun i => (Bm i i).re with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => (Complex.nonneg_iff.mp (hBpsd.diag_nonneg (i := i))).1
  have ha1 : ∀ i, a i ≤ 1 := by
    intro i
    have h := (Complex.nonneg_iff.mp (hB'psd.diag_nonneg (i := i))).1
    rw [Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] at h
    show (Bm i i).re ≤ 1
    linarith
  have hsa : ∑ i, a i = (σ.rank : ℝ) := by
    have e1 : Bm.trace = P.trace := by
      rw [hBm, trace_mul_cycle, hV', Matrix.one_mul]
    rw [← htrP, ← e1]
    simp only [trace, diag, Complex.re_sum, ha]
  have hla : ∑ i, lam i * a i = ((P * ρ).trace).re := by
    have e1 : (P * ρ).trace = (diagonal (RCLike.ofReal ∘ lam) * Bm).trace := by
      rw [trace_mul_comm P ρ]
      conv_lhs => rw [hρspec]
      rw [hBm]
      rw [show V * diagonal (RCLike.ofReal ∘ lam) * star V * P =
          V * (diagonal (RCLike.ofReal ∘ lam) * star V * P) by simp only [Matrix.mul_assoc]]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1]
    simp only [trace, diag, diagonal_mul, Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [ha]
  have hl : ∀ i, 0 ≤ lam i := hρ.1.eigenvalues_nonneg
  have hl1 : ∑ i, lam i = 1 := by
    have h := hρh.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] at h2
    exact h2.symm
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMbR : (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast hMb.le
  have hrankR : (σ.rank : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrank
  have hsb : ∑ i, (1 - a i) ≤ (b : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsa]
    have : (0 : ℝ) ≤ σ.rank := Nat.cast_nonneg _
    linarith
  have hla' : 1 - δ ≤ ∑ i, lam i * a i := by rw [hla]; exact hre
  have hfin := tail_bound lam a hl hl1 ha0 ha1 (M : ℝ) (b : ℝ) hMR hMbR (by rw [hsa]; exact hrankR)
    hsb δ hla' θ hθ0 hθ
  show renyiVec (θ : WithTop ℝ) (spec ρ) ≤ _
  rw [spec, dif_pos hρh]
  show (if θ = 1 then ∑ i, Real.negMulLog (hρh.eigenvalues i)
      else (1 - θ)⁻¹ * Real.log (∑ i, hρh.eigenvalues i ^ θ)) ≤ _
  rw [if_neg (by intro h; rw [h] at hθ; norm_num at hθ)]
  exact hfin

end P2M_8734a2c3

theorem solution (b M : ℕ) (ρ σ : Matrix (Fin b) (Fin b) ℂ) (hρ : IsState ρ) (hσ : IsState σ)
    (hM1 : 1 ≤ M) (hMb : M < b) (hrank : σ.rank ≤ M)
    (δ : ℝ) (hδ : traceNorm (ρ - σ) / 2 ≤ δ) (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) :
    renyi (θ : WithTop ℝ) ρ ≤ Real.log M + 2 * ((b : ℝ) / M) * δ ^ θ :=
  P2M_8734a2c3.main2 b M ρ σ hρ hσ hM1 hMb hrank δ hδ θ hθ0 hθ

