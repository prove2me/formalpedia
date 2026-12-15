-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_I_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:54:34.380744+00:00
-- url     : https://prove2.me/submissions/573dfb46-c9cd-4c42-9d98-99683d37f467

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace I4aux

theorem traceNorm_le_rank {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    WildeQIT.traceNorm M ≤ Real.sqrt (M.rank * (Matrix.trace (Mᴴ * M)).re) := by
  have hQ : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hQ.isHermitian
  have h0 : 0 ≤ Mᴴ * M := Matrix.nonneg_iff_posSemidef.mpr hQ
  have hs : CFC.sqrt (Mᴴ * M) = hH.cfc Real.sqrt := by
    rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc, Matrix.IsHermitian.cfc_eq]
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hQ.eigenvalues_nonneg
  have htr : (Matrix.trace (CFC.sqrt (Mᴴ * M))).re = ∑ i, Real.sqrt (hH.eigenvalues i) := by
    rw [hs]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal]
  have htr2 : (Matrix.trace (Mᴴ * M)).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  have hrank : (Mᴴ * M).rank = M.rank := Matrix.rank_conjTranspose_mul_self M
  have hr := hH.rank_eq_card_non_zero_eigs
  unfold WildeQIT.traceNorm
  rw [htr]
  rw [htr2, ← hrank, hr]
  set s : Finset n := Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0) with hsdef
  have hcard : (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) = s.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have h1 : ∑ i, Real.sqrt (hH.eigenvalues i) = ∑ i ∈ s, Real.sqrt (hH.eigenvalues i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : hH.eigenvalues i = 0 := by simpa [hsdef] using hi
    simp [this]
  have h2 : ∑ i, hH.eigenvalues i = ∑ i ∈ s, hH.eigenvalues i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : hH.eigenvalues i = 0 := by simpa [hsdef] using hi
    simp [this]
  rw [h1, h2]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => Real.sqrt (hH.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  calc _ ≤ _ := this
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.sq_sqrt (hnn i)]

lemma sq_diff_rank_one {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ∑ a, ∑ a', ‖u a * star (u a') - v a * star (v a')‖ ^ 2 =
      (∑ a, ‖u a‖ ^ 2) ^ 2 + (∑ a, ‖v a‖ ^ 2) ^ 2 - 2 * ‖∑ a, star (u a) * v a‖ ^ 2 := by
  have h1 : ∀ a a', ‖u a * star (u a') - v a * star (v a')‖ ^ 2 =
      ‖u a‖ ^ 2 * ‖u a'‖ ^ 2 + ‖v a‖ ^ 2 * ‖v a'‖ ^ 2
        - 2 * ((u a * star (v a)) * (star (u a') * v a')).re := by
    intro a a'
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_sub]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.normSq_mul, Complex.normSq_conj]
    have : u a * (starRingEnd ℂ) (u a') * ((starRingEnd ℂ) (v a) * v a') =
        u a * (starRingEnd ℂ) (v a) * ((starRingEnd ℂ) (u a') * v a') := by ring
    rw [this]
  simp_rw [h1]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i, ∑ i_1, (u i * star (v i) * (star (u i_1) * v i_1)).re
      = ‖∑ a, star (u a) * v a‖ ^ 2 := by
    have : ∑ i, ∑ i_1, u i * star (v i) * (star (u i_1) * v i_1)
        = (∑ a, u a * star (v a)) * (∑ a, star (u a) * v a) := by
      rw [Finset.sum_mul_sum]
    have h3 : (∑ a, u a * star (v a)) = star (∑ a, star (u a) * v a) := by
      simp [star_sum]
    have h4 : ∑ i, ∑ i_1, (u i * star (v i) * (star (u i_1) * v i_1)).re
        = (∑ i, ∑ i_1, u i * star (v i) * (star (u i_1) * v i_1)).re := by
      simp [Complex.re_sum]
    rw [h4, this, h3, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [h2]
  ring

lemma trace_re_eq {p q : Type} [Fintype p] [Fintype q] [DecidableEq q] (M : Matrix p q ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

end I4aux

open DupuisDecoupling.Decoupling in
theorem solution {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ)
    (hψ : vecNorm ψ = 1) (hφ : vecNorm φ = 1) :
    WildeQIT.traceNorm (proj ψ - proj φ) ≤ 2 * vecNorm (ψ - φ) := by
  have e1 : ∑ a, ‖ψ a‖ ^ 2 = 1 := by
    unfold vecNorm at hψ
    have := (Real.sqrt_eq_one).mp hψ
    simpa [Complex.sq_norm] using this
  have e2 : ∑ a, ‖φ a‖ ^ 2 = 1 := by
    unfold vecNorm at hφ
    have := (Real.sqrt_eq_one).mp hφ
    simpa [Complex.sq_norm] using this
  set D := proj ψ - proj φ with hD
  have hb := I4aux.traceNorm_le_rank D
  have hrank : D.rank ≤ 2 := by
    have h1 : D = (Matrix.of fun (a : A) (b : Bool) => if b then ψ a else φ a) *
        (Matrix.of fun (b : Bool) (a : A) => if b then star (ψ a) else -star (φ a)) := by
      ext i j
      simp [hD, proj, Matrix.vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
    rw [h1]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    refine (Matrix.rank_le_card_width _).trans ?_
    simp
  have hfrob : (Matrix.trace (Dᴴ * D)).re = 2 - 2 * ‖∑ a, star (ψ a) * φ a‖ ^ 2 := by
    rw [I4aux.trace_re_eq]
    have : ∀ a b, D a b = ψ a * star (ψ b) - φ a * star (φ b) := by
      intro a b; simp [hD, proj, Matrix.vecMulVec_apply]
    simp_rw [this]
    rw [I4aux.sq_diff_rank_one, e1, e2]; ring
  set c : ℂ := ∑ a, star (ψ a) * φ a with hc
  have hdiff : ∑ a, Complex.normSq ((ψ - φ) a) = 2 - 2 * c.re := by
    have h1 : ∀ a, Complex.normSq ((ψ - φ) a) = ‖ψ a‖ ^ 2 + ‖φ a‖ ^ 2 - 2 * (star (ψ a) * φ a).re := by
      intro a
      rw [Pi.sub_apply, Complex.normSq_sub, Complex.sq_norm, Complex.sq_norm]
      have : (ψ a * (starRingEnd ℂ) (φ a)).re = (star (ψ a) * φ a).re := by
        simp [Complex.mul_re]
      rw [this]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2, ← Finset.mul_sum, hc, Complex.re_sum]
    ring
  have hnn : 0 ≤ ∑ a, Complex.normSq ((ψ - φ) a) :=
    Finset.sum_nonneg (fun a _ => Complex.normSq_nonneg _)
  have hre : c.re ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg c.im]
  have hfn : 0 ≤ (Matrix.trace (Dᴴ * D)).re := by
    rw [I4aux.trace_re_eq]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine hb.trans ?_
  unfold vecNorm
  rw [hdiff] at hnn ⊢
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hnn, hfrob]
  have hr2 : (D.rank : ℝ) ≤ 2 := by exact_mod_cast hrank
  rw [hfrob] at hfn
  have : (D.rank : ℝ) * (2 - 2 * ‖c‖ ^ 2) ≤ 2 * (2 - 2 * ‖c‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hr2 hfn
  nlinarith
