-- Prove2me | solution 1 for QCatCVQC.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:29:49.73381+00:00
-- url     : https://prove2.me/submissions/72522920-2b03-4eac-93b3-f3a55d71dcc0

import Mathlib
import Definitions.hex_e6.hex_98.Def_QCatCVQC_NP_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace L3

section TN

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)

/-- The trace norm of a Hermitian matrix is the sum of the absolute eigenvalues. -/
lemma tn_herm (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold traceNorm
  have h1 : Xᴴ * X = cfc (fun x : ℝ => x * x) X := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) X, cfc_id' ℝ X (hX.isSelfAdjoint), hX.eq]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) X, hX.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  have hu : star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2
  rw [hu, one_mul]
  simp only [Matrix.trace_diagonal, Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.sqrt_mul_self_eq_abs]
  simp

lemma unit_star_mul (hX : X.IsHermitian) :
    star (hX.eigenvectorUnitary : Matrix ι ι ℂ) * (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2

lemma unit_mul_star (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix ι ι ℂ) * star (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2

/-- `U* X U` is the diagonal of eigenvalues. -/
lemma diag_conj (hX : X.IsHermitian) :
    star (hX.eigenvectorUnitary : Matrix ι ι ℂ) * X * (hX.eigenvectorUnitary : Matrix ι ι ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
  have := hX.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa using this

lemma trace_conj_unit (M : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (star (hX.eigenvectorUnitary : Matrix ι ι ℂ) * M * (hX.eigenvectorUnitary : Matrix ι ι ℂ)).trace
      = M.trace := by
  rw [Matrix.trace_mul_cycle, unit_mul_star X hX, one_mul]

lemma psd_diag_re_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) : 0 ≤ (M i i).re := by
  have := hM.diag_nonneg (i := i)
  exact (Complex.nonneg_iff.mp this).1

/-- **Upper bound**: if `X = P - N` with `P, N ≥ 0` then `‖X‖₁ ≤ tr P + tr N`. -/
lemma tn_le (P N : Matrix ι ι ℂ) (hX : X.IsHermitian) (hP : P.PosSemidef) (hN : N.PosSemidef)
    (h : X = P - N) : traceNorm X ≤ P.trace.re + N.trace.re := by
  rw [tn_herm X hX]
  set U := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hD := diag_conj X hX
  have hPU : (star U * P * U).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same U
    rwa [Matrix.star_eq_conjTranspose]
  have hNU : (star U * N * U).PosSemidef := by
    have := hN.conjTranspose_mul_mul_same U
    rwa [Matrix.star_eq_conjTranspose]
  have hdiag : ∀ i, hX.eigenvalues i = ((star U * P * U) i i).re - ((star U * N * U) i i).re := by
    intro i
    have e : star U * X * U = star U * P * U - star U * N * U := by
      rw [h, Matrix.mul_sub, Matrix.sub_mul]
    have := congrFun (congrFun (hD.symm.trans e) i) i
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.sub_apply] at this
    have := congrArg Complex.re this
    simpa using this
  calc ∑ i, |hX.eigenvalues i| ≤ ∑ i, (((star U * P * U) i i).re + ((star U * N * U) i i).re) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hdiag i, abs_le]
        have h1 := psd_diag_re_nonneg hPU i
        have h2 := psd_diag_re_nonneg hNU i
        constructor <;> linarith
    _ = (star U * P * U).trace.re + (star U * N * U).trace.re := by
        rw [Finset.sum_add_distrib]
        simp [Matrix.trace, Complex.re_sum]
    _ = P.trace.re + N.trace.re := by
        rw [trace_conj_unit X P hX, trace_conj_unit X N hX]

/-- **Jordan decomposition** realizing the trace norm. -/
lemma tn_jordan (hX : X.IsHermitian) :
    ∃ P N : Matrix ι ι ℂ, P.PosSemidef ∧ N.PosSemidef ∧ X = P - N ∧
      P.trace.re + N.trace.re = traceNorm X := by
  set U := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  set lp : ι → ℝ := fun i => max (hX.eigenvalues i) 0
  set ln : ι → ℝ := fun i => max (-hX.eigenvalues i) 0
  refine ⟨U * Matrix.diagonal (RCLike.ofReal ∘ lp) * star U,
    U * Matrix.diagonal (RCLike.ofReal ∘ ln) * star U, ?_, ?_, ?_, ?_⟩
  · have hd : (Matrix.diagonal (RCLike.ofReal ∘ lp) : Matrix ι ι ℂ).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [Function.comp_apply, Pi.zero_apply]
      show (0 : ℂ) ≤ ((_ : ℝ) : ℂ)
      rw [Complex.zero_le_real]
      exact le_max_right _ _
    have := hd.conjTranspose_mul_mul_same (star U)
    simpa [Matrix.star_eq_conjTranspose] using this
  · have hd : (Matrix.diagonal (RCLike.ofReal ∘ ln) : Matrix ι ι ℂ).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [Function.comp_apply, Pi.zero_apply]
      show (0 : ℂ) ≤ ((_ : ℝ) : ℂ)
      rw [Complex.zero_le_real]
      exact le_max_right _ _
    have := hd.conjTranspose_mul_mul_same (star U)
    simpa [Matrix.star_eq_conjTranspose] using this
  · have hs := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    conv_lhs => rw [hs]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3
    funext i
    simp only [Function.comp_apply, lp, ln]
    push_cast
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; simp
    · rw [max_eq_right h, max_eq_left (by linarith)]; push_cast; ring
  · rw [tn_herm X hX, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (B := Matrix.diagonal _),
      unit_star_mul X hX, one_mul, one_mul]
    simp only [Matrix.trace_diagonal, Function.comp_apply, Complex.re_sum, Complex.ofReal_re,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [lp, ln]
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; simp
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; simp

lemma tn_nonneg (hX : X.IsHermitian) : 0 ≤ traceNorm X := by
  rw [tn_herm X hX]; exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

lemma tn_psd_diff (P N : Matrix ι ι ℂ) (hP : P.PosSemidef) (hN : N.PosSemidef) :
    traceNorm (P - N) ≤ P.trace.re + N.trace.re :=
  tn_le (P - N) P N (hP.1.sub hN.1) hP hN rfl

lemma tn_zero : traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  apply le_antisymm
  · have := tn_psd_diff (0 : Matrix ι ι ℂ) 0 Matrix.PosSemidef.zero Matrix.PosSemidef.zero
    simpa using this
  · exact tn_nonneg 0 Matrix.isHermitian_zero

lemma tn_sum_le {H : Type} [Fintype H] (Y : H → Matrix ι ι ℂ) (hY : ∀ h, (Y h).IsHermitian) :
    traceNorm (∑ h, Y h) ≤ ∑ h, traceNorm (Y h) := by
  choose P N hP hN hYPN htr using fun h => tn_jordan (Y h) (hY h)
  have hPs : (∑ h, P h).PosSemidef := Matrix.posSemidef_sum _ (fun h _ => hP h)
  have hNs : (∑ h, N h).PosSemidef := Matrix.posSemidef_sum _ (fun h _ => hN h)
  have hsum : ∑ h, Y h = ∑ h, P h - ∑ h, N h := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun h _ => hYPN h)
  have := tn_le (∑ h, Y h) (∑ h, P h) (∑ h, N h) (by rw [hsum]; exact hPs.1.sub hNs.1) hPs hNs hsum
  refine this.trans (le_of_eq ?_)
  rw [Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => htr h)

lemma tn_add_le (Y Z : Matrix ι ι ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y + Z) ≤ traceNorm Y + traceNorm Z := by
  have := tn_sum_le (H := Bool) (fun b => if b then Y else Z) (fun b => by cases b <;> simpa)
  simpa [Fintype.sum_bool, add_comm] using this

lemma tn_smul_le (c : ℝ) (hc : 0 ≤ c) (Y : Matrix ι ι ℂ) (hY : Y.IsHermitian) :
    traceNorm ((c : ℂ) • Y) ≤ c * traceNorm Y := by
  obtain ⟨P, N, hP, hN, hYPN, htr⟩ := tn_jordan Y hY
  have hc' : (0 : ℂ) ≤ (c : ℂ) := Complex.zero_le_real.mpr hc
  have h1 := tn_le ((c : ℂ) • Y) ((c : ℂ) • P) ((c : ℂ) • N)
    (by rw [hYPN, smul_sub]; exact (hP.smul hc').1.sub (hN.smul hc').1) (hP.smul hc') (hN.smul hc')
    (by rw [hYPN, smul_sub])
  refine h1.trans (le_of_eq ?_)
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← mul_add, htr]

/-- Contractivity under a positive, trace-preserving, linear map. -/
lemma tn_contract {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ)
    (hsub : ∀ P N, Φ (P - N) = Φ P - Φ N) (hpos : ∀ P : Matrix ι ι ℂ, P.PosSemidef → (Φ P).PosSemidef)
    (htp : ∀ P : Matrix ι ι ℂ, P.PosSemidef → (Φ P).trace.re = P.trace.re)
    (Y : Matrix ι ι ℂ) (hY : Y.IsHermitian) : traceNorm (Φ Y) ≤ traceNorm Y := by
  obtain ⟨P, N, hP, hN, hYPN, htr⟩ := tn_jordan Y hY
  have hΦ : Φ Y = Φ P - Φ N := by rw [hYPN, hsub]
  have := tn_le (Φ Y) (Φ P) (Φ N) (by rw [hΦ]; exact (hpos P hP).1.sub (hpos N hN).1)
    (hpos P hP) (hpos N hN) hΦ
  rw [htp P hP, htp N hN, htr] at this
  exact this

/-- `⟨ψ|P|ψ⟩ ≤ tr P` for `P ≥ 0` and a unit vector `ψ`. -/
lemma expect_le_trace (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (ψ : ι → ℂ) (hψ : IsUnitVec ψ) :
    (star ψ ⬝ᵥ (P *ᵥ ψ)).re ≤ P.trace.re := by
  set Q : Matrix ι ι ℂ := 1 - proj ψ with hQ
  have hprojH : (proj ψ)ᴴ = proj ψ := by
    unfold proj; rw [Matrix.conjTranspose_vecMulVec, star_star]
  have hQH : Qᴴ = Q := by rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hprojH]
  have hpp : proj ψ * proj ψ = proj ψ := by
    unfold proj
    rw [Matrix.vecMulVec_mul_vecMulVec]
    have : star ψ ⬝ᵥ ψ = 1 := hψ
    rw [this, one_smul]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hpp]; abel
  have hpsd : (Qᴴ * P * Q).PosSemidef := hP.conjTranspose_mul_mul_same Q
  have h0 := hpsd.trace_nonneg
  have h0' : 0 ≤ (Qᴴ * P * Q).trace.re := (Complex.nonneg_iff.mp h0).1
  have htr : (Qᴴ * P * Q).trace = P.trace - star ψ ⬝ᵥ (P *ᵥ ψ) := by
    rw [hQH, Matrix.trace_mul_cycle, hQQ, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    congr 1
    rw [Matrix.trace_mul_comm]
    unfold proj
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [htr, Complex.sub_re] at h0'
  linarith

lemma expect_nonneg (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (ψ : ι → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (P *ᵥ ψ)).re :=
  (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg ψ)).1

/-- **Lower bound**: `tr X − 2⟨ψ|X|ψ⟩ ≤ ‖X‖₁`. -/
lemma tn_ge (hX : X.IsHermitian) (ψ : ι → ℂ) (hψ : IsUnitVec ψ) :
    X.trace.re - 2 * (star ψ ⬝ᵥ (X *ᵥ ψ)).re ≤ traceNorm X := by
  obtain ⟨P, N, hP, hN, hXPN, htr⟩ := tn_jordan X hX
  rw [← htr, hXPN, Matrix.trace_sub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
    Complex.sub_re]
  have h1 := expect_nonneg P hP ψ
  have h2 := expect_le_trace N hN ψ hψ
  linarith

lemma proj_trace (ψ : ι → ℂ) (hψ : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold proj; rw [Matrix.trace_vecMulVec, dotProduct_comm]; exact hψ

lemma proj_expect (ψ : ι → ℂ) (hψ : IsUnitVec ψ) : star ψ ⬝ᵥ (proj ψ *ᵥ ψ) = 1 := by
  unfold proj
  rw [Matrix.vecMulVec_mulVec]
  have : star ψ ⬝ᵥ ψ = 1 := hψ
  simp [this]

lemma proj_herm (ψ : ι → ℂ) : (proj ψ).IsHermitian := by
  unfold proj Matrix.IsHermitian; rw [Matrix.conjTranspose_vecMulVec, star_star]

lemma proj_psd (ψ : ι → ℂ) : (proj ψ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ

/-- **(L4)**: `1 − ⟨ψ|ρ|ψ⟩ ≤ T(ρ, ψψ*)` for a density `ρ`. -/
lemma fid_le_td (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (ψ : ι → ℂ)
    (hψ : IsUnitVec ψ) : 1 - (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re ≤ traceDist ρ (proj ψ) := by
  unfold traceDist
  have h := tn_ge (ρ - proj ψ) (hρ.1.sub (proj_herm ψ)) ψ hψ
  rw [Matrix.trace_sub, htr, proj_trace ψ hψ, Matrix.sub_mulVec, dotProduct_sub, proj_expect ψ hψ]
    at h
  simp only [sub_self, Complex.zero_re, Complex.sub_re, Complex.one_re] at h
  linarith

/-- `Δ³ = (1 − ab) Δ` for `Δ = |u⟩⟨u| − |ψ⟩⟨ψ|`. -/
lemma delta_cube (u ψ : ι → ℂ) (hu : IsUnitVec u) (hψ : IsUnitVec ψ) :
    (proj u - proj ψ) * (proj u - proj ψ) * (proj u - proj ψ) =
      (1 - (star u ⬝ᵥ ψ) * (star ψ ⬝ᵥ u)) • (proj u - proj ψ) := by
  have hu' : star u ⬝ᵥ u = 1 := hu
  have hψ' : star ψ ⬝ᵥ ψ = 1 := hψ
  unfold proj
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.vecMulVec_mul_vecMulVec, hu', hψ', one_smul,
    Matrix.vecMulVec_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

lemma delta_herm (u ψ : ι → ℂ) : (proj u - proj ψ).IsHermitian := (proj_herm u).sub (proj_herm ψ)

lemma herm_cube_zero (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (h : A * A * A = 0) : A = 0 := by
  have h4 : (A * A)ᴴ * (A * A) = 0 := by
    rw [Matrix.conjTranspose_mul, hA.eq, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  have h2 : A * A = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h4
  have h1 : Aᴴ * A = 0 := by rw [hA.eq]; exact h2
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h1

lemma ab_eq (u ψ : ι → ℂ) :
    (star u ⬝ᵥ ψ) * (star ψ ⬝ᵥ u) = ((Complex.normSq (star ψ ⬝ᵥ u) : ℝ) : ℂ) := by
  have : star u ⬝ᵥ ψ = star (star ψ ⬝ᵥ u) := by
    rw [Matrix.star_dotProduct]
  rw [this, Complex.normSq_eq_conj_mul_self]
  rfl

lemma herm_smul_real (r : ℝ) (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    ((r : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hM.eq]
  congr 1
  simp

/-- Pure-state Jordan decomposition: `‖|u⟩⟨u| − |ψ⟩⟨ψ|‖₁ ≤ 2√(1 − |⟨ψ,u⟩|²)`. -/
lemma pure_jordan (u ψ : ι → ℂ) (hu : IsUnitVec u) (hψ : IsUnitVec ψ) :
    ∃ P N : Matrix ι ι ℂ, P.PosSemidef ∧ N.PosSemidef ∧ proj u - proj ψ = P - N ∧
      P.trace.re + N.trace.re = 2 * Real.sqrt (1 - Complex.normSq (star ψ ⬝ᵥ u)) := by
  set D := proj u - proj ψ with hD
  set q : ℝ := Complex.normSq (star ψ ⬝ᵥ u) with hq
  have hcube : D * D * D = ((1 - q : ℝ) : ℂ) • D := by
    rw [hD, delta_cube u ψ hu hψ, ab_eq]; push_cast; rfl
  have hDH : D.IsHermitian := delta_herm u ψ
  have hab : (star u ⬝ᵥ ψ) * (star ψ ⬝ᵥ u) = ((q : ℝ) : ℂ) := ab_eq u ψ
  have hab' : (star ψ ⬝ᵥ u) * (star u ⬝ᵥ ψ) = ((q : ℝ) : ℂ) := by rw [mul_comm]; exact hab
  -- `tr D² = 2(1 − q)`
  have htrD2 : (D * D).trace.re = 2 * (1 - q) := by
    have hu' : star u ⬝ᵥ u = 1 := hu
    have hψ' : star ψ ⬝ᵥ ψ = 1 := hψ
    rw [hD]
    unfold proj
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.vecMulVec_mul_vecMulVec, hu', hψ', one_smul,
      Matrix.vecMulVec_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
    have e1 : u ⬝ᵥ star u = 1 := by rw [dotProduct_comm]; exact hu'
    have e2 : ψ ⬝ᵥ star ψ = 1 := by rw [dotProduct_comm]; exact hψ'
    have e3 : u ⬝ᵥ star ψ = star ψ ⬝ᵥ u := dotProduct_comm _ _
    have e4 : ψ ⬝ᵥ star u = star u ⬝ᵥ ψ := dotProduct_comm _ _
    rw [e1, e2, e3, e4]
    simp only [mul_one, hab, hab']
    simp
    ring
  by_cases hs : q = 1
  · have hD0 : D = 0 := by
      apply herm_cube_zero D hDH
      rw [hcube, hs]; simp
    refine ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by rw [hD0, sub_zero], ?_⟩
    rw [hs]; simp
  · have hq1 : q ≤ 1 := by
      have : 0 ≤ (D * D).trace.re := by
        have hpsd : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
        rw [hDH.eq] at hpsd
        exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
      linarith
    have hpos : 0 < 1 - q := by
      rcases lt_or_eq_of_le hq1 with h | h
      · linarith
      · exact absurd h hs
    set t : ℝ := Real.sqrt (1 - q) with ht
    have htpos : 0 < t := Real.sqrt_pos.mpr hpos
    have ht2 : t * t = 1 - q := Real.mul_self_sqrt hpos.le
    have hcube' : D * D * D = ((t : ℂ) * (t : ℂ)) • D := by
      rw [hcube, ← ht2]; push_cast; rfl
    have hDDH : (D * D).IsHermitian := by
      unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_mul, hDH.eq]
    set A := (t : ℂ) • D + D * D with hA
    set A' := (t : ℂ) • D - D * D with hA'
    have hAH : A.IsHermitian := (herm_smul_real t D hDH).add hDDH
    have hA'H : A'.IsHermitian := (herm_smul_real t D hDH).sub hDDH
    have hD4 : D * D * (D * D) = ((t : ℂ) * (t : ℂ)) • (D * D) := by
      rw [← Matrix.mul_assoc, hcube', Matrix.smul_mul]
    have hD3' : D * (D * D) = ((t : ℂ) * (t : ℂ)) • D := by
      rw [← Matrix.mul_assoc, hcube']
    have hAA : A * A = (2 * (t : ℂ) * t * t) • D + (2 * (t : ℂ) * t) • (D * D) := by
      rw [hA]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hD4, hD3']
      rw [Matrix.mul_assoc D D D, hD3']
      module
    have hA'A' : A' * A' = (-(2 * (t : ℂ) * t * t)) • D + (2 * (t : ℂ) * t) • (D * D) := by
      rw [hA']
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hD4, hD3']
      rw [Matrix.mul_assoc D D D, hD3']
      module
    set c : ℝ := (4 * t * t * t)⁻¹ with hc
    have hc0 : (0 : ℂ) ≤ (c : ℂ) := Complex.zero_le_real.mpr (by positivity)
    have hct : (c : ℂ) * (4 * (t : ℂ) * t * t) = 1 := by
      rw [hc]; push_cast
      have : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
      field_simp
    refine ⟨(c : ℂ) • (Aᴴ * A), (c : ℂ) • (A'ᴴ * A'),
      (Matrix.posSemidef_conjTranspose_mul_self A).smul hc0,
      (Matrix.posSemidef_conjTranspose_mul_self A').smul hc0, ?_, ?_⟩
    · rw [hAH.eq, hA'H.eq, hAA, hA'A', ← smul_sub]
      have : (2 * (t : ℂ) * t * t) • D + (2 * (t : ℂ) * t) • (D * D) -
          ((-(2 * (t : ℂ) * t * t)) • D + (2 * (t : ℂ) * t) • (D * D)) =
          (4 * (t : ℂ) * t * t) • D := by module
      rw [this, smul_smul, hct, one_smul]
    · rw [hAH.eq, hA'H.eq, hAA, hA'A']
      have htrD : D.trace = 0 := by
        rw [hD, Matrix.trace_sub, proj_trace u hu, proj_trace ψ hψ, sub_self]
      simp only [Matrix.trace_smul, Matrix.trace_add, htrD, smul_eq_mul, mul_zero, zero_add]
      have htrDD : (D * D).trace = ((2 * (1 - q) : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [htrD2]; simp
        · have := hDDH
          -- the trace of a Hermitian matrix is real
          have him : ((D * D).trace).im = 0 := by
            have h1 : star (D * D).trace = (D * D).trace := by
              rw [← Matrix.trace_conjTranspose, hDDH.eq]
            have := congrArg Complex.im h1
            simp at this
            linarith
          rw [him]; simp
      rw [htrDD, ← ht2]
      push_cast
      rw [← Complex.add_re]
      have : (c : ℂ) * (2 * (t : ℂ) * t * (2 * (t * t))) + (c : ℂ) * (2 * (t : ℂ) * t * (2 * (t * t)))
          = ((2 * t : ℝ) : ℂ) := by
        rw [hc]; push_cast
        have : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
        field_simp
        ring
      rw [this, Complex.ofReal_re]

lemma q_le_one (u ψ : ι → ℂ) (hu : IsUnitVec u) (hψ : IsUnitVec ψ) :
    Complex.normSq (star ψ ⬝ᵥ u) ≤ 1 := by
  have h := expect_le_trace (proj u) (proj_psd u) ψ hψ
  rw [proj_trace u hu] at h
  have e : star ψ ⬝ᵥ (proj u *ᵥ ψ) = ((Complex.normSq (star ψ ⬝ᵥ u) : ℝ) : ℂ) := by
    unfold proj
    rw [Matrix.vecMulVec_mulVec]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dotProduct_smul, smul_eq_mul]
    rw [← ab_eq u ψ, mul_comm]
  rw [e] at h
  simpa using h

/-- Spectral decomposition of a Hermitian matrix into rank-one projectors. -/
lemma spec_decomp (hX : X.IsHermitian) :
    X = ∑ i, ((hX.eigenvalues i : ℝ) : ℂ) • proj (⇑(hX.eigenvectorBasis i)) := by
  have hs := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_lhs => rw [hs]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, proj, Matrix.vecMulVec_apply, Matrix.star_apply,
    Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_comm ((hX.eigenvectorBasis i).ofLp a), mul_assoc] <;> rfl

lemma eigvec_unit (hX : X.IsHermitian) (i : ι) : IsUnitVec (⇑(hX.eigenvectorBasis i)) := by
  unfold IsUnitVec
  have h := hX.eigenvectorBasis.orthonormal.1 i
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  rw [inner_self_eq_norm_sq_to_K, h]
  simp

lemma eig_sum (hX : X.IsHermitian) : ∑ i, hX.eigenvalues i = X.trace.re := by
  conv_rhs => rw [spec_decomp X hX]
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.trace_smul, proj_trace _ (eigvec_unit X hX i)]
  simp

/-- **(L3)**: `T(ρ, ψψ*)² ≤ 1 − ⟨ψ|ρ|ψ⟩` for a density `ρ`. -/
lemma td_sq_le (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (ψ : ι → ℂ)
    (hψ : IsUnitVec ψ) : traceDist ρ (proj ψ) ^ 2 ≤ 1 - (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re := by
  have hH := hρ.1
  set lam := hH.eigenvalues with hlam
  set v : ι → ι → ℂ := fun i => ⇑(hH.eigenvectorBasis i) with hv
  have hv1 : ∀ i, IsUnitVec (v i) := fun i => eigvec_unit ρ hH i
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hρ.eigenvalues_nonneg i
  have hl1 : ∑ i, lam i = 1 := by rw [hlam, eig_sum ρ hH, htr]; simp
  have hdec : ρ = ∑ i, ((lam i : ℝ) : ℂ) • proj (v i) := spec_decomp ρ hH
  set q : ι → ℝ := fun i => Complex.normSq (star ψ ⬝ᵥ v i) with hq
  choose P N hP hN hPN htrPN using fun i => pure_jordan (v i) ψ (hv1 i) hψ
  have hdiff : ρ - proj ψ = ∑ i, ((lam i : ℝ) : ℂ) • P i - ∑ i, ((lam i : ℝ) : ℂ) • N i := by
    rw [← Finset.sum_sub_distrib]
    have e : proj ψ = ∑ i, ((lam i : ℝ) : ℂ) • proj ψ := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hl1]; simp
    conv_lhs => rw [hdec, e]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← smul_sub, ← smul_sub, hPN i]
  have hl0' : ∀ i, (0 : ℂ) ≤ ((lam i : ℝ) : ℂ) := fun i => Complex.zero_le_real.mpr (hl0 i)
  have hPs : (∑ i, ((lam i : ℝ) : ℂ) • P i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => (hP i).smul (hl0' i))
  have hNs : (∑ i, ((lam i : ℝ) : ℂ) • N i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => (hN i).smul (hl0' i))
  have htn := tn_le (ρ - proj ψ) _ _ (hρ.1.sub (proj_herm ψ)) hPs hNs hdiff
  have htrs : (∑ i, ((lam i : ℝ) : ℂ) • P i).trace.re + (∑ i, ((lam i : ℝ) : ℂ) • N i).trace.re =
      ∑ i, lam i * (2 * Real.sqrt (1 - q i)) := by
    rw [Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← mul_add, htrPN i]
  rw [htrs] at htn
  have hTD : traceDist ρ (proj ψ) ≤ ∑ i, lam i * Real.sqrt (1 - q i) := by
    unfold traceDist
    have : ∑ i, lam i * (2 * Real.sqrt (1 - q i)) = 2 * ∑ i, lam i * Real.sqrt (1 - q i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this] at htn
    linarith
  have hTD0 : 0 ≤ traceDist ρ (proj ψ) := by
    unfold traceDist
    have := tn_nonneg (ρ - proj ψ) (hρ.1.sub (proj_herm ψ))
    linarith
  have hq1 : ∀ i, q i ≤ 1 := fun i => q_le_one (v i) ψ (hv1 i) hψ
  have hCS : (∑ i, lam i * Real.sqrt (1 - q i)) ^ 2 ≤ ∑ i, lam i * (1 - q i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (lam i))
      (fun i => Real.sqrt (lam i) * Real.sqrt (1 - q i))
    have e1 : ∀ i, Real.sqrt (lam i) * (Real.sqrt (lam i) * Real.sqrt (1 - q i)) =
        lam i * Real.sqrt (1 - q i) := by
      intro i; rw [← mul_assoc, Real.mul_self_sqrt (hl0 i)]
    have e2 : ∀ i, Real.sqrt (lam i) ^ 2 = lam i := fun i => Real.sq_sqrt (hl0 i)
    have e3 : ∀ i, (Real.sqrt (lam i) * Real.sqrt (1 - q i)) ^ 2 = lam i * (1 - q i) := by
      intro i; rw [mul_pow, Real.sq_sqrt (hl0 i), Real.sq_sqrt (by linarith [hq1 i])]
    simp only [e1, e2, e3, hl1, one_mul] at h
    exact h
  have hF : (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re = ∑ i, lam i * q i := by
    rw [hdec, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    unfold proj
    rw [Matrix.vecMulVec_mulVec]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dotProduct_smul, smul_eq_mul]
    rw [mul_comm, ab_eq]
    simp [hq]
  have hsum : ∑ i, lam i * (1 - q i) = 1 - ∑ i, lam i * q i := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hl1]
  rw [hF, ← hsum]
  calc traceDist ρ (proj ψ) ^ 2 ≤ (∑ i, lam i * Real.sqrt (1 - q i)) ^ 2 :=
        pow_le_pow_left₀ hTD0 hTD 2
    _ ≤ _ := hCS

end TN

section Seq

variable {S : Type} [Fintype S] [DecidableEq S] {H : Type} [Fintype H]

/-- Sequential composition of linear maps along an outcome sequence. -/
def gseq {k : ℕ} (M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (h : Fin k → H)
    (ρ : Matrix S S ℂ) : Matrix S S ℂ :=
  (List.finRange k).foldl (fun σ i => M i (h i) σ) ρ

lemma gseq_zero (M : Fin 0 → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (h : Fin 0 → H) (ρ) :
    gseq M h ρ = ρ := by
  simp [gseq]

lemma gseq_succ {k : ℕ} (M : Fin (k + 1) → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ))
    (h : Fin (k + 1) → H) (ρ) :
    gseq M h ρ = gseq (fun i => M i.succ) (fun i => h i.succ) (M 0 (h 0) ρ) := by
  unfold gseq
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]

lemma gseq_sub {k : ℕ} (M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (h : Fin k → H)
    (A B : Matrix S S ℂ) : gseq M h (A - B) = gseq M h A - gseq M h B := by
  induction k generalizing A B with
  | zero => simp [gseq_zero]
  | succ k ih => rw [gseq_succ, gseq_succ, gseq_succ, map_sub, ih]

lemma gseq_sum {k : ℕ} (M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (h : Fin k → H)
    {A : Type} [Fintype A] (f : A → Matrix S S ℂ) :
    gseq M h (∑ a, f a) = ∑ a, gseq M h (f a) := by
  induction k generalizing f with
  | zero => simp [gseq_zero]
  | succ k ih =>
    rw [gseq_succ, map_sum, ih]
    exact Finset.sum_congr rfl (fun a _ => (gseq_succ M h (f a)).symm)

/-- Averaged sequential map. -/
def avgS {k : ℕ} (M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (ρ : Matrix S S ℂ) :
    Matrix S S ℂ :=
  ∑ h : Fin k → H, gseq M h ρ

lemma avgS_zero (M : Fin 0 → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (ρ) : avgS M ρ = ρ := by
  unfold avgS
  rw [Fintype.sum_unique]
  exact gseq_zero M _ ρ

lemma avgS_succ {k : ℕ} (M : Fin (k + 1) → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (ρ) :
    avgS M ρ = avgS (fun i => M i.succ) (∑ a, M 0 a ρ) := by
  unfold avgS
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => H)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h' _ => ?_)
  rw [gseq_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [gseq_succ]
  simp

lemma avgS_sub {k : ℕ} (M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) (A B) :
    avgS M (A - B) = avgS M A - avgS M B := by
  unfold avgS
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun h _ => gseq_sub M h A B)

/-- The hypotheses on each instrument: positive and trace preserving on average. -/
structure GoodFam {k : ℕ} (M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)) : Prop where
  pos : ∀ i a (ρ : Matrix S S ℂ), ρ.PosSemidef → (M i a ρ).PosSemidef
  tp : ∀ i (ρ : Matrix S S ℂ), ∑ a, (M i a ρ).trace = ρ.trace

lemma GoodFam.succ {k : ℕ} {M : Fin (k + 1) → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)}
    (hM : GoodFam M) : GoodFam (fun i => M i.succ) :=
  ⟨fun i a ρ hρ => hM.pos i.succ a ρ hρ, fun i ρ => hM.tp i.succ ρ⟩

lemma gseq_psd {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (h : Fin k → H) (ρ : Matrix S S ℂ) (hρ : ρ.PosSemidef) : (gseq M h ρ).PosSemidef := by
  induction k generalizing ρ with
  | zero => rw [gseq_zero]; exact hρ
  | succ k ih => rw [gseq_succ]; exact ih hM.succ _ _ (hM.pos 0 _ ρ hρ)

lemma avgS_psd {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (ρ : Matrix S S ℂ) (hρ : ρ.PosSemidef) : (avgS M ρ).PosSemidef :=
  Matrix.posSemidef_sum _ (fun h _ => gseq_psd hM h ρ hρ)

lemma avgS_tp {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (ρ : Matrix S S ℂ) : (avgS M ρ).trace = ρ.trace := by
  induction k generalizing ρ with
  | zero => rw [avgS_zero]
  | succ k ih =>
    rw [avgS_succ, ih hM.succ, Matrix.trace_sum]
    exact hM.tp 0 ρ

lemma avgS_contract {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (Y : Matrix S S ℂ) (hY : Y.IsHermitian) : traceNorm (avgS M Y) ≤ traceNorm Y :=
  tn_contract (avgS M) (avgS_sub M) (avgS_psd hM)
    (fun P _ => by rw [avgS_tp hM]) Y hY

lemma avgS_herm {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (Y : Matrix S S ℂ) (hY : Y.IsHermitian) : (avgS M Y).IsHermitian := by
  obtain ⟨P, N, hP, hN, hYPN, _⟩ := tn_jordan Y hY
  rw [hYPN, avgS_sub]
  exact (avgS_psd hM P hP).1.sub (avgS_psd hM N hN).1

lemma avg1_herm {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (i : Fin k) (Y : Matrix S S ℂ) (hY : Y.IsHermitian) : (∑ a, M i a Y).IsHermitian := by
  obtain ⟨P, N, hP, hN, hYPN, _⟩ := tn_jordan Y hY
  rw [hYPN]
  simp only [map_sub, Finset.sum_sub_distrib]
  exact (Matrix.posSemidef_sum _ (fun a _ => hM.pos i a P hP)).1.sub
    (Matrix.posSemidef_sum _ (fun a _ => hM.pos i a N hN)).1

/-- **Hybrid bound** for sequential repetition. -/
lemma avgS_hybrid {k : ℕ} {M : Fin k → H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ)} (hM : GoodFam M)
    (X : Matrix S S ℂ) (hX : X.PosSemidef) (ε : ℝ)
    (h1 : ∀ i, traceNorm (∑ a, M i a X - X) ≤ ε) :
    traceNorm (avgS M X - X) ≤ k * ε := by
  induction k with
  | zero => rw [avgS_zero, sub_self, tn_zero]; simp
  | succ k ih =>
    rw [avgS_succ]
    have e : avgS (fun i => M i.succ) (∑ a, M 0 a X) - X =
        avgS (fun i => M i.succ) (∑ a, M 0 a X - X) + (avgS (fun i => M i.succ) X - X) := by
      rw [avgS_sub]; abel
    rw [e]
    have hD : (∑ a, M 0 a X - X).IsHermitian := (avg1_herm hM 0 X hX.1).sub hX.1
    have hE : (avgS (fun i => M i.succ) X - X).IsHermitian := (avgS_herm hM.succ X hX.1).sub hX.1
    calc traceNorm (avgS (fun i => M i.succ) (∑ a, M 0 a X - X) + (avgS (fun i => M i.succ) X - X))
        ≤ traceNorm (avgS (fun i => M i.succ) (∑ a, M 0 a X - X)) +
            traceNorm (avgS (fun i => M i.succ) X - X) :=
          tn_add_le _ _ (avgS_herm hM.succ _ hD) hE
      _ ≤ traceNorm (∑ a, M 0 a X - X) + k * ε :=
          add_le_add (avgS_contract hM.succ _ hD) (ih hM.succ (fun i => h1 i.succ))
      _ ≤ ε + k * ε := by linarith [h1 0]
      _ = ((k + 1 : ℕ) : ℝ) * ε := by push_cast; ring

end Seq

section OneShot

variable {S : Type} [Fintype S] [DecidableEq S]

lemma psd_trace_zero {σ : Matrix S S ℂ} (hσ : σ.PosSemidef) (h : σ.trace.re = 0) : σ = 0 := by
  have him : σ.trace.im = 0 := (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm
  have : σ.trace = 0 := Complex.ext (by simpa using h) (by simpa using him)
  exact (hσ.trace_eq_zero_iff).mp this

lemma trace_re_nonneg {σ : Matrix S S ℂ} (hσ : σ.PosSemidef) : 0 ≤ σ.trace.re :=
  (Complex.nonneg_iff.mp hσ.trace_nonneg).1

/-- **One-shot bound** from the preservation guarantee. -/
lemma oneshot {H : Type} [Fintype H] (A : H → (Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ))
    (hpos : ∀ a (ρ : Matrix S S ℂ), ρ.PosSemidef → (A a ρ).PosSemidef)
    (htp : ∀ ρ : Matrix S S ℂ, ∑ a, (A a ρ).trace = ρ.trace)
    (φ : S → ℂ) (hφ : IsUnitVec φ) (δ β : ℝ) (hδ : 0 ≤ δ) (G : H → Prop) [DecidablePred G]
    (hG : ∀ a, G a → traceDist (((A a (proj φ)).trace.re)⁻¹ • A a (proj φ)) (proj φ) ≤ δ)
    (hprob : 1 - β ≤ ∑ a, if G a then (A a (proj φ)).trace.re else 0) :
    traceNorm (∑ a, A a (proj φ) - proj φ) ≤ 2 * (δ + β) := by
  set X := proj φ with hX
  set p : H → ℝ := fun a => (A a X).trace.re with hp
  have hp0 : ∀ a, 0 ≤ p a := fun a => trace_re_nonneg (hpos a X (proj_psd φ))
  have hp1 : ∑ a, p a = 1 := by
    have := htp X
    rw [hX, proj_trace φ hφ] at this
    have := congrArg Complex.re this
    simpa [hp, Complex.re_sum] using this
  have hsplit : ∑ a, A a X - X = ∑ a, (A a X - ((p a : ℝ) : ℂ) • X) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, hp1]
    simp
  have hXpsd : X.PosSemidef := proj_psd φ
  have hterm : ∀ a, traceNorm (A a X - ((p a : ℝ) : ℂ) • X) ≤
      if G a then 2 * δ * p a else 2 * p a := by
    intro a
    have hσ := hpos a X hXpsd
    have hpX : (((p a : ℝ) : ℂ) • X).PosSemidef :=
      hXpsd.smul (Complex.zero_le_real.mpr (hp0 a))
    have hcrude : traceNorm (A a X - ((p a : ℝ) : ℂ) • X) ≤ 2 * p a := by
      have := tn_psd_diff _ _ hσ hpX
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hX, proj_trace φ hφ] at this
      simp only [Complex.one_re, mul_one] at this
      linarith [this]
    split_ifs with hGa
    · rcases eq_or_lt_of_le (hp0 a) with h0 | hpos'
      · have hz : A a X = 0 := psd_trace_zero hσ h0.symm
        rw [← h0]
        have : A a X - ((0 : ℝ) : ℂ) • X = 0 := by rw [hz]; simp
        rw [this, tn_zero]; simp
      · have e : A a X - ((p a : ℝ) : ℂ) • X =
            ((p a : ℝ) : ℂ) • ((((p a)⁻¹ : ℝ) : ℂ) • A a X - X) := by
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos'.ne', Complex.ofReal_one,
            one_smul]
        have hH : ((((p a)⁻¹ : ℝ) : ℂ) • A a X - X).IsHermitian :=
          (herm_smul_real _ _ hσ.1).sub hXpsd.1
        rw [e]
        refine (tn_smul_le (p a) (hp0 a) _ hH).trans ?_
        have hd := hG a hGa
        unfold traceDist at hd
        have : traceNorm ((((p a)⁻¹ : ℝ) : ℂ) • A a X - X) ≤ 2 * δ := by
          have e2 : ((A a X).trace.re)⁻¹ • A a X = (((p a)⁻¹ : ℝ) : ℂ) • A a X := by
            rw [hp]; rfl
          rw [e2] at hd
          linarith
        nlinarith [hp0 a]
    · exact hcrude
  rw [hsplit]
  have hherm : ∀ a, (A a X - ((p a : ℝ) : ℂ) • X).IsHermitian := fun a =>
    (hpos a X hXpsd).1.sub (herm_smul_real _ _ hXpsd.1)
  refine (tn_sum_le _ hherm).trans ?_
  refine (Finset.sum_le_sum (fun a _ => hterm a)).trans ?_
  -- `Σ (if G then 2δp else 2p) ≤ 2δ + 2β`
  have hsG : ∑ a, (if G a then p a else 0) ≤ 1 := by
    rw [← hp1]; exact Finset.sum_le_sum (fun a _ => by split_ifs <;> linarith [hp0 a])
  have hrw : ∑ a, (if G a then 2 * δ * p a else 2 * p a) =
      2 * δ * ∑ a, (if G a then p a else 0) + 2 * (1 - ∑ a, (if G a then p a else 0)) := by
    calc ∑ a, (if G a then 2 * δ * p a else 2 * p a)
        = ∑ a, (2 * δ * (if G a then p a else 0) + 2 * (p a - if G a then p a else 0)) :=
          Finset.sum_congr rfl (fun a _ => by split_ifs <;> ring)
      _ = 2 * δ * ∑ a, (if G a then p a else 0) + 2 * (∑ a, p a - ∑ a, (if G a then p a else 0)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = _ := by rw [hp1]
  rw [hrw]
  have hprob' : 1 - β ≤ ∑ a, (if G a then p a else 0) := hprob
  nlinarith

/-- **Conditional states** (Markov on the squared trace distance). -/
lemma cond_bound {J : Type} [Fintype J] (σ : J → Matrix S S ℂ) (hσ : ∀ j, (σ j).PosSemidef)
    (htr : (∑ j, σ j).trace = 1) (φ : S → ℂ) (hφ : IsUnitVec φ) (ε τ : ℝ) (hτ : 0 < τ)
    (hd : traceDist (∑ j, σ j) (proj φ) ≤ ε) :
    (∑ j, if τ < traceDist (((σ j).trace.re)⁻¹ • σ j) (proj φ) then (σ j).trace.re else 0) ≤
      ε / τ ^ 2 := by
  set p : J → ℝ := fun j => (σ j).trace.re
  have hp0 : ∀ j, 0 ≤ p j := fun j => trace_re_nonneg (hσ j)
  have hterm : ∀ j, (if τ < traceDist ((p j)⁻¹ • σ j) (proj φ) then p j else 0) ≤
      (p j - (star φ ⬝ᵥ (σ j *ᵥ φ)).re) / τ ^ 2 := by
    intro j
    rcases eq_or_lt_of_le (hp0 j) with h0 | hpos
    · have hz : σ j = 0 := psd_trace_zero (hσ j) h0.symm
      have : p j = 0 := h0.symm
      simp only [this, hz]
      simp
    · have hρ : ((((p j)⁻¹ : ℝ) : ℂ) • σ j).PosSemidef :=
        (hσ j).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (hp0 j)))
      have hρtr : ((((p j)⁻¹ : ℝ) : ℂ) • σ j).trace = 1 := by
        rw [Matrix.trace_smul, smul_eq_mul]
        have him : (σ j).trace.im = 0 := (Complex.nonneg_iff.mp (hσ j).trace_nonneg).2.symm
        have e : (σ j).trace = ((p j : ℝ) : ℂ) := Complex.ext (by simp [p]) (by simp [him])
        rw [e, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
      have hsq := td_sq_le _ hρ hρtr φ hφ
      have hcoe : ((p j)⁻¹ • σ j) = ((((p j)⁻¹ : ℝ) : ℂ) • σ j) := rfl
      rw [hcoe]
      have hexp : (star φ ⬝ᵥ (((((p j)⁻¹ : ℝ) : ℂ) • σ j) *ᵥ φ)).re =
          (p j)⁻¹ * (star φ ⬝ᵥ (σ j *ᵥ φ)).re := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hexp] at hsq
      have hD0 : 0 ≤ traceDist ((((p j)⁻¹ : ℝ) : ℂ) • σ j) (proj φ) := by
        unfold traceDist
        have := tn_nonneg _ (hρ.1.sub (proj_herm φ))
        linarith
      split_ifs with hgt
      · rw [le_div_iff₀ (by positivity)]
        have h1 : τ ^ 2 ≤ traceDist ((((p j)⁻¹ : ℝ) : ℂ) • σ j) (proj φ) ^ 2 :=
          pow_le_pow_left₀ hτ.le hgt.le 2
        have h2 : p j * (traceDist ((((p j)⁻¹ : ℝ) : ℂ) • σ j) (proj φ) ^ 2) ≤
            p j - (star φ ⬝ᵥ (σ j *ᵥ φ)).re := by
          have := mul_le_mul_of_nonneg_left hsq (hp0 j)
          rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
          exact this
        nlinarith
      · apply div_nonneg _ (by positivity)
        have : (p j)⁻¹ * (star φ ⬝ᵥ (σ j *ᵥ φ)).re ≤ 1 := by
          nlinarith [sq_nonneg (traceDist ((((p j)⁻¹ : ℝ) : ℂ) • σ j) (proj φ))]
        have h3 := mul_le_mul_of_nonneg_left this (hp0 j)
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at h3
        linarith
  refine (Finset.sum_le_sum (fun j _ => hterm j)).trans ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsumpsd : (∑ j, σ j).PosSemidef := Matrix.posSemidef_sum _ (fun j _ => hσ j)
  have hF := fid_le_td _ hsumpsd htr φ hφ
  have e : ∑ j, (p j - (star φ ⬝ᵥ (σ j *ᵥ φ)).re) = 1 - (star φ ⬝ᵥ ((∑ j, σ j) *ᵥ φ)).re := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ j, p j = 1 := by
      have := congrArg Complex.re htr
      simpa [p, Matrix.trace_sum, Complex.re_sum] using this
    rw [h1, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [e]
  linarith

end OneShot

section Inst

variable {R : Type} [Fintype R] [DecidableEq R] {B : Type} [Fintype B] [DecidableEq B]

/-- The CP map of one outcome: `ρ ↦ Σ_j (K_j ⊗ 1) ρ (K_j ⊗ 1)†`. -/
def kmap {nk : ℕ} (K : Fin nk → Matrix R R ℂ) : Matrix (R × B) (R × B) ℂ →ₗ[ℂ] Matrix (R × B) (R × B) ℂ where
  toFun ρ := ∑ j, (K j ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K j ⊗ₖ (1 : Matrix B B ℂ))ᴴ
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

lemma kmap_psd {nk : ℕ} (K : Fin nk → Matrix R R ℂ) (ρ : Matrix (R × B) (R × B) ℂ)
    (hρ : ρ.PosSemidef) : (kmap (B := B) K ρ).PosSemidef :=
  Matrix.posSemidef_sum _ (fun j _ => hρ.mul_mul_conjTranspose_same _)

lemma sum_kron {X : Type} [Fintype X] (M : X → Matrix R R ℂ) (N : Matrix B B ℂ) :
    ∑ x, (M x ⊗ₖ N) = (∑ x, M x) ⊗ₖ N := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

lemma kmap_tp {H : Type} [Fintype H] {nk : ℕ} (K : H → Fin nk → Matrix R R ℂ)
    (hK : ∑ a, ∑ j, (K a j)ᴴ * K a j = 1) (ρ : Matrix (R × B) (R × B) ℂ) :
    ∑ a, (kmap (B := B) (K a) ρ).trace = ρ.trace := by
  have e : ∀ a, (kmap (B := B) (K a) ρ).trace =
      ((∑ j, (K a j)ᴴ * K a j) ⊗ₖ (1 : Matrix B B ℂ) * ρ).trace := by
    intro a
    show (∑ j, (K a j ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K a j ⊗ₖ (1 : Matrix B B ℂ))ᴴ).trace = _
    rw [Matrix.trace_sum, ← sum_kron, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [e]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_kron, hK, Matrix.one_kronecker_one, Matrix.one_mul]

end Inst

section SeqFinal

variable {w : ℕ} {H : Type} [Fintype H] {B : Type} [Fintype B] [DecidableEq B]

lemma inst_oneshot (I : Instrument w H) (hTP : I.IsTP) (valid : QCatCVQC.Bits w → Prop) (δ β : ℝ)
    (hδ : 0 ≤ δ) (hP : I.Preserves valid δ β) (φ : QCatCVQC.Bits w × B → ℂ) (hφ : IsUnitVec φ)
    (hval : ∀ p, φ p ≠ 0 → valid p.1) :
    traceNorm (∑ a, I.apply a (proj φ) - proj φ) ≤ 2 * (δ + β) := by
  classical
  exact oneshot (fun a => kmap (B := B) (I.K a)) (fun a ρ hρ => kmap_psd _ ρ hρ)
    (fun ρ => kmap_tp I.K hTP ρ) φ hφ δ β hδ
    (fun a => I.acc a = true ∧
      traceDist (((I.apply a (proj φ)).trace.re)⁻¹ • I.apply a (proj φ)) (proj φ) ≤ δ)
    (fun a ha => ha.2) (hP B φ hφ hval)

lemma seq_part (valid : QCatCVQC.Bits w → Prop) (δ β : ℝ) (hδ : 0 ≤ δ) (ψ : QCatCVQC.Bits w × B → ℂ)
    (hψ : IsUnitVec ψ) (hval : ∀ p, ψ p ≠ 0 → valid p.1) (k : ℕ) (I : Fin k → Instrument w H)
    (hTP : ∀ i, (I i).IsTP) (hP : ∀ i, (I i).Preserves valid δ β) :
    traceDist (∑ h : Fin k → H, seqApply I h (proj ψ)) (proj ψ) ≤ k * (δ + β) ∧
      ∀ τ : ℝ, 0 < τ → (∑ h : Fin k → H,
        if τ < traceDist (((seqApply I h (proj ψ)).trace.re)⁻¹ • seqApply I h (proj ψ)) (proj ψ)
        then (seqApply I h (proj ψ)).trace.re else 0) ≤ k * (δ + β) / τ ^ 2 := by
  set M : Fin k → H → (Matrix (QCatCVQC.Bits w × B) (QCatCVQC.Bits w × B) ℂ →ₗ[ℂ] Matrix (QCatCVQC.Bits w × B) (QCatCVQC.Bits w × B) ℂ) :=
    fun i a => kmap (B := B) ((I i).K a) with hM
  have hseq : ∀ h, seqApply I h (proj ψ) = gseq M h (proj ψ) := fun h => rfl
  have hGF : GoodFam M := ⟨fun i a ρ hρ => kmap_psd _ ρ hρ, fun i ρ => kmap_tp (I i).K (hTP i) ρ⟩
  have hsum : ∑ h : Fin k → H, seqApply I h (proj ψ) = avgS M (proj ψ) := rfl
  have hhyb := avgS_hybrid hGF (proj ψ) (proj_psd ψ) (2 * (δ + β))
    (fun i => inst_oneshot (I i) (hTP i) valid δ β hδ (hP i) ψ hψ hval)
  have hTD : traceDist (∑ h : Fin k → H, seqApply I h (proj ψ)) (proj ψ) ≤ k * (δ + β) := by
    rw [hsum]; unfold traceDist
    have : (k : ℝ) * (2 * (δ + β)) = 2 * (k * (δ + β)) := by ring
    linarith
  refine ⟨hTD, fun τ hτ => ?_⟩
  have htr : (∑ h : Fin k → H, seqApply I h (proj ψ)).trace = 1 := by
    rw [hsum, avgS_tp hGF, proj_trace ψ hψ]
  exact cond_bound (fun h => seqApply I h (proj ψ))
    (fun h => by rw [hseq]; exact gseq_psd hGF h _ (proj_psd ψ)) htr ψ hψ _ τ hτ hTD

end SeqFinal

section Reidx

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma trace_sub_equiv (A : Matrix ι ι ℂ) (e : κ ≃ ι) : (A.submatrix e e).trace = A.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => A i i)

lemma tn_sub_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (e : κ ≃ ι) :
    traceNorm (A.submatrix e e) ≤ traceNorm A := by
  obtain ⟨P, N, hP, hN, hAPN, htr⟩ := tn_jordan A hA
  have h := tn_le (A.submatrix e e) (P.submatrix e e) (N.submatrix e e)
    (hA.submatrix e) (hP.submatrix e) (hN.submatrix e) (by rw [hAPN]; rfl)
  rw [trace_sub_equiv, trace_sub_equiv, htr] at h
  exact h

lemma proj_sub (φ : ι → ℂ) (e : κ → ι) : (proj φ).submatrix e e = proj (φ ∘ e) := by
  ext a b; simp [proj, Matrix.vecMulVec_apply]

lemma sum_sub {X : Type} [Fintype X] (A : X → Matrix ι ι ℂ) (e : κ → ι) :
    (∑ x, A x).submatrix e e = ∑ x, (A x).submatrix e e := by
  ext a b; simp [Matrix.sum_apply]

end Reidx

section OnCopy

variable {w k : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- `Y × B ≃ Bits w × (rest × B)`, singling out copy `i`. -/
def Eq_i (i : Fin k) : (Fin k → QCatCVQC.Bits w) × B ≃
    QCatCVQC.Bits w × (({j : Fin k // j ≠ i} → QCatCVQC.Bits w) × B) :=
  ((Equiv.piSplitAt i (fun _ => QCatCVQC.Bits w)).prodCongr (Equiv.refl B)).trans
    (Equiv.prodAssoc _ _ _)

lemma onCopy_kron (i : Fin k) (M : Matrix (QCatCVQC.Bits w) (QCatCVQC.Bits w) ℂ) :
    onCopy i M ⊗ₖ (1 : Matrix B B ℂ) =
      (M ⊗ₖ (1 : Matrix (({j : Fin k // j ≠ i} → QCatCVQC.Bits w) × B)
        (({j : Fin k // j ≠ i} → QCatCVQC.Bits w) × B) ℂ)).submatrix (Eq_i i) (Eq_i i) := by
  ext ⟨y, b⟩ ⟨y', b'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, onCopy, Matrix.of_apply, Eq_i,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map,
    Equiv.piSplitAt, Equiv.coe_fn_mk, Equiv.refl_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : ∀ j, j ≠ i → y j = y' j
  · have h1' : (fun j : {j : Fin k // j ≠ i} => y (j : Fin k)) =
        (fun j : {j : Fin k // j ≠ i} => y' (j : Fin k)) := funext (fun j => h1 j.1 j.2)
    rw [if_pos h1]
    simp only [h1', true_and]
  · have h1' : ¬ (fun j : {j : Fin k // j ≠ i} => y (j : Fin k)) =
        (fun j : {j : Fin k // j ≠ i} => y' (j : Fin k)) := by
      intro h; apply h1; intro j hj; exact congrFun h ⟨j, hj⟩
    rw [if_neg h1]
    simp [h1']

end OnCopy

section ParMaps

variable {w n : ℕ} {H : Type} [Fintype H] {B : Type} [Fintype B] [DecidableEq B]

lemma kmap_onCopy (i : Fin n) {nk : ℕ} (K : Fin nk → Matrix (QCatCVQC.Bits w) (QCatCVQC.Bits w) ℂ)
    (σ : Matrix ((Fin n → QCatCVQC.Bits w) × B) ((Fin n → QCatCVQC.Bits w) × B) ℂ) :
    kmap (B := B) (fun j => onCopy i (K j)) σ =
      (kmap (B := ({j : Fin n // j ≠ i} → QCatCVQC.Bits w) × B) K
        (σ.submatrix (Eq_i i).symm (Eq_i i).symm)).submatrix (Eq_i i) (Eq_i i) := by
  have hσ : σ = (σ.submatrix (Eq_i (B := B) i).symm (Eq_i i).symm).submatrix (Eq_i i) (Eq_i i) := by
    rw [Matrix.submatrix_submatrix]; simp
  show ∑ j, (onCopy i (K j) ⊗ₖ (1 : Matrix B B ℂ)) * σ * (onCopy i (K j) ⊗ₖ (1 : Matrix B B ℂ))ᴴ =
    (∑ j, (K j ⊗ₖ (1 : Matrix (({j : Fin n // j ≠ i} → QCatCVQC.Bits w) × B)
        (({j : Fin n // j ≠ i} → QCatCVQC.Bits w) × B) ℂ)) *
      (σ.submatrix (Eq_i i).symm (Eq_i i).symm) *
      (K j ⊗ₖ (1 : Matrix (({j : Fin n // j ≠ i} → QCatCVQC.Bits w) × B)
        (({j : Fin n // j ≠ i} → QCatCVQC.Bits w) × B) ℂ))ᴴ).submatrix (Eq_i i) (Eq_i i)
  rw [sum_sub]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Matrix.submatrix_mul_equiv (e₁ := Eq_i i) (e₂ := Eq_i i) (e₃ := Eq_i i),
    ← Matrix.submatrix_mul_equiv (e₁ := Eq_i i) (e₂ := Eq_i i) (e₃ := Eq_i i),
    ← Matrix.conjTranspose_submatrix, ← onCopy_kron, ← hσ]

/-- The maps of parallel repetition. -/
def parM (I : Fin n → Instrument w H) (i : Fin n) (a : H) :
    Matrix ((Fin n → QCatCVQC.Bits w) × B) ((Fin n → QCatCVQC.Bits w) × B) ℂ →ₗ[ℂ]
      Matrix ((Fin n → QCatCVQC.Bits w) × B) ((Fin n → QCatCVQC.Bits w) × B) ℂ :=
  kmap (B := B) (fun j => onCopy i ((I i).K a j))

lemma parM_good (I : Fin n → Instrument w H) (hTP : ∀ i, (I i).IsTP) :
    GoodFam (parM (B := B) I) := by
  refine ⟨fun i a ρ hρ => kmap_psd _ ρ hρ, fun i ρ => ?_⟩
  simp only [parM, kmap_onCopy, trace_sub_equiv]
  rw [kmap_tp (I i).K (hTP i), trace_sub_equiv]

lemma parM_oneshot (I : Fin n → Instrument w H) (hTP : ∀ i, (I i).IsTP) (valid : QCatCVQC.Bits w → Prop)
    (δ β : ℝ) (hδ : 0 ≤ δ) (hP : ∀ i, (I i).Preserves valid δ β) (i : Fin n)
    (φ : (Fin n → QCatCVQC.Bits w) × B → ℂ) (hφ : IsUnitVec φ)
    (hval : ∀ q, φ q ≠ 0 → valid (q.1 i)) :
    traceNorm (∑ a, parM (B := B) I i a (proj φ) - proj φ) ≤ 2 * (δ + β) := by
  set E := Eq_i (w := w) (B := B) i with hE
  set φ'' := φ ∘ E.symm with hφ''
  have hu : IsUnitVec φ'' := by
    unfold IsUnitVec at hφ ⊢
    rw [← hφ]
    unfold dotProduct
    exact E.symm.sum_comp (fun q => (star φ) q * φ q)
  have hv : ∀ p, φ'' p ≠ 0 → valid p.1 := by
    intro p hp
    have h1 := hval (E.symm p) hp
    have h2 : (E (E.symm p)).1 = p.1 := by rw [Equiv.apply_symm_apply]
    rw [← h2]
    exact h1
  have hos := inst_oneshot (I i) (hTP i) valid δ β hδ (hP i) φ'' hu hv
  have hX : proj φ = (proj φ'').submatrix E E := by
    rw [proj_sub]; congr 1; funext q; simp [hφ'']
  have hM : ∀ a, parM (B := B) I i a (proj φ) = ((I i).apply a (proj φ'')).submatrix E E := by
    intro a
    simp only [parM]
    rw [kmap_onCopy, proj_sub]
    rfl
  have e : ∑ a, parM (B := B) I i a (proj φ) - proj φ =
      (∑ a, (I i).apply a (proj φ'') - proj φ'').submatrix E E := by
    have h1 : (∑ a, (I i).apply a (proj φ'') - proj φ'').submatrix E E =
        (∑ a, (I i).apply a (proj φ'')).submatrix E E - (proj φ'').submatrix E E := rfl
    rw [h1, sum_sub, ← hX]
    simp only [hM]
  rw [e]
  have hH : (∑ a, (I i).apply a (proj φ'') - proj φ'').IsHermitian := by
    have := avg1_herm (M := fun (_ : Fin 1) a => kmap (B := ({j : Fin n // j ≠ i} → QCatCVQC.Bits w) × B)
      ((I i).K a)) ⟨fun _ a ρ hρ => kmap_psd _ ρ hρ, fun _ ρ => kmap_tp (I i).K (hTP i) ρ⟩ 0
      (proj φ'') (proj_herm φ'')
    exact this.sub (proj_herm φ'')
  exact (tn_sub_le _ hH E).trans hos

end ParMaps

section PT

variable {w k : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- The copy isometry of `parApply`. -/
def Cm (w k : ℕ) : Matrix (Fin (k + 1) → QCatCVQC.Bits w) (QCatCVQC.Bits w) ℂ :=
  Matrix.of fun y v => if ∀ i, y i = v then 1 else 0

/-- The uncopy permutation of `parApply`. -/
def Um (w k : ℕ) : Matrix (Fin (k + 1) → QCatCVQC.Bits w) (Fin (k + 1) → QCatCVQC.Bits w) ℂ :=
  Matrix.of fun y y' => if y 0 = y' 0 ∧ ∀ i, i ≠ 0 → y i = fun t => xor (y' i t) (y' 0 t) then 1 else 0

/-- The final partial trace of `parApply`. -/
def PT (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    Matrix (QCatCVQC.Bits w × B) (QCatCVQC.Bits w × B) ℂ :=
  Matrix.of fun p p' => ∑ y : Fin (k + 1) → QCatCVQC.Bits w, ∑ y' : Fin (k + 1) → QCatCVQC.Bits w,
    if y 0 = p.1 ∧ y' 0 = p'.1 ∧ ∀ i, i ≠ 0 → y i = y' i then σ (y, p.2) (y', p'.2) else 0

def ft (t : Fin k → QCatCVQC.Bits w) (p : QCatCVQC.Bits w × B) :
    (Fin (k + 1) → QCatCVQC.Bits w) × B :=
  ((Fin.cons p.1 t : Fin (k + 1) → QCatCVQC.Bits w), p.2)

lemma pt_eq (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    PT σ = ∑ t : Fin k → QCatCVQC.Bits w, σ.submatrix (ft t) (ft t) := by
  ext p p'
  simp only [PT, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply, ft]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => QCatCVQC.Bits w)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
  rw [Finset.sum_eq_single p.1]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_eq_single (Fin.cons p'.1 t : Fin (k + 1) → QCatCVQC.Bits w)]
    · rw [if_pos]
      refine ⟨rfl, Fin.cons_zero _ _, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp only [Fin.cons_succ]
    · intro y' _ hy'
      rw [if_neg]
      rintro ⟨_, h2, h3⟩
      apply hy'
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [h2, Fin.cons_zero]
      · rw [Fin.cons_succ, ← h3 j.succ (Fin.succ_ne_zero j), Fin.cons_succ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro y' _
    rw [if_neg]
    rintro ⟨h1, _, _⟩
    exact ha h1
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pt_psd (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ)
    (hσ : σ.PosSemidef) : (PT σ).PosSemidef := by
  rw [pt_eq]
  exact Matrix.posSemidef_sum _ (fun t _ => hσ.submatrix _)

lemma pt_sub (σ τ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    PT (σ - τ) = PT σ - PT τ := by
  rw [pt_eq, pt_eq, pt_eq, ← Finset.sum_sub_distrib]
  rfl

lemma pt_sum {X : Type} [Fintype X]
    (σ : X → Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    PT (∑ x, σ x) = ∑ x, PT (σ x) := by
  simp only [pt_eq, sum_sub]
  exact Finset.sum_comm

lemma pt_tr (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    (PT σ).trace = σ.trace := by
  rw [pt_eq]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.sum_apply, Matrix.submatrix_apply, ft]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← (Fin.consEquiv (fun _ : Fin (k + 1) => QCatCVQC.Bits w)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_comm

end PT

section PhiSec

variable {w k : ℕ} {B : Type} [Fintype B] [DecidableEq B]

def gU (y' : Fin (k + 1) → QCatCVQC.Bits w) : Fin (k + 1) → QCatCVQC.Bits w :=
  fun i => if i = 0 then y' 0 else fun t => xor (y' i t) (y' 0 t)

lemma Um_apply (y y' : Fin (k + 1) → QCatCVQC.Bits w) :
    Um w k y y' = if y = gU y' then 1 else 0 := by
  simp only [Um, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h⟩
    funext i
    by_cases hi : i = 0
    · subst hi; simp [gU, h0]
    · simp [gU, hi, h i hi]
  · intro h
    subst h
    refine ⟨by simp [gU], fun i hi => ?_⟩
    simp [gU, hi]

lemma gU_inj : Function.Injective (gU (w := w) (k := k)) := by
  intro y' y'' h
  have h0 : y' 0 = y'' 0 := by
    have := congrFun h 0; simpa [gU] using this
  funext i t
  by_cases hi : i = 0
  · subst hi; rw [h0]
  · have := congrFun (congrFun h i) t
    simp only [gU, hi, if_false] at this
    rw [h0] at this
    revert this
    cases y' i t <;> cases y'' i t <;> cases y'' 0 t <;> simp

lemma Um_unit : (Um w k)ᴴ * Um w k = 1 := by
  ext y' y''
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases h : y' = y''
  · subst h; simp
  · rw [if_neg (fun h' => h (gU_inj h')), if_neg h]

lemma Cm_unit : (Cm w k)ᴴ * Cm w k = 1 := by
  ext v v'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Cm, Matrix.of_apply, Matrix.one_apply]
  have e : ∀ (y : Fin (k + 1) → QCatCVQC.Bits w) (u : QCatCVQC.Bits w),
      (∀ i, y i = u) ↔ y = fun _ => u := fun y u => ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [e, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases h : v = v'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (congrFun h' 0)

lemma kron_unit {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (hA : Aᴴ * A = 1) :
    (A ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (A ⊗ₖ (1 : Matrix B B ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hA,
    Matrix.one_mul, Matrix.one_kronecker_one]

lemma conj_proj {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (x : κ → ℂ) :
    A * proj x * Aᴴ = proj (A *ᵥ x) := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma unit_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ)
    (hA : Aᴴ * A = 1) (x : κ → ℂ) (hx : IsUnitVec x) : IsUnitVec (A *ᵥ x) := by
  unfold IsUnitVec at hx ⊢
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec, hx]

/-- The reduction map of `parApply`. -/
def Phi (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    Matrix (QCatCVQC.Bits w × B) (QCatCVQC.Bits w × B) ℂ :=
  PT ((Um w k ⊗ₖ (1 : Matrix B B ℂ)) * σ * (Um w k ⊗ₖ (1 : Matrix B B ℂ))ᴴ)

lemma phi_psd (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ)
    (hσ : σ.PosSemidef) : (Phi σ).PosSemidef :=
  pt_psd _ (hσ.mul_mul_conjTranspose_same _)

lemma phi_sub (σ τ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    Phi (σ - τ) = Phi σ - Phi τ := by
  unfold Phi
  rw [Matrix.mul_sub, Matrix.sub_mul, pt_sub]

lemma phi_sum {X : Type} [Fintype X]
    (σ : X → Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    Phi (∑ x, σ x) = ∑ x, Phi (σ x) := by
  unfold Phi
  rw [Matrix.mul_sum, Matrix.sum_mul, pt_sum]

lemma phi_tr (σ : Matrix ((Fin (k + 1) → QCatCVQC.Bits w) × B) ((Fin (k + 1) → QCatCVQC.Bits w) × B) ℂ) :
    (Phi σ).trace = σ.trace := by
  unfold Phi
  rw [pt_tr, Matrix.trace_mul_cycle, kron_unit _ Um_unit, Matrix.one_mul]

lemma kron_one_mulVec {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℂ) (v : κ × B → ℂ) (y : ι) (b : B) :
    ((A ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ v) (y, b) = ∑ y', A y y' * v (y', b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

lemma Cvec (ψ : QCatCVQC.Bits w × B → ℂ) (y : Fin (k + 1) → QCatCVQC.Bits w) (b : B) :
    ((Cm w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ) (y, b) =
      ∑ v, if y = (fun _ => v) then ψ (v, b) else 0 := by
  have e : ∀ (u : QCatCVQC.Bits w), (∀ i, y i = u) ↔ y = fun _ => u :=
    fun u => ⟨fun h => funext h, fun h i => by rw [h]⟩
  rw [kron_one_mulVec]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [Cm, Matrix.of_apply, e, ite_mul, one_mul, zero_mul]

lemma cons_eq_gU (a v : QCatCVQC.Bits w) (t : Fin k → QCatCVQC.Bits w) :
    (Fin.cons a t : Fin (k + 1) → QCatCVQC.Bits w) = gU (fun _ => v) ↔
      v = a ∧ t = (fun _ _ => false) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero, gU, if_true] at h0
    refine ⟨h0.symm, ?_⟩
    funext j s
    have := congrFun (congrFun h j.succ) s
    simp only [Fin.cons_succ, gU, Fin.succ_ne_zero, if_false, Bool.xor_self] at this
    exact this
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [gU]
    · funext s
      simp [gU, Fin.succ_ne_zero]

lemma UCvec (ψ : QCatCVQC.Bits w × B → ℂ) (a : QCatCVQC.Bits w) (t : Fin k → QCatCVQC.Bits w) (b : B) :
    ((Um w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ((Cm w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ))
      ((Fin.cons a t : Fin (k + 1) → QCatCVQC.Bits w), b) =
      if t = (fun _ _ => false) then ψ (a, b) else 0 := by
  rw [kron_one_mulVec]
  simp only [Cvec, Um_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ v : QCatCVQC.Bits w, (∑ y' : Fin (k + 1) → QCatCVQC.Bits w,
      (if (Fin.cons a t : Fin (k + 1) → QCatCVQC.Bits w) = gU y' then (1 : ℂ) else 0) *
        (if y' = (fun _ => v) then ψ (v, b) else 0)) =
      if (Fin.cons a t : Fin (k + 1) → QCatCVQC.Bits w) = gU (fun _ => v) then ψ (v, b) else 0 := by
    intro v
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  simp only [e, cons_eq_gU]
  by_cases ht : t = (fun _ _ => false)
  · simp only [ht, and_true, if_true]
    rw [Finset.sum_ite_eq']; simp
  · simp [ht]

lemma phi_X (ψ : QCatCVQC.Bits w × B → ℂ) :
    Phi (proj ((Cm w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ)) = proj ψ := by
  unfold Phi
  rw [conj_proj, pt_eq]
  simp only [proj_sub]
  have e : ∀ t : Fin k → QCatCVQC.Bits w,
      ((Um w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ((Cm w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ)) ∘ ft t =
        if t = (fun _ _ => false) then ψ else 0 := by
    intro t
    funext p
    simp only [Function.comp_apply, ft]
    rw [UCvec]
    split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_eq_single (fun _ _ => false)]
  · simp
  · intro t _ ht
    rw [if_neg ht]
    unfold proj; ext; simp [Matrix.vecMulVec_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

end PhiSec

section ParFinal

variable {w : ℕ} {H : Type} [Fintype H] {B : Type} [Fintype B] [DecidableEq B]

lemma par_eq {k : ℕ} (I : Fin (k + 1) → Instrument w H) (h : Fin (k + 1) → H)
    (ρ : Matrix (QCatCVQC.Bits w × B) (QCatCVQC.Bits w × B) ℂ) :
    parApply I h ρ = Phi (gseq (parM (B := B) I) h
      ((Cm w k ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (Cm w k ⊗ₖ (1 : Matrix B B ℂ))ᴴ)) := rfl

lemma par_part (valid : QCatCVQC.Bits w → Prop) (δ β : ℝ) (hδ : 0 ≤ δ) (ψ : QCatCVQC.Bits w × B → ℂ)
    (hψ : IsUnitVec ψ) (hval : ∀ p, ψ p ≠ 0 → valid p.1) (k : ℕ) (I : Fin (k + 1) → Instrument w H)
    (hTP : ∀ i, (I i).IsTP) (hP : ∀ i, (I i).Preserves valid δ β) :
    traceDist (∑ h : Fin (k + 1) → H, parApply I h (proj ψ)) (proj ψ) ≤ (k + 1) * (δ + β) ∧
      ∀ τ : ℝ, 0 < τ → (∑ h : Fin (k + 1) → H,
        if τ < traceDist (((parApply I h (proj ψ)).trace.re)⁻¹ • parApply I h (proj ψ)) (proj ψ)
        then (parApply I h (proj ψ)).trace.re else 0) ≤ (k + 1) * (δ + β) / τ ^ 2 := by
  set v := (Cm w k ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ with hv
  have hvu : IsUnitVec v := unit_mulVec _ (kron_unit _ Cm_unit) ψ hψ
  have hsupp : ∀ i (q : (Fin (k + 1) → QCatCVQC.Bits w) × B), v q ≠ 0 → valid (q.1 i) := by
    intro i q hq
    obtain ⟨y, b⟩ := q
    rw [hv, Cvec] at hq
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    by_cases hyu : y = fun _ => u
    · rw [if_pos hyu] at hu
      have := hval (u, b) hu
      simp only at this ⊢
      rw [hyu]; exact this
    · rw [if_neg hyu] at hu; exact absurd rfl hu
  set M := parM (B := B) I with hM
  have hGF : GoodFam M := parM_good I hTP
  have hpe : ∀ h, parApply I h (proj ψ) = Phi (gseq M h (proj v)) := by
    intro h; rw [par_eq, conj_proj]
  have hsum : ∑ h : Fin (k + 1) → H, parApply I h (proj ψ) = Phi (avgS M (proj v)) := by
    simp only [hpe]; rw [avgS, phi_sum]
  have hhyb := avgS_hybrid hGF (proj v) (proj_psd v) (2 * (δ + β))
    (fun i => parM_oneshot I hTP valid δ β hδ hP i v hvu (hsupp i))
  have hH : (avgS M (proj v) - proj v).IsHermitian := (avgS_herm hGF _ (proj_herm v)).sub (proj_herm v)
  have hcon := tn_contract (Phi (k := k) (B := B)) phi_sub (fun P hP' => phi_psd P hP')
    (fun P _ => by rw [phi_tr]) _ hH
  have hTD : traceDist (∑ h : Fin (k + 1) → H, parApply I h (proj ψ)) (proj ψ) ≤ (k + 1) * (δ + β) := by
    rw [hsum]
    unfold traceDist
    have e : Phi (avgS M (proj v)) - proj ψ = Phi (avgS M (proj v) - proj v) := by
      rw [phi_sub, hv, phi_X]
    rw [e]
    have : ((k + 1 : ℕ) : ℝ) * (2 * (δ + β)) = 2 * ((k + 1) * (δ + β)) := by push_cast; ring
    linarith
  refine ⟨hTD, fun τ hτ => ?_⟩
  have htr : (∑ h : Fin (k + 1) → H, parApply I h (proj ψ)).trace = 1 := by
    rw [hsum, phi_tr, avgS_tp hGF, proj_trace v hvu]
  exact cond_bound (fun h => parApply I h (proj ψ))
    (fun h => by rw [hpe]; exact phi_psd _ (gseq_psd hGF h _ (proj_psd v))) htr ψ hψ _ τ hτ hTD

end ParFinal

end L3

theorem solution {w : ℕ} {H : Type} [Fintype H] (valid : QCatCVQC.Bits w → Prop) (δ β : ℝ) (hδ : 0 ≤ δ)
    (B : Type) [Fintype B] [DecidableEq B] (ψ : QCatCVQC.Bits w × B → ℂ) (hψ : IsUnitVec ψ)
    (hval : ∀ p, ψ p ≠ 0 → valid p.1) :
    (∀ (k : ℕ) (I : Fin k → Instrument w H), (∀ i, (I i).IsTP) → (∀ i, (I i).Preserves valid δ β) →
      traceDist (∑ h : Fin k → H, seqApply I h (proj ψ)) (proj ψ) ≤ k * (δ + β) ∧
      ∀ τ : ℝ, 0 < τ → (∑ h : Fin k → H,
        if τ < traceDist (((seqApply I h (proj ψ)).trace.re)⁻¹ • seqApply I h (proj ψ)) (proj ψ)
        then (seqApply I h (proj ψ)).trace.re else 0) ≤ k * (δ + β) / τ ^ 2) ∧
    (∀ (k : ℕ) (I : Fin (k + 1) → Instrument w H), (∀ i, (I i).IsTP) →
      (∀ i, (I i).Preserves valid δ β) →
      traceDist (∑ h : Fin (k + 1) → H, parApply I h (proj ψ)) (proj ψ) ≤ (k + 1) * (δ + β) ∧
      ∀ τ : ℝ, 0 < τ → (∑ h : Fin (k + 1) → H,
        if τ < traceDist (((parApply I h (proj ψ)).trace.re)⁻¹ • parApply I h (proj ψ)) (proj ψ)
        then (parApply I h (proj ψ)).trace.re else 0) ≤ (k + 1) * (δ + β) / τ ^ 2) :=
  ⟨fun k I hTP hP => L3.seq_part valid δ β hδ ψ hψ hval k I hTP hP,
   fun k I hTP hP => L3.par_part valid δ β hδ ψ hψ hval k I hTP hP⟩
