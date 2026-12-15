-- Prove2me | solution 1 for HolevoCQ.eq_17
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:49:17.486523+00:00
-- url     : https://prove2.me/submissions/b06925e5-5f54-4c48-b793-4ae0fced7795

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_8a.hex_f0.Def_HolevoCQ_avgError
import Definitions.hex_73.hex_c1.Def_HolevoCQ_sqrtMeas
import Theorems.hex_c5.hex_54.Thm_HolevoCQ_sqrt_gram_ineq

open QAlgorithms HolevoCQ
open scoped Matrix ComplexOrder

private lemma cfc_isHermitian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    cfc f ρ = (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (f (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hρ.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private lemma posSemidef_quad_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ M.mulVec v).re := by
  have h := hM.2 (Finsupp.equivFunOnFinite.symm v)
  have hval : ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
      (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * M i j * xj) =
      star v ⬝ᵥ M.mulVec v := by
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    have hinner : ∀ i : ι, ((Finsupp.equivFunOnFinite.symm v).sum fun j xj =>
        star (v i) * M i j * xj) = ∑ j : ι, star (v i) * M i j * v j := fun i => by
      rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
      rfl
    have happly : ∀ i : ι, (Finsupp.equivFunOnFinite.symm v) i = v i := fun _ => rfl
    simp_rw [happly, hinner]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hval] at h
  exact (Complex.le_def.mp h).1

private lemma posSemidef_diag_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) : 0 ≤ (M i i).re := by
  have h := posSemidef_quad_re_nonneg hM (Pi.single i 1)
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single i 1) = M i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rwa [hval] at h

private lemma posSemidef_mul_conjTranspose {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) : (A * Aᴴ).PosSemidef := by
  simpa using (Matrix.PosSemidef.one (n := κ) (R := ℂ)).mul_mul_conjTranspose_same A

private lemma posSemidef_conjTranspose_mul {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) : (Aᴴ * A).PosSemidef := by
  simpa using (Matrix.PosSemidef.one (n := ι) (R := ℂ)).conjTranspose_mul_mul_same A

private lemma posSemidef_trace_mul_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hAh := hA.isHermitian
  set U : Matrix ι ι ℂ := (hAh.eigenvectorUnitary : Matrix ι ι ℂ)
  set lam : ι → ℝ := hAh.eigenvalues
  have hAspec : A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hAh.spectral_theorem
  have htr : (A * B).trace = ∑ i, (lam i : ℂ) * (Uᴴ * B * U) i i := by
    rw [hAspec]
    have hcyc : (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B * U)).trace := by
      rw [show U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B =
          U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B)) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hB' : (Uᴴ * B * U).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same Uᴴ
  exact mul_nonneg (hA.eigenvalues_nonneg i) (posSemidef_diag_re_nonneg hB' i)

private lemma posSemidef_one_sub_density {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : IsDensityMatrix T) : (1 - T).PosSemidef := by
  have hTh := hT.1.isHermitian
  set U : Matrix ι ι ℂ := (hTh.eigenvectorUnitary : Matrix ι ι ℂ)
  set lam : ι → ℝ := hTh.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hTh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hTh.eigenvectorUnitary
  have hTspec : T = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hTh.spectral_theorem
  have hsum : ∑ i, lam i = 1 := by
    have htr : T.trace = ∑ i, (lam i : ℂ) := by
      conv_lhs => rw [hTspec]
      rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
    have hre := congrArg Complex.re (hT.2.symm.trans htr)
    simpa [Complex.re_sum] using hre.symm
  have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
  have hsub : 1 - T = U * Matrix.diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) * Uᴴ := by
    rw [h1, hTspec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
  rw [hsub]
  have hdiag : (Matrix.diagonal (fun i => ((1 - lam i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hle : lam i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hT.1.eigenvalues_nonneg j) (Finset.mem_univ i)
    exact_mod_cast sub_nonneg.mpr hle
  exact hdiag.mul_mul_conjTranspose_same U

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_mul_star_self]

/-- Simultaneous diagonalization of a density matrix `T` and a commuting orthogonal projector `Q`. -/
private lemma simul_diag_density_proj {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (hT : IsDensityMatrix T)
    (Q : Matrix ι ι ℂ) (hQQ : Q * Q = Q) (hQh : Q.IsHermitian) (hQT : Q * T = T * Q) :
    ∃ (U : Matrix ι ι ℂ) (lam : ι → ℝ) (R : ι → Bool),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ j, 0 ≤ lam j) ∧
      T = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ ∧
      Q = U * Matrix.diagonal (fun j => if R j then (1 : ℂ) else 0) * Uᴴ := by
  classical
  set M : Matrix ι ι ℂ := T + (2 : ℂ) • Q
  have hMh : M.IsHermitian := by
    show Mᴴ = M
    simp only [M, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hT.1.isHermitian.eq,
      hQh.eq, star_ofNat]
  set U : Matrix ι ι ℂ := (hMh.eigenvectorUnitary : Matrix ι ι ℂ)
  set μ : ι → ℝ := hMh.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  have hMspec : M = U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ := by
    simpa [U, μ, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hMh.spectral_theorem
  set T' : Matrix ι ι ℂ := Uᴴ * T * U
  set Q' : Matrix ι ι ℂ := Uᴴ * Q * U
  set Dμ : Matrix ι ι ℂ := Matrix.diagonal (fun j => (μ j : ℂ))
  have hT'_psd : T'.PosSemidef := by
    simpa [T', Matrix.conjTranspose_conjTranspose] using hT.1.mul_mul_conjTranspose_same Uᴴ
  have h1T'_psd : (1 - T').PosSemidef := by
    have h1T := (posSemidef_one_sub_density hT).mul_mul_conjTranspose_same Uᴴ
    have heq : Uᴴ * (1 - T) * U = 1 - T' := by
      simp [T', Matrix.mul_sub, Matrix.sub_mul, hUhU]
    simpa [heq, Matrix.conjTranspose_conjTranspose] using h1T
  have hQ'Q' : Q' * Q' = Q' := by
    calc Q' * Q' = Uᴴ * Q * (U * Uᴴ) * Q * U := by simp only [Q', Matrix.mul_assoc]
      _ = Uᴴ * (Q * Q) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q' := by rw [hQQ]
  have hUMU : Uᴴ * M * U = Dμ := by
    calc Uᴴ * M * U = (Uᴴ * U) * Dμ * (Uᴴ * U) := by
          rw [hMspec]; simp only [Matrix.mul_assoc]
      _ = Dμ := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  have hDμ_eq : Dμ = T' + (2 : ℂ) • Q' := by
    rw [← hUMU]
    simp [M, T', Q', Matrix.mul_add, Matrix.add_mul]
  have hDμ_comm_Q' : Dμ * Q' = Q' * Dμ := by
    have hMQ : M * Q = Q * M := by
      simp [M, Matrix.add_mul, Matrix.mul_add, hQT, hQQ]
    calc Dμ * Q' = (Uᴴ * M * U) * (Uᴴ * Q * U) := by rw [hUMU]
      _ = Uᴴ * M * (U * Uᴴ) * Q * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (M * Q) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Q * M) * U := by rw [hMQ]
      _ = Uᴴ * Q * (U * Uᴴ) * M * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * Q * U) * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
      _ = Q' * Dμ := by rw [hUMU]
  have hQ'_diag : Q' = Matrix.diagonal (fun j => if decide (2 ≤ μ j) then (1 : ℂ) else 0) := by
    have hcol : ∀ j : ι,
        if 2 ≤ μ j then (∀ i, Q' i j = if i = j then 1 else 0)
        else (∀ i, Q' i j = 0) := fun j => by
      split_ifs with hμj
      · set w : ι → ℂ := fun i => (1 - Q') i j
        have hQw : Q'.mulVec w = 0 := by
          have hmul : Q' * (1 - Q') = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQ'Q', sub_self]
          ext i
          have := congrArg (fun X : Matrix ι ι ℂ => X i j) hmul
          simpa [w, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        have hDw : Dμ.mulVec w = (μ j : ℂ) • w := by
          have hcomm1 : Dμ * (1 - Q') = (1 - Q') * Dμ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hDμ_comm_Q']
          ext i
          have hi := congrArg (fun X : Matrix ι ι ℂ => X i j) hcomm1
          have hL : (Dμ * (1 - Q')) i j = (Dμ.mulVec w) i := by
            simp [w, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          have hR : ((1 - Q') * Dμ) i j = (μ j : ℂ) * w i := by
            simp [Dμ, w, Matrix.mul_diagonal, mul_comm]
          rw [← hL, hi, hR]
          rfl
        have hTw : T'.mulVec w = (μ j : ℂ) • w := by
          have : Dμ.mulVec w = T'.mulVec w + (2 : ℂ) • Q'.mulVec w := by
            rw [hDμ_eq, Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [hQw, smul_zero, add_zero] at this
          rw [← this, hDw]
        have h1Tw : 0 ≤ (star w ⬝ᵥ (1 - T').mulVec w).re :=
          posSemidef_quad_re_nonneg h1T'_psd w
        have hdot : star w ⬝ᵥ (1 - T').mulVec w = ((1 - μ j : ℝ) : ℂ) * (star w ⬝ᵥ w) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hTw, dotProduct_sub, dotProduct_smul,
            smul_eq_mul]
          push_cast; ring
        have hnorm : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => re_star_mul_self (w i)
        rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          hnorm] at h1Tw
        have hsum0 : ∑ i, ‖w i‖ ^ 2 = 0 := by
          have hnn : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          nlinarith
        have hw0 : ∀ i, w i = 0 := fun i => by
          have hle : ‖w i‖ ^ 2 ≤ ∑ i', ‖w i'‖ ^ 2 :=
            Finset.single_le_sum (f := fun i' => ‖w i'‖ ^ 2) (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
          have h0 : ‖w i‖ ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        intro i
        have hi := hw0 i
        simp only [w, Matrix.sub_apply, Matrix.one_apply] at hi
        exact (sub_eq_zero.mp hi).symm
      · set v : ι → ℂ := fun i => Q' i j
        have hQv : Q'.mulVec v = v := by
          ext i
          have := congrArg (fun X : Matrix ι ι ℂ => X i j) hQ'Q'
          simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        have hDv : Dμ.mulVec v = (μ j : ℂ) • v := by
          ext i
          have hi := congrArg (fun X : Matrix ι ι ℂ => X i j) hDμ_comm_Q'
          have hL : (Dμ * Q') i j = (Dμ.mulVec v) i := by
            simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          have hR : (Q' * Dμ) i j = (μ j : ℂ) * v i := by
            simp [Dμ, v, Matrix.mul_diagonal, mul_comm]
          rw [← hL, hi, hR]
          rfl
        have hTv : 0 ≤ (star v ⬝ᵥ T'.mulVec v).re :=
          posSemidef_quad_re_nonneg hT'_psd v
        have hTv_eq : T'.mulVec v = ((μ j - 2 : ℝ) : ℂ) • v := by
          have : Dμ.mulVec v = T'.mulVec v + (2 : ℂ) • Q'.mulVec v := by
            rw [hDμ_eq, Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [hDv, hQv] at this
          ext i
          have hi := congrFun this i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          push_cast
          linear_combination -hi
        have hdot : star v ⬝ᵥ T'.mulVec v = ((μ j - 2 : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
          rw [hTv_eq, dotProduct_smul, smul_eq_mul]
        have hnorm : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => re_star_mul_self (v i)
        rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          hnorm] at hTv
        have hsum0 : ∑ i, ‖v i‖ ^ 2 = 0 := by
          have hnn : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          have hlt : μ j < 2 := not_le.mp hμj
          nlinarith
        intro i
        have hle : ‖v i‖ ^ 2 ≤ ∑ i', ‖v i'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ‖v i'‖ ^ 2) (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
        have h0 : ‖v i‖ ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    ext i j
    have hj := hcol j
    by_cases hμj : 2 ≤ μ j
    · simp only [hμj, ↓reduceIte] at hj
      by_cases hij : i = j
      · subst hij; simp [hj i, hμj]
      · simp [hj i, hij]
    · simp only [hμj, ↓reduceIte] at hj
      by_cases hij : i = j
      · subst hij; simp [hj i, hμj]
      · simp [hj i, hij]
  let lam : ι → ℝ := fun j => if 2 ≤ μ j then μ j - 2 else μ j
  have hT'_diag : T' = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have hsub : T' = Dμ - (2 : ℂ) • Q' := by
      rw [hDμ_eq]; abel
    rw [hsub, hQ'_diag]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hμi : 2 ≤ μ i <;> simp [Dμ, lam, hμi]
    · simp [Dμ, hij]
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => by
    have hdiag := posSemidef_diag_re_nonneg hT'_psd j
    rw [hT'_diag] at hdiag
    simpa using hdiag
  refine ⟨U, lam, fun j => decide (2 ≤ μ j), hUU, hUhU, hlam0, ?_, ?_⟩
  · calc T = (U * Uᴴ) * T * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * T' * Uᴴ := by simp only [T', Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ := by rw [hT'_diag]
  · calc Q = (U * Uᴴ) * Q * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * Q' * Uᴴ := by simp only [Q', Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => if decide (2 ≤ μ j) then (1 : ℂ) else 0) * Uᴴ := by
          rw [hQ'_diag]

/-- Polar identity: `Aᴴ * genInvSqrt (A * Aᴴ) * A = cfc Real.sqrt (Aᴴ * A)`. -/
private lemma conjTranspose_mul_genInvSqrt_mul {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    Aᴴ * genInvSqrt (A * Aᴴ) * A = cfc Real.sqrt (Aᴴ * A) := by
  set B : Matrix ι ι ℂ := A * Aᴴ
  set Γ : Matrix κ κ ℂ := Aᴴ * A
  have hB : B.PosSemidef := posSemidef_mul_conjTranspose A
  have hΓ : Γ.PosSemidef := posSemidef_conjTranspose_mul A
  have hBh := hB.isHermitian
  have hΓh := hΓ.isHermitian
  set U : Matrix ι ι ℂ := (hBh.eigenvectorUnitary : Matrix ι ι ℂ)
  set V : Matrix κ κ ℂ := (hΓh.eigenvectorUnitary : Matrix κ κ ℂ)
  set eigB : ι → ℝ := hBh.eigenvalues
  set eigΓ : κ → ℝ := hΓh.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hBh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBh.eigenvectorUnitary
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hΓh.eigenvectorUnitary
  have hVhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hΓh.eigenvectorUnitary
  have hBspec : B = U * Matrix.diagonal (fun i => (eigB i : ℂ)) * Uᴴ := by
    simpa [U, eigB, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hBh.spectral_theorem
  have hΓspec : Γ = V * Matrix.diagonal (fun j => (eigΓ j : ℂ)) * Vᴴ := by
    simpa [V, eigΓ, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hΓh.spectral_theorem
  set C : Matrix ι κ ℂ := Uᴴ * A * V
  have hVΓV : Vᴴ * Γ * V = Matrix.diagonal (fun j => (eigΓ j : ℂ)) := by
    calc Vᴴ * Γ * V
        = (Vᴴ * V) * Matrix.diagonal (fun j => (eigΓ j : ℂ)) * (Vᴴ * V) := by
            rw [hΓspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (eigΓ j : ℂ)) := by
            rw [hVhV, Matrix.one_mul, Matrix.mul_one]
  have hChC : Cᴴ * C = Matrix.diagonal (fun j => (eigΓ j : ℂ)) := by
    calc Cᴴ * C = Vᴴ * Aᴴ * (U * Uᴴ) * A * V := by
          simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vᴴ * Γ * V := by rw [hUU, Matrix.mul_one]; simp only [Γ, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (eigΓ j : ℂ)) := hVΓV
  have hcomm : Matrix.diagonal (fun i => (eigB i : ℂ)) * C =
      C * Matrix.diagonal (fun j => (eigΓ j : ℂ)) := by
    have hBA : B * A = A * Γ := by simp only [B, Γ, Matrix.mul_assoc]
    calc Matrix.diagonal (fun i => (eigB i : ℂ)) * C
        = (Uᴴ * U) * Matrix.diagonal (fun i => (eigB i : ℂ)) * (Uᴴ * A * V) := by
            rw [hUhU, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (eigB i : ℂ)) * Uᴴ) * A * V := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * (B * A) * V := by rw [← hBspec]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * Γ) * V := by rw [hBA]
      _ = (Uᴴ * A * V) * (Vᴴ * Γ * V) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV, Matrix.one_mul]
      _ = C * Matrix.diagonal (fun j => (eigΓ j : ℂ)) := by rw [hVΓV]
  set f : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  have hcomm_f : Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * C =
      C * Matrix.diagonal (fun j => (f (eigΓ j) : ℂ)) := by
    ext a b
    have hab := congrArg (fun X : Matrix ι κ ℂ => X a b) hcomm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hab ⊢
    by_cases hc : C a b = 0
    · simp [hc]
    · have heqC : (eigB a : ℂ) = (eigΓ b : ℂ) := by
        have hmul : (eigB a : ℂ) * C a b = (eigΓ b : ℂ) * C a b := by
          rw [hab, mul_comm]
        exact mul_right_cancel₀ hc hmul
      have heqR : eigB a = eigΓ b := by exact_mod_cast heqC
      rw [heqR, mul_comm]
  rw [genInvSqrt, cfc_isHermitian_eq hBh f, cfc_isHermitian_eq hΓh Real.sqrt]
  have hAV : A = U * C * Vᴴ := by
    calc A = (U * Uᴴ) * A * (V * Vᴴ) := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      _ = U * C * Vᴴ := by simp only [C, Matrix.mul_assoc]
  have hAhV : Aᴴ = V * Cᴴ * Uᴴ := by
    rw [hAV]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc Aᴴ * (U * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * Uᴴ) * A
      = (V * Cᴴ * Uᴴ) * (U * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * Uᴴ) *
          (U * C * Vᴴ) := by
            conv_lhs => rw [hAhV, hAV]
    _ = V * Cᴴ * (Uᴴ * U) * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) *
          (Uᴴ * U) * C * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (Cᴴ * (Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * C)) * Vᴴ := by
          rw [hUhU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * ((Cᴴ * C) * Matrix.diagonal (fun j => (f (eigΓ j) : ℂ))) * Vᴴ := by
          rw [hcomm_f]; simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun j => (eigΓ j : ℂ)) *
          Matrix.diagonal (fun j => (f (eigΓ j) : ℂ))) * Vᴴ := by rw [hChC]
    _ = V * Matrix.diagonal (fun j => (Real.sqrt (eigΓ j) : ℂ)) * Vᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext j
          have hx0 : 0 ≤ eigΓ j := hΓ.eigenvalues_nonneg j
          have hreal : eigΓ j * f (eigΓ j) = Real.sqrt (eigΓ j) := by
            simp only [f]
            by_cases hz : eigΓ j = 0
            · simp [hz]
            · have hsqpos : Real.sqrt (eigΓ j) ≠ 0 :=
                (Real.sqrt_pos.mpr (lt_of_le_of_ne hx0 (Ne.symm hz))).ne'
              have hsq : Real.sqrt (eigΓ j) ^ 2 = eigΓ j := Real.sq_sqrt hx0
              field_simp [hsqpos]
              exact hsq.symm
          exact_mod_cast hreal

/-- If `P * B = B` for a Hermitian `B`, then `P * genInvSqrt B = genInvSqrt B`. -/
private lemma proj_mul_genInvSqrt_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {P B : Matrix ι ι ℂ} (hBh : B.IsHermitian) (hPB : P * B = B) :
    P * genInvSqrt B = genInvSqrt B := by
  set U : Matrix ι ι ℂ := (hBh.eigenvectorUnitary : Matrix ι ι ℂ)
  set eigB : ι → ℝ := hBh.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hBh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBh.eigenvectorUnitary
  have hBspec : B = U * Matrix.diagonal (fun i => (eigB i : ℂ)) * Uᴴ := by
    simpa [U, eigB, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hBh.spectral_theorem
  set P' : Matrix ι ι ℂ := Uᴴ * P * U
  have hP'D : P' * Matrix.diagonal (fun i => (eigB i : ℂ)) =
      Matrix.diagonal (fun i => (eigB i : ℂ)) := by
    calc P' * Matrix.diagonal (fun i => (eigB i : ℂ))
        = Uᴴ * P * (U * Matrix.diagonal (fun i => (eigB i : ℂ)) * Uᴴ) * U := by
            simp only [P', Matrix.mul_assoc]; rw [hUhU, Matrix.mul_one]
      _ = Uᴴ * (P * B) * U := by rw [← hBspec]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * B * U := by rw [hPB]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (eigB i : ℂ)) * (Uᴴ * U) := by
            rw [hBspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (eigB i : ℂ)) := by
            rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  set f : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  have hP'Df : P' * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) =
      Matrix.diagonal (fun i => (f (eigB i) : ℂ)) := by
    ext a b
    have hab := congrArg (fun X : Matrix ι ι ℂ => X a b) hP'D
    simp only [Matrix.mul_diagonal, Matrix.diagonal_apply] at hab ⊢
    by_cases hz : eigB b = 0
    · by_cases hab' : a = b
      · subst hab'; simp [f, hz]
      · simp [f, hz, hab']
    · have hzC : (eigB b : ℂ) ≠ 0 := by exact_mod_cast hz
      by_cases hab' : a = b
      · subst hab'
        simp only [↓reduceIte] at hab ⊢
        have hPaa : P' a a = 1 := mul_right_cancel₀ hzC (by simpa using hab)
        rw [hPaa, one_mul]
      · simp only [hab', ↓reduceIte] at hab ⊢
        have hPab : P' a b = 0 := mul_right_cancel₀ hzC (by simpa using hab)
        rw [hPab, zero_mul]
  rw [genInvSqrt, cfc_isHermitian_eq hBh f]
  calc P * (U * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * Uᴴ)
      = (U * Uᴴ) * P * U * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * Uᴴ := by
          rw [hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * (P' * Matrix.diagonal (fun i => (f (eigB i) : ℂ))) * Uᴴ := by
          simp only [P', Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (f (eigB i) : ℂ)) * Uᴴ := by rw [hP'Df]

private lemma cfc_hermitian_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) : (cfc f M)ᴴ = cfc f M := by
  rw [cfc_isHermitian_eq hM f]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_assoc]

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 1 ≤ N)
    (T : Fin N → Matrix ι ι ℂ) (hT : ∀ k, IsDensityMatrix (T k))
    (P : Matrix ι ι ℂ) (hPP : P * P = P) (hPh : P.IsHermitian)
    (Q : Fin N → Matrix ι ι ℂ) (hQQ : ∀ k, Q k * Q k = Q k) (hQh : ∀ k, (Q k).IsHermitian)
    (hQT : ∀ k, Q k * T k = T k * Q k) :
    avgError T (sqrtMeas fun k => P * Q k * P) ≤
      (1 / (N : ℝ)) * ∑ k, (3 * (T k * (1 - P)).trace.re +
        ∑ k' ∈ Finset.univ.filter (· ≠ k), (P * T k * P * Q k').trace.re +
        (T k * (1 - Q k)).trace.re) := by
  have _ := hN
  -- Simultaneously diagonalize each (T k, Q k)
  have hdiag_all := fun k => simul_diag_density_proj (T k) (hT k) (Q k) (hQQ k) (hQh k) (hQT k)
  choose U lam R hUU hUhU hlam0 hTspec hQspec using hdiag_all
  -- Define index set I = Σ k, { j : ι // R k j = true }
  let I := Σ k : Fin N, { j : ι // R k j = true }
  -- Column matrix A_{x, ⟨k, j, hj⟩} = (P * U k)_{x, j}
  let A : Matrix ι I ℂ := Matrix.of fun x α => (P * U α.1) x α.2.1
  let B : Matrix ι ι ℂ := ∑ k, P * Q k * P
  let Γ : Matrix I I ℂ := Aᴴ * A
  have hB_eq : A * Aᴴ = B := by
    ext x y
    change (A * Aᴴ) x y = (∑ k, P * Q k * P) x y
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    set Mk : Matrix ι ι ℂ := P * U k
    have hPQkP : P * Q k * P = Mk *
        Matrix.diagonal (fun j => if R k j then (1 : ℂ) else 0) * Mkᴴ := by
      rw [hQspec k, Matrix.conjTranspose_mul, hPh.eq]
      simp only [Mk, Matrix.mul_assoc]
    rw [hPQkP]
    have hrhs : (Mk * Matrix.diagonal (fun j => if R k j then (1 : ℂ) else 0) * Mkᴴ) x y =
        ∑ j : ι, (if R k j then Mk x j * star (Mk y j) else 0) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      cases h : R k j <;> simp
    rw [hrhs]
    have hsub : (∑ j : {j : ι // R k j = true}, Mk x j.1 * star (Mk y j.1)) =
        ∑ j ∈ Finset.univ.filter (fun j => R k j = true), Mk x j * star (Mk y j) :=
      (Finset.sum_subtype (Finset.univ.filter (fun j => R k j = true))
        (by intro j; simp) (fun j => Mk x j * star (Mk y j))).symm
    have hlhs : (∑ j : {j : ι // R k j = true}, A x ⟨k, j⟩ * Aᴴ ⟨k, j⟩ y) =
        ∑ j : {j : ι // R k j = true}, Mk x j.1 * star (Mk y j.1) := by
      refine Finset.sum_congr rfl fun j _ => by
        simp [A, Mk, Matrix.conjTranspose_apply]
    rw [hlhs, hsub, Finset.sum_filter]
  have hΓ_psd : Γ.PosSemidef := posSemidef_conjTranspose_mul A
  have hB_psd : B.PosSemidef := hB_eq ▸ posSemidef_mul_conjTranspose A
  have hPB : P * B = B := by
    simp only [B, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp only [← Matrix.mul_assoc, hPP]
  have hP_genInv : P * genInvSqrt B = genInvSqrt B :=
    proj_mul_genInvSqrt_eq hB_psd.isHermitian hPB
  have hGenInv_h : (genInvSqrt B)ᴴ = genInvSqrt B :=
    cfc_hermitian_conjTranspose hB_psd.isHermitian _
  set S : Matrix I I ℂ := cfc Real.sqrt Γ
  have hpolar : Aᴴ * genInvSqrt B * A = S := by
    rw [← hB_eq]
    exact conjTranspose_mul_genInvSqrt_mul A
  have hSh : Sᴴ = S := cfc_hermitian_conjTranspose hΓ_psd.isHermitian Real.sqrt
  have hSS : S * S = Γ := by
    have hΓh := hΓ_psd.isHermitian
    set V : Matrix I I ℂ := (hΓh.eigenvectorUnitary : Matrix I I ℂ)
    set eigΓ : I → ℝ := hΓh.eigenvalues
    have hVhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hΓh.eigenvectorUnitary
    have hΓspec : Γ = V * Matrix.diagonal (fun α => (eigΓ α : ℂ)) * Vᴴ := by
      simpa [V, eigΓ, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
        hΓh.spectral_theorem
    have hSspec : S = V * Matrix.diagonal (fun α => (Real.sqrt (eigΓ α) : ℂ)) * Vᴴ :=
      cfc_isHermitian_eq hΓh Real.sqrt
    calc S * S
        = (V * Matrix.diagonal (fun α => (Real.sqrt (eigΓ α) : ℂ)) * Vᴴ) *
            (V * Matrix.diagonal (fun α => (Real.sqrt (eigΓ α) : ℂ)) * Vᴴ) := by
          rw [hSspec]
      _ = V * (Matrix.diagonal (fun α => (Real.sqrt (eigΓ α) : ℂ)) * (Vᴴ * V) *
            Matrix.diagonal (fun α => (Real.sqrt (eigΓ α) : ℂ))) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun α => ((Real.sqrt (eigΓ α) *
            Real.sqrt (eigΓ α) : ℝ) : ℂ)) * Vᴴ := by
          rw [hVhV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp
      _ = V * Matrix.diagonal (fun α => (eigΓ α : ℂ)) * Vᴴ := by
          congr 2
          ext α β
          by_cases h : α = β
          · subst h
            simp only [Matrix.diagonal_apply_eq]
            exact_mod_cast Real.mul_self_sqrt (hΓ_psd.eigenvalues_nonneg α)
          · simp [h]
      _ = Γ := hΓspec.symm
  have hΓ_entry : ∀ (k k' : Fin N) (j : {j : ι // R k j = true}) (j' : {j' : ι // R k' j' = true}),
      Γ ⟨k, j⟩ ⟨k', j'⟩ = ((U k)ᴴ * P * U k') j.1 j'.1 := fun k k' j j' => by
    have h1 : (U k)ᴴ * P * U k' = (P * U k)ᴴ * (P * U k') := by
      rw [Matrix.conjTranspose_mul, hPh.eq]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP]
    rw [h1]
    simp only [Γ, A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hsqrt_ineq := (HolevoCQ.sqrt_gram_ineq Γ hΓ_psd).2
  -- Now prove the per-codeword inequality
  unfold avgError
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun k _ => ?_
  set Xk : Matrix ι ι ℂ := sqrtMeas (fun k' => P * Q k' * P) k
  have hXk_eq : Xk = genInvSqrt B * (P * Q k * P) * genInvSqrt B := rfl
  have hXk_psd : Xk.PosSemidef := by
    have hQk_psd : (Q k).PosSemidef := by
      have : Q k = (Q k)ᴴ * Q k := by rw [(hQh k).eq, hQQ k]
      rw [this]; exact posSemidef_conjTranspose_mul (Q k)
    have hPQkP_psd : (P * Q k * P).PosSemidef := by
      have : P * Q k * P = P * Q k * Pᴴ := by rw [hPh.eq]
      rw [this]; exact hQk_psd.mul_mul_conjTranspose_same P
    have : Xk = genInvSqrt B * (P * Q k * P) * (genInvSqrt B)ᴴ := by rw [hXk_eq, hGenInv_h]
    rw [this]; exact hPQkP_psd.mul_mul_conjTranspose_same (genInvSqrt B)
  -- Express effectProb Xk (T k) in the U k eigenbasis
  have htr_Tk : (T k).trace.re = ∑ j, lam k j := by
    conv_lhs => rw [hTspec k]
    rw [Matrix.trace_mul_cycle, hUhU k, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have hlam_sum : ∑ j, lam k j = 1 := by
    rw [← htr_Tk, (hT k).2, Complex.one_re]
  have htr_Tk_1Q : (T k * (1 - Q k)).trace.re =
      ∑ j, if R k j then (0 : ℝ) else lam k j := by
    have h1Q : (1 : Matrix ι ι ℂ) - Q k =
        U k * Matrix.diagonal (fun j => if R k j then (0 : ℂ) else 1) * (U k)ᴴ := by
      have hone : (1 : Matrix ι ι ℂ) = U k * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * (U k)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU k]
      rw [hone, hQspec k, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab; cases hr : R k a <;> simp [hr]
      · simp [hab]
    have hprod : T k * (1 - Q k) =
        U k * Matrix.diagonal (fun j => if R k j then (0 : ℂ) else (lam k j : ℂ)) * (U k)ᴴ := by
      rw [hTspec k, h1Q]
      calc U k * Matrix.diagonal (fun j => (lam k j : ℂ)) * (U k)ᴴ *
              (U k * Matrix.diagonal (fun j => if R k j then (0 : ℂ) else 1) * (U k)ᴴ)
          = U k * (Matrix.diagonal (fun j => (lam k j : ℂ)) * ((U k)ᴴ * U k) *
              Matrix.diagonal (fun j => if R k j then (0 : ℂ) else 1)) * (U k)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U k * (Matrix.diagonal (fun j => (lam k j : ℂ)) *
              Matrix.diagonal (fun j => if R k j then (0 : ℂ) else 1)) * (U k)ᴴ := by
            rw [hUhU k, Matrix.mul_one]
        _ = U k * Matrix.diagonal (fun j => if R k j then (0 : ℂ) else (lam k j : ℂ)) * (U k)ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext j; cases hr : R k j <;> simp
    rw [hprod, Matrix.trace_mul_cycle, hUhU k, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by cases hr : R k j <;> simp
  have htr_diag : ∀ (M : Matrix ι ι ℂ),
      (T k * M).trace.re = ∑ j : ι, lam k j * (((U k)ᴴ * M * U k) j j).re := fun M => by
    have htr : (T k * M).trace = ∑ j, (lam k j : ℂ) * ((U k)ᴴ * M * U k) j j := by
      conv_lhs => rw [hTspec k]
      have hcyc : (U k * Matrix.diagonal (fun j => (lam k j : ℂ)) * (U k)ᴴ * M).trace =
          (Matrix.diagonal (fun j => (lam k j : ℂ)) * ((U k)ᴴ * M * U k)).trace := by
        rw [show U k * Matrix.diagonal (fun j => (lam k j : ℂ)) * (U k)ᴴ * M =
            U k * (Matrix.diagonal (fun j => (lam k j : ℂ)) * ((U k)ᴴ * M)) by
              simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have heff : effectProb Xk (T k) = ∑ j, lam k j * (((U k)ᴴ * Xk * U k) j j).re := by
    simp only [effectProb]
    rw [Matrix.trace_mul_comm]
    exact htr_diag Xk
  -- Lower bound ((U k)ᴴ * Xk * U k) j j .re
  have hdiag_Xk_nonneg : ∀ j, 0 ≤ (((U k)ᴴ * Xk * U k) j j).re := fun j => by
    have h' : ((U k)ᴴ * Xk * U k).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hXk_psd.mul_mul_conjTranspose_same (U k)ᴴ
    exact posSemidef_diag_re_nonneg h' j
  have hdiag_Xk_ge : ∀ (j : {j : ι // R k j = true}),
      ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2 ≤ (((U k)ᴴ * Xk * U k) j.1 j.1).re := fun j => by
    set W : Matrix ι ι ℂ := (U k)ᴴ * genInvSqrt B * P * U k
    have hWh : Wᴴ = (U k)ᴴ * P * genInvSqrt B * U k := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh.eq,
        hGenInv_h, Matrix.mul_assoc]
    have hUXU : (U k)ᴴ * Xk * U k =
        W * Matrix.diagonal (fun j' => if R k j' then (1 : ℂ) else 0) * Wᴴ := by
      rw [hXk_eq, hQspec k, hWh]
      simp only [W, Matrix.mul_assoc]
    have hjj : (((U k)ᴴ * Xk * U k) j.1 j.1).re =
        ∑ j' : ι, if R k j' then ‖W j.1 j'‖ ^ 2 else 0 := by
      rw [hUXU, Matrix.mul_apply, Complex.re_sum]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j' _ => ?_
      cases hr : R k j'
      · simp
      · simp only [↓reduceIte, mul_one]
        exact re_mul_star_self (W j.1 j')
    have hWjj : W j.1 j.1 = S ⟨k, j⟩ ⟨k, j⟩ := by
      rw [← hpolar]
      have hW_eq : W = (P * U k)ᴴ * genInvSqrt B * (P * U k) := by
        simp only [W, Matrix.conjTranspose_mul, hPh.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P (genInvSqrt B), hP_genInv]
      rw [hW_eq]
      simp only [Matrix.mul_apply, A, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hjj, ← hWjj]
    have hle := Finset.single_le_sum
      (f := fun j' : ι => if R k j' then ‖W j.1 j'‖ ^ 2 else 0)
      (fun j' _ => by split_ifs <;> positivity) (Finset.mem_univ j.1)
    simpa [j.2] using hle
  -- Bound 1 - effectProb Xk (T k) using the simultaneous eigenbasis
  have h1_sub_eff : 1 - effectProb Xk (T k) ≤
      (T k * (1 - Q k)).trace.re +
        ∑ j : {j : ι // R k j = true}, lam k j.1 * (1 - ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2) := by
    conv_lhs => rw [← hlam_sum]
    rw [heff, htr_Tk_1Q]
    have hsplit : ∑ j : ι, lam k j - ∑ j : ι, lam k j * (((U k)ᴴ * Xk * U k) j j).re =
        ∑ j : ι, lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hpart : (∑ j : ι, lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re)) =
        (∑ j ∈ Finset.univ.filter (fun j => R k j = true),
          lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re)) +
        (∑ j ∈ Finset.univ.filter (fun j => ¬ R k j = true),
          lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hpart]
    have hnotR : (∑ j ∈ Finset.univ.filter (fun j => ¬ R k j = true),
          lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re)) ≤
        ∑ j : ι, if R k j then (0 : ℝ) else lam k j := by
      have hrhs : (∑ j : ι, if R k j then (0 : ℝ) else lam k j) =
          ∑ j ∈ Finset.univ.filter (fun j => ¬ R k j = true), lam k j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by cases hr : R k j <;> simp
      rw [hrhs]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hdiag_Xk_nonneg j
      have h2 := hlam0 k j
      nlinarith
    have hR : (∑ j ∈ Finset.univ.filter (fun j => R k j = true),
          lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re)) ≤
        ∑ j : {j : ι // R k j = true}, lam k j.1 * (1 - ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2) := by
      have hsub : (∑ j ∈ Finset.univ.filter (fun j => R k j = true),
            lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re)) =
          ∑ j : {j : ι // R k j = true},
            lam k j.1 * (1 - (((U k)ᴴ * Xk * U k) j.1 j.1).re) :=
        Finset.sum_subtype (Finset.univ.filter (fun j => R k j = true))
          (by intro j; simp) (fun j => lam k j * (1 - (((U k)ᴴ * Xk * U k) j j).re))
      rw [hsub]
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hlam0 k j.1)
      linarith [hdiag_Xk_ge j]
    linarith
  -- Pointwise bound on 1 - ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2 using HolevoCQ.sqrt_gram_ineq
  have hpt_bound : ∀ j : {j : ι // R k j = true},
      1 - ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2 ≤
        2 * (((U k)ᴴ * (1 - P) * U k) j.1 j.1).re +
        ∑ k' ∈ Finset.univ.filter (· ≠ k), (((U k)ᴴ * (P * Q k' * P) * U k) j.1 j.1).re := by
    intro j
    set α : I := ⟨k, j⟩
    -- 1) From S * S = Γ, Re(Γ α α) = ∑ β, ‖S α β‖^2
    have hΓ_aa : (Γ α α).re = ∑ β : I, ‖S α β‖ ^ 2 := by
      have h1 : Γ α α = ∑ β : I, S α β * star (S α β) := by
        rw [← hSS, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hsym : S β α = star (S α β) := by
          have := congrArg (fun X : Matrix I I ℂ => X β α) hSh
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hsym]
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun β _ => re_mul_star_self (S α β)
    have h1_sub_Ssq : 1 - ‖S α α‖ ^ 2 =
        (1 - (Γ α α).re) + ∑ β ∈ Finset.univ.erase α, ‖S α β‖ ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun β : I => ‖S α β‖ ^ 2) (Finset.mem_univ α)
      linarith
    -- 2) ∑_{β ≠ α} ‖S α β‖^2 ≤ Re(((1 - S)^2) α α)
    have hoff_le_sq : ∑ β ∈ Finset.univ.erase α, ‖S α β‖ ^ 2 ≤
        (((1 - S) ^ 2 : Matrix I I ℂ) α α).re := by
      have h1Sh : (1 - S)ᴴ = 1 - S := by
        simp [Matrix.conjTranspose_sub, hSh]
      have hsq : (((1 - S) ^ 2 : Matrix I I ℂ) α α).re = ∑ β : I, ‖(1 - S) α β‖ ^ 2 := by
        rw [sq]
        have h1 : ((1 - S) * (1 - S)) α α = ∑ β : I, (1 - S) α β * star ((1 - S) α β) := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hsym : (1 - S) β α = star ((1 - S) α β) := by
            have := congrArg (fun X : Matrix I I ℂ => X β α) h1Sh
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hsym]
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun β _ => re_mul_star_self ((1 - S) α β)
      rw [hsq, ← Finset.add_sum_erase Finset.univ (fun β : I => ‖(1 - S) α β‖ ^ 2) (Finset.mem_univ α)]
      have hsame : ∑ β ∈ Finset.univ.erase α, ‖(1 - S) α β‖ ^ 2 =
          ∑ β ∈ Finset.univ.erase α, ‖S α β‖ ^ 2 := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hne : α ≠ β := (Finset.mem_erase.mp hβ).1.symm
        simp [Matrix.sub_apply, hne]
      rw [hsame]
      linarith [sq_nonneg ‖(1 - S) α α‖]
    -- 3) By sqrt_gram_ineq, Re(((1 - S)^2) α α) ≤ Re(((1 - Γ)^2) α α)
    have hSsq_le_Γsq : (((1 - S) ^ 2 : Matrix I I ℂ) α α).re ≤
        (((1 - Γ) ^ 2 : Matrix I I ℂ) α α).re := by
      have hdiag := posSemidef_diag_re_nonneg hsqrt_ineq α
      simp only [Matrix.sub_apply, Complex.sub_re] at hdiag
      linarith
    -- 4) Expand Re(((1 - Γ)^2) α α) = ∑ β, ‖(1 - Γ) α β‖^2
    have hΓsq_eq : (((1 - Γ) ^ 2 : Matrix I I ℂ) α α).re =
        (∑ j' : {j' : ι // R k j' = true}, ‖(1 - Γ) α ⟨k, j'⟩‖ ^ 2) +
        ∑ k' ∈ Finset.univ.filter (· ≠ k),
          ∑ j' : {j' : ι // R k' j' = true}, ‖Γ α ⟨k', j'⟩‖ ^ 2 := by
      have h1Γh : (1 - Γ)ᴴ = 1 - Γ := by
        simp [Matrix.conjTranspose_sub, hΓ_psd.isHermitian.eq]
      have hsq : (((1 - Γ) ^ 2 : Matrix I I ℂ) α α).re = ∑ β : I, ‖(1 - Γ) α β‖ ^ 2 := by
        rw [sq]
        have h1 : ((1 - Γ) * (1 - Γ)) α α = ∑ β : I, (1 - Γ) α β * star ((1 - Γ) α β) := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hsym : (1 - Γ) β α = star ((1 - Γ) α β) := by
            have := congrArg (fun X : Matrix I I ℂ => X β α) h1Γh
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hsym]
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun β _ => re_mul_star_self ((1 - Γ) α β)
      rw [hsq, Fintype.sum_sigma,
        ← Finset.add_sum_erase Finset.univ
          (fun k' => ∑ j' : {j' : ι // R k' j' = true}, ‖(1 - Γ) α ⟨k', j'⟩‖ ^ 2)
          (Finset.mem_univ k)]
      congr 1
      have hfil : Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by
        ext k'; simp [Finset.mem_erase]
      rw [hfil]
      refine Finset.sum_congr rfl fun k' hk' => ?_
      have hkne : k' ≠ k := (Finset.mem_filter.mp hk').2
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hne : α ≠ ⟨k', j'⟩ := fun heq => hkne (congrArg Sigma.fst heq).symm
      simp [Matrix.sub_apply, hne]
    -- 5) Same-k sum ≤ Re(((U k)ᴴ * (1 - P) * U k) j j)
    have h1_sub_Γaa : 1 - (Γ α α).re = (((U k)ᴴ * (1 - P) * U k) j.1 j.1).re := by
      have h1P : (U k)ᴴ * (1 - P) * U k = 1 - (U k)ᴴ * P * U k := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUhU k]
      rw [h1P, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
        hΓ_entry k k j j]
    have hsame_k : (∑ j' : {j' : ι // R k j' = true}, ‖(1 - Γ) α ⟨k, j'⟩‖ ^ 2) ≤
        (((U k)ᴴ * (1 - P) * U k) j.1 j.1).re := by
      have hent : ∀ j' : {j' : ι // R k j' = true},
          (1 - Γ) α ⟨k, j'⟩ = ((U k)ᴴ * (1 - P) * U k) j.1 j'.1 := fun j' => by
        have h1P : (U k)ᴴ * (1 - P) * U k = 1 - (U k)ᴴ * P * U k := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUhU k]
        rw [h1P, Matrix.sub_apply, Matrix.sub_apply, hΓ_entry k k j j']
        by_cases hj : j = j'
        · subst hj; simp [α]
        · have hj1 : j.1 ≠ j'.1 := fun h => hj (Subtype.ext h)
          have hne : α ≠ ⟨k, j'⟩ := fun h => hj1 (congrArg (fun x : I => x.2.1) h)
          simp [hne, hj1]
      simp_rw [hent]
      set M : Matrix ι ι ℂ := (U k)ᴴ * (1 - P) * U k
      have hMh : Mᴴ = M := by
        simp [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hPh.eq, Matrix.mul_assoc]
      have hMM : M * M = M := by
        have h1Psq : (1 - P) * (1 - P) = 1 - P := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, hPP]
          abel
        calc M * M = (U k)ᴴ * (1 - P) * (U k * (U k)ᴴ) * (1 - P) * U k := by
              simp only [M, Matrix.mul_assoc]
          _ = (U k)ᴴ * ((1 - P) * (1 - P)) * U k := by
              rw [hUU k, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = M := by rw [h1Psq]
      have hfull : (M j.1 j.1).re = ∑ j' : ι, ‖M j.1 j'‖ ^ 2 := by
        have h1 : M j.1 j.1 = ∑ j' : ι, M j.1 j' * star (M j.1 j') := by
          conv_lhs => rw [← hMM]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hsym : M j' j.1 = star (M j.1 j') := by
            have := congrArg (fun X : Matrix ι ι ℂ => X j' j.1) hMh
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hsym]
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun j' _ => re_mul_star_self (M j.1 j')
      rw [hfull, ← Finset.sum_subtype (Finset.univ.filter (fun x => R k x = true))
        (by intro x; simp) (fun x => ‖M j.1 x‖ ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    -- 6) Cross-k sum = Re(((U k)ᴴ * (P * Q k' * P) * U k) j j)
    have hcross_k : ∀ k' : Fin N,
        (∑ j' : {j' : ι // R k' j' = true}, ‖Γ α ⟨k', j'⟩‖ ^ 2) =
          (((U k)ᴴ * (P * Q k' * P) * U k) j.1 j.1).re := fun k' => by
      set L : Matrix ι ι ℂ := (U k)ᴴ * P * U k'
      have hLh : Lᴴ = (U k')ᴴ * P * U k := by
        simp [L, Matrix.conjTranspose_mul, hPh.eq, Matrix.mul_assoc]
      have hprod : (U k)ᴴ * (P * Q k' * P) * U k =
          L * Matrix.diagonal (fun j' => if R k' j' then (1 : ℂ) else 0) * Lᴴ := by
        rw [hQspec k', hLh]
        simp only [L, Matrix.mul_assoc]
      have hlhs : (∑ j' : {j' : ι // R k' j' = true}, ‖Γ α ⟨k', j'⟩‖ ^ 2) =
          ∑ j' ∈ Finset.univ.filter (fun x => R k' x = true), ‖L j.1 j'‖ ^ 2 := by
        trans ∑ j' : {j' : ι // R k' j' = true}, ‖L j.1 j'.1‖ ^ 2
        · refine Finset.sum_congr rfl fun j' _ => by rw [hΓ_entry k k' j j']
        · exact (Finset.sum_subtype (Finset.univ.filter (fun x => R k' x = true))
            (by intro x; simp) (fun x => ‖L j.1 x‖ ^ 2)).symm
      rw [hlhs, Finset.sum_filter, hprod, Matrix.mul_apply, Complex.re_sum]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j' _ => ?_
      cases hr : R k' j'
      · simp
      · simp only [↓reduceIte, mul_one]
        exact (re_mul_star_self (L j.1 j')).symm
    simp_rw [hcross_k] at hΓsq_eq
    linarith
  -- Sum the pointwise bound over j ∈ R k, extend to all j : ι, and convert to traces
  have h1P_psd : (1 - P).PosSemidef := by
    have h1 : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hPP]
      abel
    rw [h1]; exact posSemidef_conjTranspose_mul (1 - P)
  have hPQk'P_psd : ∀ k' : Fin N, (P * Q k' * P).PosSemidef := fun k' => by
    have hQk'_psd : (Q k').PosSemidef := by
      have : Q k' = (Q k')ᴴ * Q k' := by rw [(hQh k').eq, hQQ k']
      rw [this]; exact posSemidef_conjTranspose_mul (Q k')
    have : P * Q k' * P = P * Q k' * Pᴴ := by rw [hPh.eq]
    rw [this]; exact hQk'_psd.mul_mul_conjTranspose_same P
  have hsum_R : ∑ j : {j : ι // R k j = true}, lam k j.1 * (1 - ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2) ≤
      2 * (T k * (1 - P)).trace.re +
      ∑ k' ∈ Finset.univ.filter (· ≠ k), (P * T k * P * Q k').trace.re := by
    have hstep1 : ∑ j : {j : ι // R k j = true}, lam k j.1 * (1 - ‖S ⟨k, j⟩ ⟨k, j⟩‖ ^ 2) ≤
        ∑ j : {j : ι // R k j = true}, lam k j.1 *
          (2 * (((U k)ᴴ * (1 - P) * U k) j.1 j.1).re +
           ∑ k' ∈ Finset.univ.filter (· ≠ k), (((U k)ᴴ * (P * Q k' * P) * U k) j.1 j.1).re) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt_bound j) (hlam0 k j.1)
    let g : ι → ℝ := fun j => lam k j *
      (2 * (((U k)ᴴ * (1 - P) * U k) j j).re +
       ∑ k' ∈ Finset.univ.filter (· ≠ k), (((U k)ᴴ * (P * Q k' * P) * U k) j j).re)
    have hnn_term : ∀ j : ι, 0 ≤ g j := fun j => by
      refine mul_nonneg (hlam0 k j) (add_nonneg ?_ ?_)
      · have h' : ((U k)ᴴ * (1 - P) * U k).PosSemidef := by
          simpa [Matrix.conjTranspose_conjTranspose] using h1P_psd.mul_mul_conjTranspose_same (U k)ᴴ
        linarith [posSemidef_diag_re_nonneg h' j]
      · refine Finset.sum_nonneg fun k' _ => ?_
        have h' : ((U k)ᴴ * (P * Q k' * P) * U k).PosSemidef := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            (hPQk'P_psd k').mul_mul_conjTranspose_same (U k)ᴴ
        exact posSemidef_diag_re_nonneg h' j
    have hstep2 : (∑ j : {j : ι // R k j = true}, g j.1) ≤ ∑ j : ι, g j := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun x => R k x = true)) (by intro x; simp)]
      exact Finset.sum_le_univ_sum_of_nonneg hnn_term
    have hstep3 : (∑ j : ι, g j) =
        2 * (T k * (1 - P)).trace.re +
        ∑ k' ∈ Finset.univ.filter (· ≠ k), (P * T k * P * Q k').trace.re := by
      simp only [g, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [htr_diag (1 - P), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [← htr_diag (P * Q k' * P)]
        have hcyc : (T k * (P * Q k' * P)).trace = (P * T k * P * Q k').trace := by
          rw [show T k * (P * Q k' * P) = (T k * P * Q k') * P by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        exact congrArg Complex.re hcyc
    linarith
  have h1P_tr_nn : 0 ≤ (T k * (1 - P)).trace.re :=
    posSemidef_trace_mul_re_nonneg (hT k).1 h1P_psd
  linarith
