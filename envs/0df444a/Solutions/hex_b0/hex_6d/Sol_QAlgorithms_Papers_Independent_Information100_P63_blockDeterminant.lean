-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.blockDeterminant
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:24:01.933582+00:00
-- url     : https://prove2.me/submissions/fa60e301-b687-4f41-b278-4d834d9b5e1d

import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace QAlgorithms.Papers.Independent.Information100.P63

private def logDetPD {n : Type*} [Fintype n] [DecidableEq n] (A : Mat n) : ℝ :=
  Real.log A.det.re

private lemma logDetPD_eq_trace_log {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n} (hA : A.PosDef) : logDetPD A = (CFC.log A).trace.re := by
  rw [logDetPD, hA.isHermitian.det_eq_prod_eigenvalues]
  change Real.log (∏ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  rw [CFC.log, hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Complex.re_sum]

/-- Concavity of the matrix logarithm gives a scalar inequality after taking real traces. -/
private lemma logDetPD_average {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : ι → Mat n) (hA : ∀ i, (A i).PosDef) (hc : (Fintype.card ι : ℝ) ≠ 0) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, logDetPD (A i) ≤
      logDetPD ((Fintype.card ι : ℝ)⁻¹ • ∑ i, A i) := by
  classical
  let w : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) hc.symm)
  have hsum : (∑ _i : ι, w) = 1 := by simp [w, hc, Finset.sum_const, nsmul_eq_mul]
  have havg : (w • ∑ i, A i).PosDef := by
    have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr
      (Fintype.card_pos_iff.mp (by exact_mod_cast (inv_pos.mp hw)))
    exact (Matrix.posDef_sum hne (fun i _ => hA i)).smul hw
  have hJ := (CFC.concaveOn_log (A := Mat n)).le_map_sum
    (t := Finset.univ) (w := fun _ : ι => w) (p := A)
    (fun _ _ => hw.le) hsum (fun i _ => (hA i).isStrictlyPositive)
  simp only [← Finset.smul_sum] at hJ
  have htrace := Complex.nonneg_iff.mp (Matrix.le_iff.mp hJ).trace_nonneg |>.1
  rw [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at htrace
  simpa [logDetPD_eq_trace_log havg, fun i => logDetPD_eq_trace_log (hA i),
    Matrix.trace_smul, Matrix.trace_sum, Complex.re_sum, w] using htrace

/-- The two shifted Gram matrices have the same determinant. For a negative coefficient,
Schur complements transfer positive semidefiniteness between them. -/
private lemma posDef_gram_swap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : Matrix m n ℂ) (c : ℝ)
    (h : (1 + c • (Tᴴ * T)).PosDef) : (1 + c • (T * Tᴴ)).PosDef := by
  have hdet : (1 + c • (T * Tᴴ)).det = (1 + c • (Tᴴ * T)).det := by
    simpa only [Matrix.smul_mul, Matrix.mul_smul] using
      (Matrix.det_one_add_mul_comm (c • T) Tᴴ)
  refine (Matrix.PosSemidef.posDef_iff_det_ne_zero ?_).mpr ?_
  · by_cases hc : 0 ≤ c
    · exact PosSemidef.one.add ((posSemidef_self_mul_conjTranspose T).smul hc)
    · let Q := Real.sqrt (-c) • T
      have hscale₁ : Qᴴ * Q = (-c) • (Tᴴ * T) := by
        simp [Q, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← pow_two, Real.sq_sqrt (by linarith : 0 ≤ -c)]
      have hscale₂ : Q * Qᴴ = (-c) • (T * Tᴴ) := by
        simp [Q, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← pow_two, Real.sq_sqrt (by linarith : 0 ≤ -c)]
      let : Invertible (1 : Mat m) := invertibleOne
      let : Invertible (1 : Mat n) := invertibleOne
      have hin : ((1 : Mat n) - Qᴴ * Q).PosSemidef := by
        simpa [hscale₁, sub_eq_add_neg] using h.posSemidef
      have hblock := (Matrix.PosDef.fromBlocks₁₁ Q (1 : Mat n)
        (PosDef.one : (1 : Mat m).PosDef)).mpr (by simpa using hin)
      have hout := (Matrix.PosDef.fromBlocks₂₂ (1 : Mat m) Q
        (PosDef.one : (1 : Mat n).PosDef)).mp hblock
      simpa [hscale₂, sub_eq_add_neg] using hout
  · rw [hdet]
    exact (ne_of_gt h.det_pos)

private lemma logDetPD_of_det_mul {m n j : Type*}
    [Fintype m] [Fintype n] [Fintype j] [DecidableEq m] [DecidableEq n] [DecidableEq j]
    {C : Mat m} {A : Mat n} {B : Mat j} (hA : A.PosDef) (hB : B.PosDef)
    (h : C.det = A.det * B.det) : logDetPD C = logDetPD A + logDetPD B := by
  have ha := Complex.pos_iff.mp hA.det_pos
  have hb := Complex.pos_iff.mp hB.det_pos
  simp only [logDetPD, h, Complex.mul_re, ← ha.2, zero_mul, sub_zero]
  exact Real.log_mul ha.1.ne' hb.1.ne'

private lemma logDetPD_blockDiagonal {n ι : Type*}
    [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (B : ι → Mat n) (hB : ∀ i, (B i).PosDef) :
    logDetPD (blockDiagonal B) = ∑ i, logDetPD (B i) := by
  have hreal (i : ι) : Matrix.det (B i) = ((Matrix.det (B i)).re : ℂ) := by
    apply Complex.ext (by simp)
    simpa using (Complex.pos_iff.mp (hB i).det_pos).2.symm
  rw [logDetPD, det_blockDiagonal]
  rw [show (∏ i, (B i).det) = ∏ i, (((B i).det.re : ℝ) : ℂ) from
    Finset.prod_congr rfl fun i _ => hreal i]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod]
  · rfl
  · exact fun i _ => (Complex.pos_iff.mp (hB i).det_pos).1.ne'

private def blockColumn {m n ι : Type*} (S : Matrix m (n × ι) ℂ) (i : ι) : Matrix m n ℂ :=
  S.submatrix id (fun a => (a,i))

private lemma mul_blockDiagonal_apply {m n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    (S : Matrix m (n × ι) ℂ) (B : ι → Mat n) (a : m) (x : n × ι) :
    (S * blockDiagonal B) a x = (blockColumn S x.2 * B x.2) a x.1 := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_ite, blockColumn]

private lemma mul_blockDiagonal_mul_adjoint {m n ι : Type*}
    [Fintype n] [Fintype ι] [DecidableEq ι] (S : Matrix m (n × ι) ℂ) (B : ι → Mat n) :
    S * blockDiagonal B * Sᴴ = ∑ i, blockColumn S i * B i * (blockColumn S i)ᴴ := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [mul_blockDiagonal_apply, conjTranspose_apply, blockColumn, submatrix_apply, id_eq]

private lemma blockDiagonal_inv {n ι : Type*}
    [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (B : ι → Mat n) (hB : ∀ i, (B i).PosDef) :
    (blockDiagonal B)⁻¹ = blockDiagonal (fun i => (B i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal_mul]
  simp_rw [fun i => Matrix.mul_nonsing_inv (B i) ((Matrix.isUnit_iff_isUnit_det _).mp (hB i).isUnit)]
  exact Matrix.blockDiagonal_one

set_option maxHeartbeats 800000 in
/-- Lemma 3 in the coordinate basis, with the coefficients expressed before substitution. -/
private lemma block_inequality {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (R : Mat (n × ι)) (hR : R.PosSemidef) (t p c : ℝ) (ht : 0 < t) (hp : 0 ≤ p)
    (hc : 0 ≤ p + (Fintype.card ι : ℝ) * c) (hcard : (Fintype.card ι : ℝ) ≠ 0) :
    let X (i : ι) := R.submatrix (fun a => (a,i)) (fun a => (a,i))
    (Fintype.card ι : ℝ)⁻¹ * ∑ i,
      (logDetPD (t • (1 : Mat n) + (p + (Fintype.card ι : ℝ) * c) • X i) +
      ((Fintype.card ι : ℝ) - 1) * logDetPD (t • (1 : Mat n) + p • X i)) ≤
      logDetPD (blockDiagonal (fun i => t • (1 : Mat n) + p • X i) + c • R) := by
  classical
  intro X
  let N : ℝ := Fintype.card ι
  let B (i : ι) : Mat n := t • (1 : Mat n) + p • X i
  let C (i : ι) : Mat n := t • (1 : Mat n) + (p + N * c) • X i
  let D := blockDiagonal B
  change N⁻¹ * ∑ i, (logDetPD (C i) + (N - 1) * logDetPD (B i)) ≤ logDetPD (D + c • R)
  have hX (i : ι) : (X i).PosSemidef := hR.submatrix _
  have hB (i : ι) : (B i).PosDef := (PosDef.one.smul ht).add_posSemidef ((hX i).smul hp)
  have hC (i : ι) : (C i).PosDef := (PosDef.one.smul ht).add_posSemidef ((hX i).smul hc)
  have hCadd (i : ι) : C i = B i + (N * c) • X i := by
    simp only [C, B, add_smul, add_assoc]
  -- Factor the input and normalize each block of columns by its positive shift.
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  rw [Matrix.star_eq_conjTranspose] at hS
  let W (i : ι) := CFC.sqrt ((B i)⁻¹)
  have hW (i : ι) : (W i)ᴴ = W i := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hWsq (i : ι) : W i * W i = (B i)⁻¹ := CFC.sqrt_mul_sqrt_self _ (hB i).inv.posSemidef.nonneg
  have hWunit (i : ι) : IsUnit (W i) := by
    apply isUnit_of_mul_isUnit_left (y := W i)
    rw [hWsq]
    exact (hB i).inv.isUnit
  have hWconj (i : ι) : (W i)ᴴ * B i * W i = 1 := by
    apply (hWunit i).mul_right_cancel
    rw [Matrix.mul_assoc ((W i)ᴴ * B i), hWsq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hB i).isUnit), mul_one, one_mul, hW]
  let T (i : ι) := blockColumn S i * W i
  let A (i : ι) : Mat (n × ι) := 1 + (N * c) • (T i * (T i)ᴴ)
  have hsmall (i : ι) : 1 + (N * c) • ((T i)ᴴ * T i) = (W i)ᴴ * C i * W i := by
    rw [hCadd, Matrix.mul_add, Matrix.add_mul, hWconj, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    congr 1
    have hx : (blockColumn S i)ᴴ * blockColumn S i = X i := by
      ext a b
      rw [show X i a b = R (a,i) (b,i) from rfl, hS]
      rfl
    rw [← hx, Matrix.mul_assoc]
  have hA (i : ι) : (A i).PosDef :=
    posDef_gram_swap (T i) (N * c) (hsmall i ▸
      ((hWunit i).posDef_star_left_conjugate_iff.mpr (hC i)))
  have hprod (i : ι) : (C i).det = (B i).det * (A i).det := by
    have hcomm : (A i).det = (1 + (N * c) • ((T i)ᴴ * T i)).det := by
      simpa only [A, Matrix.smul_mul, Matrix.mul_smul] using
        (Matrix.det_one_add_mul_comm ((N * c) • T i) (T i)ᴴ)
    have hunitdet := congrArg Matrix.det (hWconj i)
    rw [hcomm, hsmall]
    calc
      _ = (C i).det * ((W i)ᴴ * B i * W i).det := by rw [hunitdet, Matrix.det_one, mul_one]
      _ = _ := by simp only [Matrix.det_mul]; ring
  have hlogC (i : ι) : logDetPD (C i) = logDetPD (B i) + logDetPD (A i) :=
    logDetPD_of_det_mul (hB i) (hA i) (hprod i)
  -- The normalized Gram matrices average to the determinant-lemma factor.
  have hsumTT : ∑ i, T i * (T i)ᴴ = S * D⁻¹ * Sᴴ := by
    rw [show D⁻¹ = blockDiagonal (fun i => (B i)⁻¹) from blockDiagonal_inv B hB,
      mul_blockDiagonal_mul_adjoint]
    apply Finset.sum_congr rfl
    intro i _
    simp only [T, Matrix.conjTranspose_mul, hW]
    simp only [← hWsq, Matrix.mul_assoc]
  have havg : N⁻¹ • ∑ i, A i = 1 + c • (S * D⁻¹ * Sᴴ) := by
    simp only [A, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Finset.smul_sum, smul_add, hsumTT]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, ← mul_assoc,
      show N⁻¹ * N = 1 from inv_mul_cancel₀ hcard, one_smul, one_mul]
  have hJ := logDetPD_average A hA hcard
  change N⁻¹ * ∑ i, logDetPD (A i) ≤ logDetPD (N⁻¹ • ∑ i, A i) at hJ
  have hDdet : IsUnit D.det := by
    rw [show D = blockDiagonal B from rfl, Matrix.det_blockDiagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (ne_of_gt (hB i).det_pos))
  have hbigdet : (D + c • R).det = D.det * (N⁻¹ • ∑ i, A i).det := by
    rw [havg, hS, ← Matrix.smul_mul]
    simpa only [Matrix.mul_smul] using Matrix.det_add_mul (A := D) (c • Sᴴ) S hDdet
  have hsumlogB := logDetPD_blockDiagonal B hB
  have hlogD : logDetPD (D + c • R) = logDetPD D + logDetPD (N⁻¹ • ∑ i, A i) := by
    have hn : 0 < N := lt_of_le_of_ne (Nat.cast_nonneg _) hcard.symm
    have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr
      (Fintype.card_pos_iff.mp (by change (0 : ℝ) < ↑(Fintype.card ι) at hn; exact_mod_cast hn))
    apply logDetPD_of_det_mul _ ((Matrix.posDef_sum hne fun i _ => hA i).smul (inv_pos.mpr hn)) hbigdet
    have hd : ∀ i, ∃ V : Mat n, B i = Vᴴ * V := fun i => by
      simpa only [Matrix.star_eq_conjTranspose] using
        CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hB i).posSemidef.nonneg
    choose V hV using hd
    have hVdiag : D = (blockDiagonal V)ᴴ * blockDiagonal V := by
      simp only [D, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← hV]
    have hDpos : D.PosSemidef := hVdiag ▸ posSemidef_conjTranspose_mul_self _
    exact hDpos.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hDdet)
  rw [hlogD, show logDetPD D = ∑ i, logDetPD (B i) from hsumlogB]
  calc
    _ = (∑ i, logDetPD (B i)) + N⁻¹ * ∑ i, logDetPD (A i) := by
      have h (i : ι) : logDetPD (C i) + (N - 1) * logDetPD (B i) =
          N * logDetPD (B i) + logDetPD (A i) := by rw [hlogC]; ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
        show N⁻¹ * N = 1 from inv_mul_cancel₀ hcard, one_mul]
    _ ≤ _ := add_le_add (le_refl _) hJ

end QAlgorithms.Papers.Independent.Information100.P63

open QAlgorithms.Papers.Independent.Information100.P63

set_option maxHeartbeats 800000 in
theorem solution (d m : ℕ) (hd : 2 ≤ d) (_hm : 0 < m)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (_hu : ∀ i j, Complex.normSq ((U : Mat (Fin d)) j i) = 1 / (d : ℝ))
    (R : Mat (Fin d × Fin m)) (hR : R.PosSemidef) (p t : ℝ)
    (hp : 0 ≤ p) (hpmax : p ≤ pMax d) (ht : 0 < t) :
    (1 / (d : ℝ)) * ∑ i : Fin d,
      (logDet t (((d : ℝ) * alpha d p : ℂ) • block (U : Mat (Fin d)) R i i) +
      (d-1 : ℝ) * logDet t (((d : ℝ) * beta d p : ℂ) • block (U : Mat (Fin d)) R i i)) ≤
      logDet t (phaseDamping p (U : Mat (Fin d)) R) := by
  classical
  -- Mathlib orders the coordinate within each block before the block index.
  let u := (U : Mat (Fin d))
  let J : Fin m × Fin d ≃ Fin d × Fin m := Equiv.prodComm _ _
  let R₀ := R.submatrix J J
  let Z := (1 : Mat (Fin m)) ⊗ₖ u
  let R' := Zᴴ * R₀ * Z
  let X (i : Fin d) := block u R i i
  let c : ℝ := 1 - p
  have hZZ : Z * Zᴴ = 1 := by
    simp only [Z, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
    have hu : u * uᴴ = 1 := Unitary.coe_mul_star_self U
    rw [hu, Matrix.one_kronecker_one]
  have hZentry (a b : Fin m × Fin d) :
      Z a b = if a.1 = b.1 then u a.2 b.2 else 0 := by
    simp [Z, Matrix.one_apply, ite_mul]
  have hR' : R'.PosSemidef := (hR.submatrix J).conjTranspose_mul_mul_same Z
  have hleft (a b : Fin m) (i y : Fin d) :
      (Zᴴ * R₀) (a,i) (b,y) = ∑ x, conj (u x i) * R (x,a) (y,b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.conjTranspose_apply, hZentry, R₀, J, apply_ite, ite_mul]
  have hX (i : Fin d) : R'.submatrix (fun a => (a,i)) (fun a => (a,i)) = X i := by
    ext a b
    change R' (a,i) (b,i) = X i a b
    rw [show R' = (Zᴴ * R₀) * Z from rfl, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hZentry, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, hleft, Finset.sum_mul, X, block]
    exact Finset.sum_comm
  have hD (a b : Fin m × Fin d) :
      (Z * blockDiagonal X * Zᴴ) a b = ∑ i, u a.2 i * X i a.1 b.1 * conj (u b.2 i) := by
    rw [mul_blockDiagonal_mul_adjoint, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hcol (x : Fin m × Fin d) (y : Fin m) :
        blockColumn Z i x y = if x.1 = y then u x.2 i else 0 := hZentry x (y,i)
    have hmul (y : Fin m) : (blockColumn Z i * X i) a y = u a.2 i * X i a.1 y := by
      simp [Matrix.mul_apply, hcol, ite_mul]
    simp [Matrix.mul_apply, hcol, hmul, apply_ite]
  have hB : blockDiagonal (fun i => t • (1 : Mat (Fin m)) + p • X i) =
      t • (1 : Mat (Fin m × Fin d)) + p • blockDiagonal X := by
    rw [show (fun i => t • (1 : Mat (Fin m)) + p • X i) = t • 1 + p • X from rfl,
      Matrix.blockDiagonal_add, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_smul,
      Matrix.blockDiagonal_one]
  have hRback : Z * R' * Zᴴ = R₀ := by
    simp only [R', Matrix.mul_assoc, hZZ, mul_one]
    rw [← Matrix.mul_assoc, hZZ, one_mul]
  have hshift (a b : Fin m × Fin d) :
      ((t : ℂ) • (1 : Mat (Fin d × Fin m)) + phaseDamping p u R).submatrix J J a b =
        (t • (1 : Mat (Fin m × Fin d)) + c • R₀ + p • (Z * blockDiagonal X * Zᴴ)) a b := by
    have hId : (1 : Mat (Fin d × Fin m)) (J a) (J b) = (1 : Mat (Fin m × Fin d)) a b :=
      congrArg (fun M : Mat (Fin m × Fin d) => M a b) (Matrix.submatrix_one_equiv J)
    change (t : ℂ) * (1 : Mat (Fin d × Fin m)) (J a) (J b) +
        ((c : ℂ) * R (J a) (J b) + (p : ℂ) *
          ∑ i, u a.2 i * X i a.1 b.1 * conj (u b.2 i)) =
      (t : ℂ) * (1 : Mat (Fin m × Fin d)) a b + (c : ℂ) * R (J a) (J b) +
        (p : ℂ) * (Z * blockDiagonal X * Zᴴ) a b
    rw [hId, hD, add_assoc]
  have hconj : ((t : ℂ) • (1 : Mat (Fin d × Fin m)) + phaseDamping p u R).submatrix J J =
      Z * (blockDiagonal (fun i => t • (1 : Mat (Fin m)) + p • X i) + c • R') * Zᴴ := by
    ext a b
    rw [hshift, hB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hZZ, hRback, add_right_comm]
  have hdet (Y : Mat (Fin m × Fin d)) : (Z * Y * Zᴴ).det = Y.det := by
    have h := congrArg Matrix.det hZZ
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, h, one_mul]
  have hlog : logDet t (phaseDamping p u R) =
      logDetPD (blockDiagonal (fun i => t • (1 : Mat (Fin m)) + p • X i) + c • R') := by
    rw [logDet, logDetPD, ← Matrix.det_submatrix_equiv_self J, hconj, hdet]
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hh : 0 < (d : ℝ)^2 - 1 := by nlinarith
  have hpmax' := (le_div_iff₀ hh).mp hpmax
  have hc : 0 ≤ p + (d : ℝ) * c := by
    apply (mul_nonneg_iff_of_pos_right (by linarith : (0 : ℝ) < (d : ℝ) + 1)).mp
    change 0 ≤ (p + (d : ℝ) * (1 - p)) * ((d : ℝ) + 1)
    nlinarith only [hpmax', hdpos]
  have halpha : p + (d : ℝ) * c = (d : ℝ) * alpha d p := by
    unfold alpha c
    field_simp [hdpos.ne']
    ring
  have hbeta : p = (d : ℝ) * beta d p := by
    simp [beta, mul_div_cancel₀, hdpos.ne']
  have hL := block_inequality R' hR' t p c ht hp
    (by simpa only [Fintype.card_fin] using hc) (by simpa only [Fintype.card_fin] using hdpos.ne')
  simp only [hX, Fintype.card_fin, halpha] at hL
  have hlog_shift (x : ℝ) (M : Mat (Fin m)) :
      logDetPD (t • (1 : Mat (Fin m)) + x • M) = logDet t ((x : ℂ) • M) := rfl
  rw [hlog]
  simp only [← Complex.ofReal_mul, ← hbeta, one_div]
  simpa only [hlog_shift] using hL
