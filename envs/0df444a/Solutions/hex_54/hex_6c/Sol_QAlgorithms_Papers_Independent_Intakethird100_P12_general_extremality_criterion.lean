-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P12.general_extremality_criterion
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:05:12.094675+00:00
-- url     : https://prove2.me/submissions/886e688f-8a9f-47bf-a68b-b6d5f81c72c8

import Definitions.hex_db.hex_1c.Def_QAlgorithms_Papers_Independent_Intakethird100_P12
open scoped ComplexConjugate ComplexOrder Matrix
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P12

namespace P12Aux

lemma herm_bound {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ ((c : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef ∧
      ((c : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2
    simpa [hU] using this
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [← hU] at hspec
  set c : ℝ := 1 + ∑ i, |hH.eigenvalues i| with hc
  have hcpos : 0 < c := by
    have : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hbd : ∀ i, |hH.eigenvalues i| ≤ c := by
    intro i
    have : |hH.eigenvalues i| ≤ ∑ j, |hH.eigenvalues j| :=
      Finset.single_le_sum (f := fun j => |hH.eigenvalues j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨c, hcpos, ?_, ?_⟩
  · have : (c : ℂ) • (1 : Matrix n n ℂ) + H =
        U * Matrix.diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      have h1 : (c : ℂ) • (1 : Matrix n n ℂ) = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [this]
    have hd : (Matrix.diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have := hbd i
      have := neg_abs_le (hH.eigenvalues i)
      exact_mod_cast (by linarith : (0:ℝ) ≤ c + hH.eigenvalues i)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have : (c : ℂ) • (1 : Matrix n n ℂ) - H =
        U * Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      have h1 : (c : ℂ) • (1 : Matrix n n ℂ) = U * ((c : ℂ) • (1 : Matrix n n ℂ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [this]
    have hd : (Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have := hbd i
      have := le_abs_self (hH.eigenvalues i)
      exact_mod_cast (by linarith : (0:ℝ) ≤ c - hH.eigenvalues i)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this


lemma exists_whiten {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : K.PosDef) :
    ∃ W : Matrix n n ℂ, IsUnit W ∧ Wᴴ * K * W = 1 := by
  set U := (hK.1.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := (Unitary.mem_iff.mp hK.1.eigenvectorUnitary.2).2
    simpa [hU] using this
  have hUU' : star U * U = 1 := by
    have := (Unitary.mem_iff.mp hK.1.eigenvectorUnitary.2).1
    simpa [hU] using this
  have hspec := hK.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [← hU] at hspec
  have hpos := hK.eigenvalues_pos
  set d : n → ℂ := fun i => (((Real.sqrt (hK.1.eigenvalues i))⁻¹ : ℝ) : ℂ) with hd
  refine ⟨U * Matrix.diagonal d, ?_, ?_⟩
  · have h1 : IsUnit U := by
      refine ⟨⟨U, star U, hUU, hUU'⟩, rfl⟩
    have h2 : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro i
      simp only [hd]
      have := Real.sqrt_pos.mpr (hpos i)
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (inv_pos.mpr this).ne')
    exact h1.mul h2
  · have hKe : K = U * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      rfl
    have hc : Uᴴ = star U := rfl
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hc]
    have e1 : star U * K * U = Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) := by
      have hh := congrArg (fun M => star U * M * U) hKe
      refine hh.trans ?_
      calc star U * (U * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * star U) * U
          = (star U * U) * Matrix.diagonal (fun i => ((hK.1.eigenvalues i : ℝ) : ℂ)) * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU']; simp
    calc Matrix.diagonal (star d) * star U * K * (U * Matrix.diagonal d)
        = Matrix.diagonal (star d) * (star U * K * U) * Matrix.diagonal d := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [e1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have := Real.sqrt_pos.mpr (hpos i)
          have h3 := Real.mul_self_sqrt (hpos i).le
          simp only [hd, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
          have : ((Real.sqrt (hK.1.eigenvalues i))⁻¹ : ℝ) * (hK.1.eigenvalues i) * (Real.sqrt (hK.1.eigenvalues i))⁻¹ = 1 := by
            field_simp
            nlinarith [h3]
          exact_mod_cast this

lemma exists_pert {n : Type*} [Fintype n] [DecidableEq n] (K L : Matrix n n ℂ) (hK : K.PosDef)
    (hL : L.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (K + (t : ℂ) • L).PosSemidef ∧ (K - (t : ℂ) • L).PosSemidef := by
  obtain ⟨W, hW, hWK⟩ := exists_whiten K hK
  have hH : (Wᴴ * L * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL.eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  obtain ⟨c, hc, hp, hm⟩ := herm_bound _ hH
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_, ?_⟩
  · have hu : (Wᴴ * (K + ((c⁻¹ : ℝ) : ℂ) • L) * W).PosSemidef := by
      have : Wᴴ * (K + ((c⁻¹ : ℝ) : ℂ) • L) * W = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) + Wᴴ * L * W) := by
        rw [Matrix.mul_add, Matrix.add_mul, hWK, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
          push_cast; field_simp
        rw [this, one_smul]
      rw [this]
      exact hp.smul (by exact_mod_cast (inv_pos.mpr hc).le)
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hW).mp (by simpa [Matrix.star_eq_conjTranspose] using hu)
  · have hu : (Wᴴ * (K - ((c⁻¹ : ℝ) : ℂ) • L) * W).PosSemidef := by
      have : Wᴴ * (K - ((c⁻¹ : ℝ) : ℂ) • L) * W = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) - Wᴴ * L * W) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hWK, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
          push_cast; field_simp
        rw [this, one_smul]
      rw [this]
      exact hm.smul (by exact_mod_cast (inv_pos.mpr hc).le)
    exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hW).mp (by simpa [Matrix.star_eq_conjTranspose] using hu)


lemma rankRow_eq {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankRow h A = (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A).submatrix id (rankSplitEquiv h).symm := by
  ext i j
  simp only [rankRow, Matrix.submatrix_apply, id]
  rcases hj : (rankSplitEquiv h).symm j with l | l
  · simp [Matrix.fromCols, Matrix.one_apply, eq_comm]
  · simp [Matrix.fromCols]

lemma blk_eq {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h K A = (rankRow h A)ᴴ * K * rankRow h A := by
  rw [rankRow_eq, Matrix.conjTranspose_submatrix]
  have e1 : ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)ᴴ * K * (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)).submatrix
      (rankSplitEquiv h).symm (rankSplitEquiv h).symm =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A)ᴴ.submatrix (rankSplitEquiv h).symm id * K *
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℂ) A).submatrix id (rankSplitEquiv h).symm := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp
  rw [← e1]
  unfold rankBlockMatrix
  congr 1
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
  rw [Matrix.fromRows_mul, Matrix.mul_fromCols, ← Matrix.fromRows_fromCols_eq_fromBlocks]
  simp [Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]


lemma blk_add {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ) (t : ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (K + t • L) A = rankBlockMatrix h K A + t • rankBlockMatrix h L A := by
  rw [blk_eq, blk_eq, blk_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma blk_sub {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (K - L) A = rankBlockMatrix h K A - rankBlockMatrix h L A := by
  rw [blk_eq, blk_eq, blk_eq, Matrix.mul_sub, Matrix.sub_mul]

lemma blk_smul {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (t : ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) :
    rankBlockMatrix h (t • K) A = t • rankBlockMatrix h K A := by
  rw [blk_eq, blk_eq, Matrix.mul_smul, Matrix.smul_mul]

lemma blk_psd {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (hK : K.PosSemidef)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) : (rankBlockMatrix h K A).PosSemidef := by
  rw [blk_eq]
  exact hK.conjTranspose_mul_mul_same _

lemma blk_apply_ll {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (i j : Fin k) :
    rankBlockMatrix h K A (rankSplitEquiv h (Sum.inl i)) (rankSplitEquiv h (Sum.inl j)) = K i j := by
  simp [rankBlockMatrix, Matrix.submatrix]

lemma blk_eq_zero {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (h0 : rankBlockMatrix h K A = 0) : K = 0 := by
  ext i j
  have := blk_apply_ll h K A i j
  rw [h0] at this
  simpa using this.symm

lemma blk_inj {n k : ℕ} (h : k ≤ n) (K L : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (h0 : rankBlockMatrix h K A = rankBlockMatrix h L A) : K = L := by
  ext i j
  have := blk_apply_ll h K A i j
  rw [h0, blk_apply_ll] at this
  exact this.symm

/-- the coordinate change -/
def Phi {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) : Matrix (Fin (d1*d2)) (Fin (d1*d2)) ℂ :=
  permuteMatrix p (flatMatrix M)

lemma Phi_apply {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    Phi p M = M.submatrix (fun i => finProdFinEquiv.symm (p i)) (fun i => finProdFinEquiv.symm (p i)) := rfl

lemma Phi_add {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    Phi p (M + t • N) = Phi p M + t • Phi p N := by
  ext i j; simp [Phi_apply]

lemma Phi_sub {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    Phi p (M - N) = Phi p M - Phi p N := by
  ext i j; simp [Phi_apply]

lemma Phi_psd_iff {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) : (Phi p M).PosSemidef ↔ M.PosSemidef := by
  rw [Phi_apply]
  exact Matrix.posSemidef_submatrix_equiv (p.trans finProdFinEquiv.symm) 

lemma Phi_inj {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (h : Phi p M = Phi p N) : M = N := by
  ext a b
  have := congrFun (congrFun h (p.symm (finProdFinEquiv a))) (p.symm (finProdFinEquiv b))
  simpa only [Phi_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using this

lemma Phi_phys {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (L : Matrix (Fin k) (Fin k) ℂ) :
    Phi p (physicalPerturbation h p A L) = rankBlockMatrix h L A := by
  ext i j
  simp only [Phi_apply, physicalPerturbation, permuteMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

lemma traceRight_add {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    traceRight (M + t • N) = traceRight M + t • traceRight N := by
  ext i j; simp [traceRight, Finset.sum_add_distrib, Finset.mul_sum]

lemma traceLeft_add {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    traceLeft (M + t • N) = traceLeft M + t • traceLeft N := by
  ext i j; simp [traceLeft, Finset.sum_add_distrib, Finset.mul_sum]

lemma traceRight_sub {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    traceRight (M - N) = traceRight M - traceRight N := by
  ext i j; simp [traceRight, Finset.sum_sub_distrib]

lemma traceLeft_sub {d1 d2 : ℕ} (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    traceLeft (M - N) = traceLeft M - traceLeft N := by
  ext i j; simp [traceLeft, Finset.sum_sub_distrib]

lemma trace_traceRight {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (traceRight M).trace = M.trace := by
  simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

lemma trace_traceLeft {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, traceLeft, Fintype.sum_prod_type, Matrix.diag_apply, Matrix.of_apply]
  exact Finset.sum_comm

end P12Aux

namespace P12Aux

lemma blk_apply {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin (n-k)) ℂ) (s s' : Fin k ⊕ Fin (n-k)) :
    rankBlockMatrix h K A (rankSplitEquiv h s) (rankSplitEquiv h s') =
      (Matrix.fromBlocks K (K*A) (A.conjTranspose*K) (A.conjTranspose*K*A)) s s' := by
  simp [rankBlockMatrix]

/-- kernel vector -/
def kvec {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) (y : Fin (n-k) → ℂ) : Fin n → ℂ :=
  fun j => Sum.elim (fun l => -(A.mulVec y) l) y ((rankSplitEquiv h).symm j)

lemma rankRow_kvec {n k : ℕ} (h : k ≤ n) (A : Matrix (Fin k) (Fin (n-k)) ℂ) (y : Fin (n-k) → ℂ) :
    (rankRow h A).mulVec (kvec h A y) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← (rankSplitEquiv h).sum_comp, Fintype.sum_sum_type]
  simp [rankRow, kvec, Matrix.mulVec, dotProduct]

lemma sum_rank {n k : ℕ} (h : k ≤ n) (f : Fin n → ℂ) :
    ∑ j, f j = ∑ l : Fin k, f (rankSplitEquiv h (Sum.inl l)) + ∑ m : Fin (n-k), f (rankSplitEquiv h (Sum.inr m)) := by
  rw [← (rankSplitEquiv h).sum_comp, Fintype.sum_sum_type]

lemma block_le {n k : ℕ} (h : k ≤ n) (K : Matrix (Fin k) (Fin k) ℂ) (A : Matrix (Fin k) (Fin (n-k)) ℂ)
    (N' : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (ha : 0 < a) (hN' : N'.PosSemidef)
    (hle : (rankBlockMatrix h K A - (a : ℂ) • N').PosSemidef) :
    ∃ P : Matrix (Fin k) (Fin k) ℂ, P.IsHermitian ∧ N' = rankBlockMatrix h P A := by
  set e := rankSplitEquiv h with he
  have hker : ∀ y, N'.mulVec (kvec h A y) = 0 := by
    intro y
    set v := kvec h A y with hv
    have hNv : (rankBlockMatrix h K A).mulVec v = 0 := by
      rw [blk_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rankRow_kvec]; simp
    have h1 : 0 ≤ star v ⬝ᵥ (rankBlockMatrix h K A - (a : ℂ) • N').mulVec v := hle.dotProduct_mulVec_nonneg v
    have h2 : 0 ≤ star v ⬝ᵥ N'.mulVec v := hN'.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, hNv, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at h1
    simp only [dotProduct_zero, zero_sub, smul_eq_mul] at h1
    set q := star v ⬝ᵥ N'.mulVec v with hq
    have hq0 : q = 0 := by
      have hr := (Complex.nonneg_iff.mp h2)
      have hr1 := (Complex.nonneg_iff.mp h1)
      have : (-((a : ℂ) * q)).re = -a * q.re := by simp
      rw [this] at hr1
      have : q.re = 0 := by nlinarith [hr.1, hr1.1]
      apply Complex.ext
      · simpa using this
      · simpa using hr.2.symm
    exact (hN'.dotProduct_mulVec_zero_iff v).mp hq0
  have hcol : ∀ (r : Fin n) (m : Fin (n-k)),
      N' r (e (Sum.inr m)) = ∑ l : Fin k, N' r (e (Sum.inl l)) * A l m := by
    intro r m
    have := congrFun (hker (Pi.single m 1)) r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [sum_rank h] at this
    simp [kvec, Matrix.mulVec, dotProduct, he] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib] at this
    rw [Finset.sum_neg_distrib] at this
    show N' r (e (Sum.inr m)) = _
    linear_combination this
  set P : Matrix (Fin k) (Fin k) ℂ := fun i j => N' (e (Sum.inl i)) (e (Sum.inl j)) with hP
  have hH : N'.IsHermitian := hN'.1
  have hconj : ∀ r s, N' s r = star (N' r s) := by
    intro r s
    have := congrFun (congrFun hH s) r
    simp only [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hPd : ∀ i j, P i j = N' (e (Sum.inl i)) (e (Sum.inl j)) := fun _ _ => rfl
  have hPH' : ∀ i j, P j i = star (P i j) := fun i j => by rw [hPd, hPd]; exact hconj _ _
  have hPH : P.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    exact (hPH' j i).symm
  refine ⟨P, hPH, ?_⟩
  have hlr : ∀ i m, N' (e (Sum.inl i)) (e (Sum.inr m)) = (P * A) i m := by
    intro i m
    rw [hcol, Matrix.mul_apply]
  have hrl : ∀ m j, N' (e (Sum.inr m)) (e (Sum.inl j)) = (A.conjTranspose * P) m j := by
    intro m j
    rw [hconj, hlr, Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul, Matrix.conjTranspose_apply, hPH' j l]
  have hrr : ∀ m m', N' (e (Sum.inr m)) (e (Sum.inr m')) = (A.conjTranspose * P * A) m m' := by
    intro m m'
    rw [hcol, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrl]
  ext a b
  obtain ⟨s, rfl⟩ := e.surjective a
  obtain ⟨s', rfl⟩ := e.surjective b
  rw [blk_apply]
  rcases s with i | m <;> rcases s' with j | m'
  · simp [hPd]
  · simpa using hlr i m'
  · simpa using hrl m j
  · simpa using hrr m m'

end P12Aux

namespace P12Aux

lemma exists_perm_ext {n k : ℕ} (h : k ≤ n) (a : Fin k → Fin n) (ha : Function.Injective a) :
    ∃ p : Equiv.Perm (Fin n), ∀ i : Fin k, p (rankSplitEquiv h (Sum.inl i)) = a i := by
  classical
  let f1 : {x : Fin n // x.val < k} ≃ Fin k :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, i.2⟩
      left_inv := fun x => rfl
      right_inv := fun i => rfl }
  let f : {x : Fin n // x.val < k} ≃ {x : Fin n // x ∈ Set.range a} :=
    f1.trans (Equiv.ofInjective a ha)
  refine ⟨Equiv.extendSubtype f, fun i => ?_⟩
  have hx : (rankSplitEquiv h (Sum.inl i)).val < k := by
    simp [rankSplitEquiv, finSumFinEquiv]
  rw [Equiv.extendSubtype_apply_of_mem f _ hx]
  have : (⟨rankSplitEquiv h (Sum.inl i), hx⟩ : {x : Fin n // x.val < k}) =
      ⟨⟨i.val, by omega⟩, i.2⟩ := by
    apply Subtype.ext
    apply Fin.ext
    simp [rankSplitEquiv, finSumFinEquiv]
  rw [this]
  rfl

end P12Aux

namespace P12Aux

lemma exists_struct {n k : ℕ} (rho : Matrix (Fin n) (Fin n) ℂ) (hpsd : rho.PosSemidef)
    (hrank : rho.rank = k) (h : k ≤ n) :
    ∃ (p : Equiv.Perm (Fin n)) (A : Matrix (Fin k) (Fin (n-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ),
      K.PosDef ∧ permuteMatrix p rho = rankBlockMatrix h K A := by
  classical
  obtain ⟨κ, a, hinj, hspan, hli⟩ := exists_linearIndependent' ℂ (fun c : Fin n => rho.col c)
  haveI : Fintype κ := Fintype.ofInjective a hinj
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_cols, hrank]
  let eq : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let a' : Fin k → Fin n := a ∘ eq.symm
  have ha' : Function.Injective a' := hinj.comp eq.symm.injective
  have hli' : LinearIndependent ℂ (fun i : Fin k => rho.col (a' i)) := hli.comp _ eq.symm.injective
  have hspan' : Submodule.span ℂ (Set.range (fun i : Fin k => rho.col (a' i))) =
      Submodule.span ℂ (Set.range (fun c : Fin n => rho.col c)) := by
    rw [← hspan]
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨eq.symm i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨eq i, by simp [a']⟩
  have hcol : ∀ c : Fin n, ∃ α : Fin k → ℂ, ∑ i, α i • rho.col (a' i) = rho.col c := by
    intro c
    have : rho.col c ∈ Submodule.span ℂ (Set.range (fun i : Fin k => rho.col (a' i))) := by
      rw [hspan']; exact Submodule.subset_span ⟨c, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose α hα using hcol
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin k) (Fin n) ℂ, ∀ i c, C i c = α c i := ⟨fun i c => α c i, fun _ _ => rfl⟩
  have hrC : ∀ r c, rho r c = ∑ i, rho r (a' i) * C i c := by
    intro r c
    have := congrFun (hα c) r
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hC, mul_comm]
  have hid : ∀ i j, C i (a' j) = if i = j then 1 else 0 := by
    intro i j
    have h1 := (Fintype.linearIndependent_iff.mp hli') (fun i => α (a' j) i - if i = j then 1 else 0) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hα]
      simp [Finset.sum_ite_eq'])
    have := h1 i
    rw [hC]
    exact sub_eq_zero.mp this
  set K : Matrix (Fin k) (Fin k) ℂ := rho.submatrix a' a' with hK
  have hH : rho.IsHermitian := hpsd.1
  have hKC1 : rho.submatrix a' id = K * C := by
    ext i c
    simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, hK]
    exact hrC _ _
  have hKC : rho = Cᴴ * K * C := by
    rw [Matrix.mul_assoc, ← hKC1]
    ext r c
    have e1 := hrC c r
    have e2 := congrFun (congrFun hH r) c
    simp only [Matrix.conjTranspose_apply] at e2
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
    rw [← e2, e1, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e3 := congrFun (congrFun hH (a' j)) c
    simp only [Matrix.conjTranspose_apply] at e3
    rw [star_mul, e3]
  have hKpd : K.PosDef := by
    let S : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun c j => if a' j = c then 1 else 0
    have hRS : rho * S = rho.submatrix id a' := by
      ext r j; simp [Matrix.mul_apply, S]
    have hSRS : Sᴴ * (rho * S) = K := by
      rw [hRS]; ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, S, hK]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hpsd.submatrix a').1 ?_
    intro x hx
    have hq : star x ⬝ᵥ K.mulVec x = star (S.mulVec x) ⬝ᵥ rho.mulVec (S.mulVec x) := by
      rw [← hSRS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have hnn : 0 ≤ star x ⬝ᵥ K.mulVec x := by
      rw [hq]; exact hpsd.dotProduct_mulVec_nonneg _
    refine lt_of_le_of_ne hnn (fun h0 => hx ?_)
    have h1 : rho.mulVec (S.mulVec x) = 0 := by
      rw [hq] at h0
      exact (hpsd.dotProduct_mulVec_zero_iff _).mp h0.symm
    rw [Matrix.mulVec_mulVec, hRS] at h1
    have h2 : ∑ j, x j • rho.col (a' j) = 0 := by
      ext r
      have := congrFun h1 r
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact funext fun j => (Fintype.linearIndependent_iff.mp hli' x h2) j
  obtain ⟨p, hp⟩ := exists_perm_ext h a' ha'
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin k) (Fin (n-k)) ℂ, ∀ i m, A i m = C i (p (rankSplitEquiv h (Sum.inr m))) :=
    ⟨fun i m => C i (p (rankSplitEquiv h (Sum.inr m))), fun _ _ => rfl⟩
  refine ⟨p, A, K, hKpd, ?_⟩
  have hR : rankRow h A = C.submatrix id p := by
    ext i j
    obtain ⟨s, rfl⟩ := (rankSplitEquiv h).surjective j
    rcases s with l | m
    · simp [rankRow, hp, hid]
    · simp [rankRow, hA]
  rw [blk_eq, hR]
  unfold permuteMatrix
  conv_lhs => rw [hKC]
  rw [Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  simp

end P12Aux

namespace P12Aux

lemma Phi_smul {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (t : ℂ) :
    Phi p (t • M) = t • Phi p M := by
  ext i j; simp [Phi_apply]

lemma phys_add {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (L1 L2 : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) :
    physicalPerturbation h p A (L1 + c • L2) =
      physicalPerturbation h p A L1 + c • physicalPerturbation h p A L2 := by
  apply Phi_inj p
  rw [Phi_phys, Phi_add, Phi_phys, Phi_phys, blk_add]

lemma phys_smul {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (L : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) :
    physicalPerturbation h p A (c • L) = c • physicalPerturbation h p A L := by
  apply Phi_inj p
  rw [Phi_phys, Phi_smul, Phi_phys, blk_smul]

/-- marginal map -/
noncomputable def margMap {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin d1) (Fin d1) ℂ × Matrix (Fin d2) (Fin d2) ℂ where
  toFun L := (traceRight (physicalPerturbation h p A L), traceLeft (physicalPerturbation h p A L))
  map_add' L1 L2 := by
    have := phys_add h p A L1 L2 1
    rw [one_smul, one_smul] at this
    simp only [this]
    have h1 := traceRight_add (physicalPerturbation h p A L1) (physicalPerturbation h p A L2) 1
    have h2 := traceLeft_add (physicalPerturbation h p A L1) (physicalPerturbation h p A L2) 1
    rw [one_smul, one_smul] at h1 h2
    rw [h1, h2]; rfl
  map_smul' c L := by
    simp only [phys_smul]
    have h1 := traceRight_add 0 (physicalPerturbation h p A L) c
    have h2 := traceLeft_add 0 (physicalPerturbation h p A L) c
    simp only [zero_add] at h1 h2
    have z1 : traceRight (0 : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) = 0 := by ext; simp [traceRight]
    have z2 : traceLeft (0 : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) = 0 := by ext; simp [traceLeft]
    rw [z1, zero_add] at h1
    rw [z2, zero_add] at h2
    simp [h1, h2]

lemma phys_herm {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (L : Matrix (Fin k) (Fin k) ℂ) (hL : L.IsHermitian) :
    (physicalPerturbation h p A L).IsHermitian := by
  have h1 : (Phi p (physicalPerturbation h p A L)).IsHermitian := by
    rw [Phi_phys, blk_eq]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL.eq,
      Matrix.mul_assoc]
  ext a b
  have := congrFun (congrFun h1 (p.symm (finProdFinEquiv a))) (p.symm (finProdFinEquiv b))
  have h2 := congrFun (congrFun h1 (p.symm (finProdFinEquiv b))) (p.symm (finProdFinEquiv a))
  simp only [Phi_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply] at h2
  simp only [Matrix.conjTranspose_apply]
  rw [← h2, star_star]

lemma traceRight_herm {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (hM : M.IsHermitian) :
    (traceRight M).IsHermitian := by
  ext i j
  simp only [traceRight, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun hM (i, a)) (j, a)
  simpa [Matrix.conjTranspose_apply] using this

lemma traceLeft_herm {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (hM : M.IsHermitian) :
    (traceLeft M).IsHermitian := by
  ext i j
  simp only [traceLeft, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun hM (a, i)) (a, j)
  simpa [Matrix.conjTranspose_apply] using this

end P12Aux

namespace P12Aux

lemma herm_split_zero {m : Type*} [Fintype m] (X Y : Matrix m m ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : X + Complex.I • Y = 0) : X = 0 ∧ Y = 0 := by
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq, hY.eq, Matrix.conjTranspose_zero] at h2
  have hs : (star Complex.I) = -Complex.I := by simp
  rw [hs] at h2
  constructor
  · ext i j
    show X i j = 0
    have a1 := congrFun (congrFun h i) j
    have a2 := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, neg_mul] at a1 a2
    linear_combination (a1 + a2) / 2
  · ext i j
    show Y i j = 0
    have a1 := congrFun (congrFun h i) j
    have a2 := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, neg_mul] at a1 a2
    have : Complex.I * Y i j = 0 := by linear_combination (a1 - a2) / 2
    simpa [Complex.I_ne_zero] using this

lemma margMap_inj {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (hinj : NoZeroMarginalPerturbation h p A) :
    Function.Injective (margMap h p A) := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  set L1 : Matrix (Fin k) (Fin k) ℂ := (1/2 : ℂ) • (L + Lᴴ) with hL1
  set L2 : Matrix (Fin k) (Fin k) ℂ := (-Complex.I/2) • (L - Lᴴ) with hL2
  have hL1h : L1.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hL1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    simp
  have hL2h : L2.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hL2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have : star (-Complex.I/2) = Complex.I / 2 := by simp [Complex.conj_I]
    rw [this, ← neg_sub, smul_neg, ← neg_smul]
    congr 1
    ring
  have hLe : L = L1 + Complex.I • L2 := by
    rw [hL1, hL2, smul_smul]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hr : traceRight (physicalPerturbation h p A L) = 0 := congrArg Prod.fst hL
  have hl : traceLeft (physicalPerturbation h p A L) = 0 := congrArg Prod.snd hL
  rw [hLe, phys_add, traceRight_add] at hr
  rw [hLe, phys_add, traceLeft_add] at hl
  obtain ⟨hr1, hr2⟩ := herm_split_zero _ _ (traceRight_herm _ (phys_herm h p A _ hL1h))
    (traceRight_herm _ (phys_herm h p A _ hL2h)) hr
  obtain ⟨hl1, hl2⟩ := herm_split_zero _ _ (traceLeft_herm _ (phys_herm h p A _ hL1h))
    (traceLeft_herm _ (phys_herm h p A _ hL2h)) hl
  have e1 := hinj L1 hL1h hr1 hl1
  have e2 := hinj L2 hL2h hr2 hl2
  rw [hLe, e1, e2]; simp

lemma rank_bound_core {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (hinj : NoZeroMarginalPerturbation h p A) (hk : 0 < k) :
    k * k < d1 * d1 + d2 * d2 := by
  have hT := margMap_inj h p A hinj
  have hd1 : 0 < d1 := by
    rcases Nat.eq_zero_or_pos d1 with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  let f : (Matrix (Fin d1) (Fin d1) ℂ × Matrix (Fin d2) (Fin d2) ℂ) →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin d1) ℂ ℂ).comp (LinearMap.fst ℂ _ _) -
      (Matrix.traceLinearMap (Fin d2) ℂ ℂ).comp (LinearMap.snd ℂ _ _)
  have hf : ∀ L, f (margMap h p A L) = 0 := by
    intro L
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Matrix.traceLinearMap_apply, margMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [trace_traceRight, trace_traceLeft, sub_self]
  let T' := (margMap h p A).codRestrict (LinearMap.ker f) (fun L => hf L)
  have hT' : Function.Injective T' := by
    intro a b hab
    apply hT
    exact congrArg Subtype.val hab
  have h1 := LinearMap.finrank_le_finrank_of_injective hT'
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro htop
    have : f ((1 : Matrix (Fin d1) (Fin d1) ℂ), (0 : Matrix (Fin d2) (Fin d2) ℂ)) = 0 := by
      have : ((1 : Matrix (Fin d1) (Fin d1) ℂ), (0 : Matrix (Fin d2) (Fin d2) ℂ)) ∈ LinearMap.ker f := by
        rw [htop]; trivial
      exact this
    simp [f] at this
    omega
  have h2 := Submodule.finrank_lt hne
  rw [Module.finrank_prod] at h2
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1 h2
  omega

end P12Aux

namespace P12Aux

lemma nec_gen {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2) (hrank : rho.rank = k)
    (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (hK : K.PosDef) (hblock : permuteMatrix p (flatMatrix rho) = rankBlockMatrix h K A)
    (hext : rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2)) :
    NoZeroMarginalPerturbation h p A := by
  intro L hL h1 h2
  obtain ⟨t, ht, hp, hm⟩ := exists_pert K L hK hL
  set Q := physicalPerturbation h p A L with hQ
  have hPhi : Phi p rho = rankBlockMatrix h K A := hblock
  have hPQ : Phi p Q = rankBlockMatrix h L A := Phi_phys _ _ _ _
  have hQtr : Q.trace = 0 := by rw [← trace_traceRight, h1]; simp
  obtain ⟨hmemd, hr, hl⟩ := hmem
  have key : ∀ s : ℝ, (K + (s : ℂ) • L).PosSemidef →
      rho + (s : ℂ) • Q ∈ finiteCouplingSet rho1 rho2 := by
    intro s hs
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← Phi_psd_iff p, Phi_add, hPhi, hPQ, ← blk_add]
      exact blk_psd _ _ hs _
    · rw [Matrix.trace_add, Matrix.trace_smul, hQtr, hmemd.2]; simp
    · rw [traceRight_add, h1, hr]; simp
    · rw [traceLeft_add, h2, hl]; simp
  have hP := key t hp
  have hM := key (-t) (by
    have : K + ((-t : ℝ) : ℂ) • L = K - (t : ℂ) • L := by simp [sub_eq_add_neg]
    rw [this]; exact hm)
  have hseg : rho ∈ openSegment ℝ (rho + (t : ℂ) • Q) (rho + ((-t : ℝ) : ℂ) • Q) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i j
    simp
    ring
  have := (hext.2 hP hM hseg)
  have h0 : (t : ℂ) • Q = 0 := by
    have := add_eq_left.mp this
    exact this
  have h00 : Q = 0 := by
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd (by exact_mod_cast h) ht.ne'
    · exact h
  have : rankBlockMatrix h L A = 0 := by rw [← hPQ, h00]; ext i j; simp [Phi_apply]
  exact blk_eq_zero _ _ _ this


lemma suff_one {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2)
    (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (hK : K.PosDef) (hblock : permuteMatrix p (flatMatrix rho) = rankBlockMatrix h K A)
    (hinjective : NoZeroMarginalPerturbation h p A)
    (sig : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (hsig : sig ∈ finiteCouplingSet rho1 rho2)
    (a : ℝ) (ha : 0 < a) (hle : (rho - (a : ℂ) • sig).PosSemidef) : sig = rho := by
  have hPhi : Phi p rho = rankBlockMatrix h K A := hblock
  have hN' : (Phi p sig).PosSemidef := (Phi_psd_iff p sig).mpr hsig.1.1
  have hle' : (rankBlockMatrix h K A - (a : ℂ) • Phi p sig).PosSemidef := by
    have := (Phi_psd_iff p _).mpr hle
    rwa [Phi_sub, Phi_smul, hPhi] at this
  obtain ⟨P, hPH, hPe⟩ := block_le h K A (Phi p sig) a ha hN' hle'
  have hL : (P - K).IsHermitian := hPH.sub hK.1
  have hQ : physicalPerturbation h p A (P - K) = sig - rho := by
    apply Phi_inj p
    rw [Phi_phys, Phi_sub, hPe, hPhi, blk_sub]
  have h1 : traceRight (physicalPerturbation h p A (P - K)) = 0 := by
    rw [hQ, traceRight_sub, hsig.2.1, hmem.2.1, sub_self]
  have h2 : traceLeft (physicalPerturbation h p A (P - K)) = 0 := by
    rw [hQ, traceLeft_sub, hsig.2.2, hmem.2.2, sub_self]
  have h0 := hinjective _ hL h1 h2
  have : P = K := sub_eq_zero.mp h0
  subst this
  apply Phi_inj p
  rw [hPe, hPhi]



lemma ext_iff_noZero {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2) (hrank : rho.rank = k)
    (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ)
    (hK : K.PosDef) (hblock : permuteMatrix p (flatMatrix rho) = rankBlockMatrix h K A) :
    rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2) ↔ NoZeroMarginalPerturbation h p A := by
  constructor
  · intro hext
    exact nec_gen rho1 rho2 hm1 hm2 rho hmem hrank h p A K hK hblock hext
  · intro hinj
    refine ⟨hmem, ?_⟩
    intro x1 hx1 x2 hx2 hseg
    obtain ⟨a, b, ha, hb, hab, hrho⟩ := hseg
    refine suff_one rho1 rho2 rho hmem h p A K hK hblock hinj x1 hx1 a ha ?_
    have : rho - (a : ℂ) • x1 = (b : ℂ) • x2 := by
      rw [← hrho]
      ext i j
      simp [Complex.real_smul]
    rw [this]
    exact hx2.1.1.smul (by exact_mod_cast hb.le)

end P12Aux

namespace P12Aux

lemma trace_kron_right {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (X : Matrix (Fin d1) (Fin d1) ℂ) :
    (M * Matrix.kronecker X (1 : Matrix (Fin d2) (Fin d2) ℂ)).trace = (traceRight M * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker, Matrix.kroneckerMap_apply, traceRight, Matrix.of_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

lemma trace_kron_left {d1 d2 : ℕ} (M : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (X : Matrix (Fin d2) (Fin d2) ℂ) :
    (M * Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X).trace = (traceLeft M * X).trace := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker, Matrix.kroneckerMap_apply, traceLeft, Matrix.of_apply, Matrix.one_apply,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  have key : ∀ x : Fin d1, (∑ x1 : Fin d2, ∑ x2 : Fin d1, ∑ x3 : Fin d2,
      if x = x2 then X x1 x3 * M (x2, x3) (x, x1) else 0) =
      ∑ x1 : Fin d2, ∑ x3 : Fin d2, X x1 x3 * M (x, x3) (x, x1) := by
    intro x
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x3 _ => by simp
  rw [Finset.sum_congr rfl fun x _ => key x]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x1]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma Phi_trace_mul {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2)))
    (M N : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) :
    (Phi p M * Phi p N).trace = (M * N).trace := by
  have e : ∀ Z : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ, Phi p Z =
      Z.submatrix (p.trans finProdFinEquiv.symm) (p.trans finProdFinEquiv.symm) := fun Z => rfl
  rw [e, e, Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (p.trans finProdFinEquiv.symm).sum_comp (fun j => (M * N) j j)

end P12Aux

namespace P12Aux

/-- compressed operator -/
noncomputable def Tm {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (X1 : Matrix (Fin d1) (Fin d1) ℂ)
    (X2 : Matrix (Fin d2) (Fin d2) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  rankRow h A * Phi p (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2) * (rankRow h A)ᴴ

lemma Tm_pairing {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (X1 : Matrix (Fin d1) (Fin d1) ℂ)
    (X2 : Matrix (Fin d2) (Fin d2) ℂ) (L : Matrix (Fin k) (Fin k) ℂ) :
    (L * Tm h p A X1 X2).trace =
      (traceRight (physicalPerturbation h p A L) * X1).trace +
      (traceLeft (physicalPerturbation h p A L) * X2).trace := by
  unfold Tm
  have e1 : (L * (rankRow h A * Phi p (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2) * (rankRow h A)ᴴ)).trace =
      ((rankRow h A)ᴴ * L * rankRow h A * Phi p (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2)).trace := by
    generalize rankRow h A = R
    generalize Phi p (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2) = Z
    have : Rᴴ * L * R * Z = Rᴴ * (L * R * Z) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm Rᴴ]
    simp only [Matrix.mul_assoc]
  rw [e1, ← blk_eq, ← Phi_phys h p A L, Phi_trace_mul, Matrix.mul_add, Matrix.trace_add,
    trace_kron_right, trace_kron_left]

end P12Aux

namespace P12Aux

lemma herm_trace_sq {m : Type*} [Fintype m] (Z : Matrix m m ℂ) (hZ : Z.IsHermitian)
    (h0 : (Z * Z).trace.re = 0) : Z = 0 := by
  have h1 : Z * Z = Zᴴ * Z := by rw [hZ.eq]
  have h2 := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [← h1] at h2
  have h3 : (Z * Z).trace = 0 := by
    apply Complex.ext
    · simpa using h0
    · simpa using (Complex.nonneg_iff.mp h2).2.symm
  rw [h1] at h3
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h3

lemma Phi_zero {d1 d2 : ℕ} (p : Equiv.Perm (Fin (d1*d2))) :
    Phi p (0 : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) = 0 := by
  ext i j; simp [Phi_apply]

lemma Tm_lin {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (X1 X1' : Matrix (Fin d1) (Fin d1) ℂ)
    (X2 X2' : Matrix (Fin d2) (Fin d2) ℂ) (c : ℂ) :
    Tm h p A (X1 + c • X1') (X2 + c • X2') = Tm h p A X1 X2 + c • Tm h p A X1' X2' := by
  unfold Tm
  have : Matrix.kronecker (X1 + c • X1') (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) (X2 + c • X2') =
      (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
        Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2) +
      c • (Matrix.kronecker X1' (1 : Matrix (Fin d2) (Fin d2) ℂ) +
        Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2') := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [this, Phi_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma Tm_zero {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) : Tm h p A 0 0 = 0 := by
  unfold Tm
  have : Matrix.kronecker (0 : Matrix (Fin d1) (Fin d1) ℂ) (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) (0 : Matrix (Fin d2) (Fin d2) ℂ) = 0 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [this, Phi_zero]; simp

lemma Tm_herm {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (X1 : Matrix (Fin d1) (Fin d1) ℂ)
    (X2 : Matrix (Fin d2) (Fin d2) ℂ) (h1 : X1.IsHermitian) (h2 : X2.IsHermitian) :
    (Tm h p A X1 X2).IsHermitian := by
  unfold Tm
  have hY : (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2).IsHermitian := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    have e1 := congrFun (congrFun h1 a) a'
    have e2 := congrFun (congrFun h2 b) b'
    simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply] at e1 e2
    simp only [Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.add_apply,
      Matrix.one_apply, star_add, star_mul']
    rw [e1, e2]
    have c1 : star (if b' = b then (1:ℂ) else 0) = if b = b' then 1 else 0 := by
      by_cases hb : b = b'
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    have c2 : star (if a' = a then (1:ℂ) else 0) = if a = a' then 1 else 0 := by
      by_cases hb : a = a'
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    rw [c1, c2]
  have hZ : (Phi p (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2)).IsHermitian := by
    rw [Phi_apply]; exact hY.submatrix _
  generalize Phi p (Matrix.kronecker X1 (1 : Matrix (Fin d2) (Fin d2) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d1) (Fin d1) ℂ) X2) = Z at hZ ⊢
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ.eq,
    Matrix.mul_assoc]

end P12Aux

namespace P12Aux

def hermSub (m : Type*) [Fintype m] : Submodule ℝ (Matrix m m ℂ) where
  carrier := {M | M.IsHermitian}
  add_mem' := fun ha hb => Matrix.IsHermitian.add ha hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' := fun c M hM => by
    unfold Matrix.IsHermitian at *
    simp only [Set.mem_setOf_eq] at hM ⊢
    rw [Matrix.conjTranspose_smul, hM, star_trivial]

lemma mem_hermSub {m : Type*} [Fintype m] (M : Matrix m m ℂ) : M ∈ hermSub m ↔ M.IsHermitian := Iff.rfl

noncomputable def Tlin {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) :
    (Matrix (Fin d1) (Fin d1) ℂ × Matrix (Fin d2) (Fin d2) ℂ) →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun x := Tm h p A x.1 x.2
  map_add' x y := by
    have := Tm_lin h p A x.1 y.1 x.2 y.2 1
    simpa using this
  map_smul' c x := by
    have := Tm_lin h p A 0 x.1 0 x.2 c
    rw [Tm_zero] at this
    simpa using this

lemma herm_subset_compressed {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (hinj : NoZeroMarginalPerturbation h p A)
    (L0 : Matrix (Fin k) (Fin k) ℂ) (hL0 : L0.IsHermitian) : L0 ∈ compressedLocalSpace h p A := by
  by_contra hnot
  let S : Submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
    Submodule.map ((Tlin h p A).restrictScalars ℝ)
      (Submodule.prod (hermSub (Fin d1)) (hermSub (Fin d2)))
  have hSmem : ∀ M, M ∈ S ↔ ∃ X1 X2, X1.IsHermitian ∧ X2.IsHermitian ∧ M = Tm h p A X1 X2 := by
    intro M
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2, hx.1, hx.2, rfl⟩
    · rintro ⟨X1, X2, h1, h2, rfl⟩
      exact ⟨(X1, X2), ⟨h1, h2⟩, rfl⟩
  have hSle : S ≤ hermSub (Fin k) := by
    intro M hM
    obtain ⟨X1, X2, h1, h2, rfl⟩ := (hSmem M).mp hM
    exact Tm_herm h p A X1 X2 h1 h2
  have hSlt : S < hermSub (Fin k) := by
    refine lt_of_le_of_ne hSle (fun heq => ?_)
    have : L0 ∈ S := by rw [heq]; exact hL0
    obtain ⟨X1, X2, h1, h2, he⟩ := (hSmem L0).mp this
    exact hnot ⟨X1, X2, h1, h2, he⟩
  have hfin : Module.finrank ℝ S < Module.finrank ℝ (hermSub (Fin k)) :=
    Submodule.finrank_lt_finrank_of_lt hSlt
  let ψ : hermSub (Fin k) →ₗ[ℝ] Module.Dual ℝ S :=
    LinearMap.mk₂ ℝ (fun (v : hermSub (Fin k)) (s : S) => ((v.1 * s.1).trace).re)
      (fun v1 v2 s => by simp [Matrix.add_mul, Matrix.trace_add])
      (fun c v s => by simp [Matrix.smul_mul, Matrix.trace_smul])
      (fun v s1 s2 => by simp [Matrix.mul_add, Matrix.trace_add])
      (fun c v s => by simp [Matrix.mul_smul, Matrix.trace_smul])
  have hnotinj : ¬ Function.Injective ψ := fun hi => by
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Subspace.dual_finrank_eq] at this
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push_neg at hnotinj
  obtain ⟨v, hv0, hvne⟩ := hnotinj
  have key : ∀ s ∈ S, ((v.1 * s).trace).re = 0 := by
    intro s hs
    have := congrArg (fun f : Module.Dual ℝ S => f ⟨s, hs⟩) hv0
    simpa [ψ] using this
  have hL : v.1.IsHermitian := v.2
  set Q := physicalPerturbation h p A v.1 with hQ
  have hZ1 := traceRight_herm Q (phys_herm h p A _ hL)
  have hZ2 := traceLeft_herm Q (phys_herm h p A _ hL)
  have e1 : traceRight Q = 0 := by
    apply herm_trace_sq _ hZ1
    have := key (Tm h p A (traceRight Q) 0) ((hSmem _).mpr ⟨_, 0, hZ1, Matrix.isHermitian_zero, rfl⟩)
    rw [Tm_pairing] at this
    simpa using this
  have e2 : traceLeft Q = 0 := by
    apply herm_trace_sq _ hZ2
    have := key (Tm h p A 0 (traceLeft Q)) ((hSmem _).mpr ⟨0, _, Matrix.isHermitian_zero, hZ2, rfl⟩)
    rw [Tm_pairing] at this
    simpa using this
  have := hinj v.1 hL e1 e2
  exact hvne (Subtype.ext this)

lemma dual_iff {d1 d2 k : ℕ} (h : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
    (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) :
    NoZeroMarginalPerturbation h p A ↔ compressedLocalSpace h p A = {L | L.IsHermitian} := by
  constructor
  · intro hinj
    ext L
    constructor
    · rintro ⟨X1, X2, h1, h2, rfl⟩
      exact Tm_herm h p A X1 X2 h1 h2
    · exact herm_subset_compressed h p A hinj L
  · intro hS L hL h1 h2
    have hmem : L ∈ compressedLocalSpace h p A := by rw [hS]; exact hL
    obtain ⟨X1, X2, hX1, hX2, he⟩ := hmem
    have hpair := Tm_pairing h p A X1 X2 L
    have : Tm h p A X1 X2 = L := he.symm
    rw [this, h1, h2] at hpair
    simp only [Matrix.zero_mul, Matrix.trace_zero, add_zero] at hpair
    exact herm_trace_sq L hL (by rw [hpair]; simp)

end P12Aux

namespace P12Aux

lemma rank_bound_general {d1 d2 : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hext : rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2)) :
    (rho.rank : ℝ) ≤ Real.sqrt ((d1 : ℝ)^2 + (d2 : ℝ)^2 - 1) := by
  have hmem := hext.1
  by_cases hk0 : rho.rank = 0
  · rw [hk0]; simp
  have hle : rho.rank ≤ d1 * d2 := by
    have := Matrix.rank_le_card_height rho
    simpa using this
  have hpsd : (flatMatrix rho).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv finProdFinEquiv.symm).mpr hmem.1.1
  have hrk : (flatMatrix rho).rank = rho.rank := by
    unfold flatMatrix
    exact Matrix.rank_submatrix rho finProdFinEquiv.symm finProdFinEquiv.symm
  obtain ⟨p, A, K, hK, hb⟩ := exists_struct (flatMatrix rho) hpsd hrk hle
  have hinj := (ext_iff_noZero rho1 rho2 hm1 hm2 rho hmem rfl hle p A K hK hb).mp hext
  have hcore := rank_bound_core hle p A hinj (Nat.pos_of_ne_zero hk0)
  apply Real.le_sqrt_of_sq_le
  have : ((rho.rank * rho.rank : ℕ) : ℝ) + 1 ≤ ((d1 * d1 + d2 * d2 : ℕ) : ℝ) := by exact_mod_cast hcore
  push_cast at this
  nlinarith

end P12Aux


open P12Aux

theorem solution {d1 d2 k : ℕ}
    (rho1 : Matrix (Fin d1) (Fin d1) ℂ) (rho2 : Matrix (Fin d2) (Fin d2) ℂ)
    (hm1 : IsDensityMatrix rho1) (hm2 : IsDensityMatrix rho2)
    (rho : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ)
    (hmem : rho ∈ finiteCouplingSet rho1 rho2) (hrank : rho.rank = k) :
    (rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2) →
      (k : ℝ) ≤ Real.sqrt ((d1 : ℝ)^2 + (d2 : ℝ)^2 - 1)) ∧
    ∀ (hkn : k ≤ d1*d2) (p : Equiv.Perm (Fin (d1*d2)))
      (A : Matrix (Fin k) (Fin (d1*d2-k)) ℂ) (K : Matrix (Fin k) (Fin k) ℂ),
      K.PosDef → permuteMatrix p (flatMatrix rho) = rankBlockMatrix hkn K A →
      (rho ∈ Set.extremePoints ℝ (finiteCouplingSet rho1 rho2) ↔
        compressedLocalSpace hkn p A = {L | L.IsHermitian}) := by
  refine ⟨fun hext => ?_, ?_⟩
  · have := rank_bound_general rho1 rho2 hm1 hm2 rho hext
    rwa [hrank] at this
  · intro hkn p A K hK hb
    rw [ext_iff_noZero rho1 rho2 hm1 hm2 rho hmem hrank hkn p A K hK hb]
    exact dual_iff hkn p A
