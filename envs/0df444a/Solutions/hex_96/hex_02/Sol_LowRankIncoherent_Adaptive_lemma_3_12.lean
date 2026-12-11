-- Prove2me | solution 1 for LowRankIncoherent.Adaptive.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:51:56.423242+00:00
-- url     : https://prove2.me/submissions/6727e193-a38f-446b-b8ac-dfd91a28240e

import Definitions.hex_07.hex_5a.Def_LowRankIncoherent_Adaptive_Algorithm

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator
noncomputable section
open LowRankIncoherent.Adaptive

private lemma perturbation_psd {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (t : ℝ) (h : ‖A‖ ≤ t) :
    (Matrix.diagonal (fun _ : n => (t : ℂ)) - A).PosSemidef := by
  have hle := (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).le_algebraMap_norm_self
  have hscalar : algebraMap ℝ (Matrix n n ℂ) ‖A‖ ≤ algebraMap ℝ (Matrix n n ℂ) t :=
    algebraMap_mono (Matrix n n ℂ) h
  have heq : algebraMap ℝ (Matrix n n ℂ) t = Matrix.diagonal (fun _ : n => (t : ℂ)) := by
    ext i j
    rw [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    rfl
  rw [← heq, ← Matrix.le_iff]
  exact hle.trans hscalar

-- The compression of B to coordinates with eigenvalue above θ is positive definite.
private lemma large_eigenvalues_card {d : ℕ} (B : Input d) (hB : B.PosSemidef)
    (eig : Fin d → ℝ) (θ : ℝ)
    (herr : ‖Matrix.diagonal (fun i => (eig i : ℂ)) - B‖ ≤ θ) :
    (Finset.univ.filter fun i => θ < eig i).card ≤ B.rank := by
  let K := Finset.univ.filter fun i => θ < eig i
  let C : Matrix K K ℂ := B.submatrix Subtype.val Subtype.val
  let F : Matrix K K ℂ := Matrix.diagonal fun i => ((eig i - θ : ℝ) : ℂ)
  have hF : F.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    have hi : θ < eig i := (Finset.mem_filter.mp i.property).2
    simpa using sub_pos.mpr hi
  have hE : (Matrix.diagonal (fun i => (eig i : ℂ)) - B).IsHermitian :=
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp)).sub hB.isHermitian
  have hCF : (C - F).PosSemidef := by
    have hp := (perturbation_psd _ hE θ herr).submatrix (Subtype.val : K → Fin d)
    convert hp using 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, F, Matrix.submatrix, Complex.ofReal_sub]
      ring
    · have hval : (i : Fin d) ≠ (j : Fin d) := fun h => hij (Subtype.ext h)
      simp [C, F, Matrix.submatrix, Matrix.diagonal_apply_ne, hij, hval]
  have hC : C.PosDef := by
    simpa using hF.posSemidef_add hCF
  calc
    K.card = Fintype.card K := (Fintype.card_coe K).symm
    _ = C.rank := (Matrix.rank_of_isUnit C hC.isUnit).symm
    _ ≤ B.rank := Matrix.rank_submatrix_le _ _ _

theorem solution {d r : ℕ} (_hd : 0 < d) (X Xhat S : Input d) (θ : ℝ)
    (hX : X.PosSemidef) (hrank : X.rank ≤ r) (_hhat : Xhat.IsHermitian)
    (herr : opNorm (Xhat-X) ≤ θ) (hS : IsTruncation r Xhat S) :
    S.PosSemidef ∧ S.rank ≤ r ∧ opNorm (S-X) ≤ 2*θ := by
  classical
  obtain ⟨U, eig, J, hdiag, hcard, hpos, horder, htrunc⟩ := hS
  let V : Input d := U
  let D : Input d := Matrix.diagonal fun i => (eig i : ℂ)
  let T : Input d := Matrix.diagonal fun i => if i ∈ J then (eig i : ℂ) else 0
  let B : Input d := Vᴴ * X * V
  change Xhat = V * D * Vᴴ at hdiag
  change S = V * T * Vᴴ at htrunc
  have hVstar : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  have hnorm (A : Input d) : ‖V * A * Vᴴ‖ = ‖A‖ := by
    change ‖(U : Input d) * A * ((↑(star U)) : Input d)‖ = ‖A‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hXeq : X = V * B * Vᴴ := by
    calc
      X = (V * Vᴴ) * X * (V * Vᴴ) := by rw [hVstar, one_mul, mul_one]
      _ = V * B * Vᴴ := by simp only [B, mul_assoc]
  have hB : B.PosSemidef := hX.conjTranspose_mul_mul_same V
  have hB_rank : B.rank ≤ r :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hrank)
  change ‖Xhat - X‖ ≤ θ at herr
  have hE : ‖D - B‖ ≤ θ := by
    calc
      ‖D - B‖ = ‖V * (D - B) * Vᴴ‖ := (hnorm _).symm
      _ = ‖Xhat - X‖ := by rw [mul_sub, sub_mul, ← hdiag, ← hXeq]
      _ ≤ θ := herr
  have hθ : 0 ≤ θ := (norm_nonneg _).trans hE
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp)
  have hlower : ∀ i, -θ ≤ eig i := by
    have hp := perturbation_psd (B - D) (hB.isHermitian.sub hD) θ
      (by simpa only [norm_sub_rev] using hE)
    have hdiag_psd : (Matrix.diagonal (fun _ : Fin d => (θ : ℂ)) + D).PosSemidef := by
      convert hp.add hB using 1
      abel
    intro i
    have hi := hdiag_psd.diag_nonneg (i := i)
    have hsum : 0 ≤ θ + eig i := by simpa [D, ← Complex.ofReal_add] using hi
    linarith
  -- A discarded eigenvalue above θ would force all r retained ones above θ as well.
  have hupper : ∀ i ∉ J, eig i ≤ θ := by
    intro i hi
    by_contra! hlarge
    let K := Finset.univ.filter fun j => θ < eig j
    let P := Finset.univ.filter fun j => 0 < eig j
    have hJP : J ⊆ P := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos j hj⟩
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.trans_lt hlarge⟩
    have hltP : J.card < P.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hJP, fun heq => hi (heq.symm ▸ hiP)⟩)
    have hJr : J.card = r := by
      change J.card = min r P.card at hcard
      omega
    have hins : insert i J ⊆ K := by
      intro j hj
      obtain rfl | hj := Finset.mem_insert.mp hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlarge⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlarge.trans_le (horder j hj i hi)⟩
    have hk : K.card ≤ r := (large_eigenvalues_card B hB eig θ hE).trans hB_rank
    have h := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hi, hJr] at h
    omega
  have hT : T.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ J
    · simpa [hi] using (hpos i hi).le
    · simp [hi]
  have hrT : T.rank ≤ r := by
    refine (Matrix.rank_le_card_of_support_subset T J ?_).trans (hcard.trans_le (min_le_left _ _))
    intro i hi
    by_contra hn
    have hnJ : i ∉ J := hn
    apply hi
    ext j
    simp [T, Matrix.row, Matrix.diagonal_apply, hnJ]
  refine ⟨?_, ?_, ?_⟩
  · rw [htrunc]
    exact hT.mul_mul_conjTranspose_same V
  · rw [htrunc]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hrT)
  · change ‖S - X‖ ≤ 2 * θ
    have hdiff : ‖T - D‖ ≤ θ := by
      have heq : T - D = Matrix.diagonal fun i => if i ∈ J then 0 else -(eig i : ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst j
          by_cases hi : i ∈ J <;> simp [T, D, hi]
        · simp [T, D, Matrix.diagonal_apply_ne, hij]
      rw [heq, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg hθ).mpr
      intro i
      by_cases hi : i ∈ J
      · simpa [hi] using hθ
      · simpa [hi, Real.norm_eq_abs] using abs_le.mpr ⟨hlower i, hupper i hi⟩
    have hSD : ‖S - Xhat‖ ≤ θ := by
      rw [htrunc, hdiag, ← sub_mul, ← mul_sub]
      exact (hnorm (T - D)).trans_le hdiff
    have hsum : S - X = (S - Xhat) + (Xhat - X) := by abel
    rw [hsum]
    exact (norm_add_le _ _).trans (by linarith)
