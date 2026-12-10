-- Prove2me | solution 1 for FuchsThesis.Fidelity.attaining_basis
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:35:23.920782+00:00
-- url     : https://prove2.me/submissions/84205b0c-bd01-4524-b914-f9a95b05c07a

import Mathlib.Analysis.Matrix.Order
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_1b.hex_53.Def_FuchsVdGraaf_outcomeDist
import Definitions.hex_cd.hex_1e.Def_FuchsVdGraaf_bhattacharyya
open Matrix Unitary
open scoped MatrixOrder ComplexOrder
open WildeQIT FuchsVdGraaf

/-- Invert each nonzero eigenvalue of the Hermitian matrix and leave zero eigenvalues at zero. -/
private theorem transport_pinv {n : Type} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS : S.IsHermitian) :
    ∃ C : Matrix n n ℂ, C.IsHermitian ∧ S * C = C * S ∧ S * C * S = S ∧ C * S * C = C := by
  classical
  let d : n → ℂ := RCLike.ofReal ∘ hS.eigenvalues
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) hS.eigenvectorUnitary
  let D := diagonal d
  let I := diagonal fun i => (d i)⁻¹
  have hdiag : S = φ D := hS.spectral_theorem
  have hI : IsSelfAdjoint I := by
    apply isHermitian_diagonal_of_self_adjoint
    funext i
    simp [d, Function.comp_def]
  have hcomm : D * I = I * D := (commute_diagonal _ _).eq
  have h1 : D * I * D = D := by
    simp [D, I, diagonal_mul_diagonal]
  have h2 : I * D * I = I := by
    simp [D, I, diagonal_mul_diagonal]
    intro i
    by_cases hi : d i = 0 <;> simp [hi]
  refine ⟨φ I, ?_, ?_, ?_, ?_⟩
  · exact hI.map φ
  · rw [hdiag, ← map_mul, ← map_mul, hcomm]
  · rw [hdiag, ← map_mul, ← map_mul, h1]
  · rw [hdiag, ← map_mul, ← map_mul, h2]

/-- Compress to the support of B to construct the positive matrix M and its trace identity. -/
private theorem fuchs_transport {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (pinv : ∀ S : Matrix n n ℂ, S.IsHermitian →
      ∃ C : Matrix n n ℂ, C.IsHermitian ∧ S * C = C * S ∧ S * C * S = S ∧ C * S * C = C) :
    ∃ P M : Matrix n n ℂ, P.IsHermitian ∧ P * P = P ∧ M.PosSemidef ∧
      P * M = M ∧ M * P = M ∧ M * B * M = P * A * P ∧
      (M * B).trace = (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace ∧
      (∀ v : n → ℂ, P *ᵥ v = 0 → B *ᵥ v = 0) ∧
      (∀ v : n → ℂ, P *ᵥ v = v → v ∈ LinearMap.range B.mulVecLin) := by
  classical
  let S := CFC.sqrt B
  have hSh : S.IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSAS : (S * A * S).PosSemidef := by
    simpa only [hSh.eq] using hA.conjTranspose_mul_mul_same S
  let T := CFC.sqrt (S * A * S)
  have hT : T.PosSemidef := (CFC.sqrt_nonneg (S * A * S)).posSemidef
  have hTT : T * T = S * A * S := CFC.sqrt_mul_sqrt_self _ hSAS.nonneg
  obtain ⟨C, hCh, hSC, hSCS, hCSC⟩ := pinv S hSh
  let P := S * C
  have hPh : P.IsHermitian := by
    change (S * C)ᴴ = S * C
    rw [conjTranspose_mul, hCh.eq, hSh.eq, hSC]
  have hPS : P * S = S := hSCS
  have hSP : S * P = S := by
    calc S * P = S * (C * S) := congrArg (S * ·) hSC
         _ = S := by rw [← mul_assoc, hSCS]
  have hCP : C * P = C := by simpa only [P, mul_assoc] using hCSC
  have hPC : P * C = C := by simpa only [P, hSC] using hCSC
  have hPP : P * P = P := by
    change P * (S * C) = S * C
    rw [← mul_assoc, hPS]
  have hTsub : T * (1 - P) = 0 := by
    apply (conjTranspose_mul_self_mul_eq_zero T (1 - P)).mp
    rw [hT.isHermitian.eq, hTT, mul_assoc (S * A), mul_sub, mul_one, hSP, sub_self, mul_zero]
  have hTP : T * P = T := by
    rw [mul_sub, mul_one, sub_eq_zero] at hTsub
    exact hTsub.symm
  have hPT : P * T = T := by
    simpa only [conjTranspose_mul, hT.isHermitian.eq, hPh.eq] using congrArg conjTranspose hTP
  let M := C * T * C
  have hM : M.PosSemidef := by
    simpa only [M, hCh.eq] using hT.conjTranspose_mul_mul_same C
  have hPM : P * M = M := by
    change P * (C * T * C) = C * T * C
    rw [← mul_assoc, ← mul_assoc, hPC]
  have hMP : M * P = M := by
    change C * T * C * P = C * T * C
    rw [mul_assoc (C * T), hCP]
  have hMS : M * S = C * T := by
    change C * T * C * S = C * T
    rw [mul_assoc (C * T), ← hSC, ← show P = S * C from rfl, mul_assoc, hTP]
  have hSM : S * M = T * C := by
    simpa only [conjTranspose_mul, hSh.eq, hM.isHermitian.eq, hCh.eq, hT.isHermitian.eq]
      using congrArg conjTranspose hMS
  refine ⟨P, M, hPh, hPP, hM, hPM, hMP, ?_, ?_, ?_, ?_⟩
  · calc
      M * B * M = (M * S) * (S * M) := by rw [← hSS]; simp only [mul_assoc]
      _ = C * (T * T) * C := by rw [hMS, hSM]; simp only [mul_assoc]
      _ = (C * S) * A * (S * C) := by rw [hTT]; simp only [mul_assoc]
      _ = P * A * P := by rw [← hSC]
  · calc
      (M * B).trace = (M * S * S).trace := by rw [mul_assoc M S S, hSS]
      _ = (S * (M * S)).trace := by rw [trace_mul_comm (M * S) S]
      _ = T.trace := by rw [hMS, ← mul_assoc, ← show P = S * C from rfl, hPT]
  · intro v hv
    have hBP : B * P = B := by rw [← hSS, mul_assoc, hSP]
    calc
      B *ᵥ v = (B * P) *ᵥ v := by rw [hBP]
      _ = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
  · intro v hv
    refine ⟨(C * C) *ᵥ v, ?_⟩
    have hBCC : B * (C * C) = P := by
      calc B * (C * C) = S * ((S * C) * C) := by rw [← hSS]; simp only [mul_assoc]
           _ = P := by change S * (P * C) = P; rw [hPC]
    rw [mulVecLin_apply, mulVec_mulVec, hBCC, hv]

/-- Diagonalizing M + P gives an eigenbasis of M adapted to the kernel and range of P. -/
private theorem adapted_eigenbasis {n : Type} [Fintype n] [DecidableEq n]
    (M P : Matrix n n ℂ) (hM : M.PosSemidef) (hP : P.IsHermitian)
    (hPP : P * P = P) (hPM : P * M = M) (hMP : M * P = M) :
    ∃ (U : Matrix n n ℂ) (_ : U ∈ unitaryGroup n ℂ) (μ : n → ℝ), ∀ i,
      0 ≤ μ i ∧ M *ᵥ U.col i = (μ i : ℂ) • U.col i ∧
        (P *ᵥ U.col i = 0 ∨ P *ᵥ U.col i = U.col i) := by
  classical
  let hA := hM.isHermitian.add hP
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hcol (i : n) : ∃ c : ℝ, 0 ≤ c ∧ M *ᵥ U.col i = (c : ℂ) • U.col i ∧
      (P *ᵥ U.col i = 0 ∨ P *ᵥ U.col i = U.col i) := by
    let v := U.col i
    let t := hA.eigenvalues i
    have hv : (M + P) *ᵥ v = (t : ℂ) • v := by
      dsimp only [v, U]
      rw [hA.eigenvectorUnitary_col_eq]
      exact (hA.mulVec_eigenvectorBasis i).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) t _)
    have hsum : M *ᵥ v + P *ᵥ v = (t : ℂ) • v := by simpa [add_mulVec] using hv
    by_cases ht : t = 0
    · have hz : M *ᵥ v + P *ᵥ v = 0 := by simpa [ht] using hsum
      have hPv : P *ᵥ v = 0 := by
        by_contra hne
        have hp := (Matrix.PosDef.posSemidef_add hM Matrix.PosDef.one).dotProduct_mulVec_pos hne
        rw [add_mulVec, one_mulVec, mulVec_mulVec, hMP, hz, dotProduct_zero] at hp
        exact lt_irrefl _ hp
      refine ⟨0, le_rfl, ?_, Or.inl hPv⟩
      simpa [hPv] using hz
    · have hPA : P * (M + P) = M + P := by rw [mul_add, hPM, hPP]
      have hPv : P *ᵥ v = v := by
        have hpv := congrArg (fun w => P *ᵥ w) hv
        change P *ᵥ ((M + P) *ᵥ v) = P *ᵥ ((t : ℂ) • v) at hpv
        rw [mulVec_mulVec, hPA, hv, mulVec_smul] at hpv
        exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr ht)) hpv.symm
      have hMv : M *ᵥ v = ((t - 1 : ℝ) : ℂ) • v := by
        rw [hPv] at hsum
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        exact eq_sub_of_add_eq hsum
      have hunit : star v ⬝ᵥ v = 1 := by
        dsimp only [v, U]
        rw [hA.eigenvectorUnitary_col_eq, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
        simp [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i]
      have hnonneg := hM.re_dotProduct_nonneg v
      rw [hMv, dotProduct_smul, hunit, smul_eq_mul, mul_one] at hnonneg
      exact ⟨t - 1, hnonneg, hMv, Or.inr hPv⟩
  choose μ hμ using hcol
  exact ⟨U, hA.eigenvectorUnitary.property, μ, hμ⟩

/-- The columns of a unitary give a projective measurement indexed by Fin (card n). -/
private theorem unitary_projectors {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) :
    let e := fun i => U.col ((Fintype.equivFin n).symm i)
    (∀ a b, star (e a) ⬝ᵥ e b = if a = b then 1 else 0) ∧
    IsPOVM (fun i => vecMulVec (e i) (star (e i))) := by
  classical
  dsimp only
  let f := (Fintype.equivFin n).symm
  have hleft : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hright : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  refine ⟨?_, fun i => posSemidef_vecMulVec_self_star _, ?_⟩
  · intro a b
    have h := congrFun (congrFun hleft (f a)) (f b)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.col, dotProduct, f] using h
  · ext i j
    have h := congrFun (congrFun hright i) j
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.col_apply]
    calc
      _ = ∑ k : n, U i k * star (U j k) :=
        f.sum_comp (fun k : n => U i k * star (U j k))
      _ = _ := by simpa [Matrix.mul_apply] using h

/-- Compute each measurement contribution in the adapted basis, then use completeness to sum. -/
private theorem overlap_of_compression {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (A B M P : Matrix n n ℂ) (e : Fin m → n → ℂ) (l : Fin m → ℝ)
    (hB : B.PosSemidef) (hM : M.PosSemidef) (hP : P.IsHermitian)
    (hcomp : M * B * M = P * A * P)
    (htrace : (M * B).trace = (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace)
    (hpovm : IsPOVM (fun i => vecMulVec (e i) (star (e i))))
    (hl : ∀ i, 0 ≤ l i) (heig : ∀ i, M *ᵥ e i = (l i : ℂ) • e i)
    (hsplit : ∀ i, P *ᵥ e i = 0 ∨ P *ᵥ e i = e i)
    (hker : ∀ v, P *ᵥ v = 0 → B *ᵥ v = 0) :
    bhattacharyya (outcomeDist A (fun i => vecMulVec (e i) (star (e i))))
      (outcomeDist B (fun i => vecMulVec (e i) (star (e i)))) =
      (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace.re := by
  classical
  let E := fun i => vecMulVec (e i) (star (e i))
  have eval (X : Matrix n n ℂ) (i : Fin m) :
      (X * E i).trace = star (e i) ⬝ᵥ (X *ᵥ e i) := by
    dsimp only [E]
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have selfadj (X : Matrix n n ℂ) (hX : X.IsHermitian) (x y : n → ℂ) :
      star x ⬝ᵥ (X *ᵥ y) = star (X *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, star_mulVec, hX.eq]
  have eig_left (i : Fin m) (v : n → ℂ) :
      star (e i) ⬝ᵥ (M *ᵥ v) = (l i : ℂ) * (star (e i) ⬝ᵥ v) := by
    rw [selfadj M hM.isHermitian, heig, star_smul, smul_dotProduct]
    simp
  have one_outcome (i : Fin m) :
      Real.sqrt ((A * E i).trace.re * (B * E i).trace.re) =
      (M * B * E i).trace.re := by
    rw [eval A, eval B, eval (M * B), ← mulVec_mulVec, eig_left]
    rcases hsplit i with hp | hp
    · simp [hker _ hp]
    · have hquad : (l i : ℂ) ^ 2 * (star (e i) ⬝ᵥ B *ᵥ e i) =
          star (e i) ⬝ᵥ A *ᵥ e i := by
        have h := congrArg (fun X : Matrix n n ℂ => star (e i) ⬝ᵥ (X *ᵥ e i)) hcomp
        simp only [← mulVec_mulVec, eig_left, heig, mulVec_smul, dotProduct_smul,
          smul_eq_mul, selfadj P hP, hp] at h
        simpa only [sq, mul_assoc] using h
      have hb : 0 ≤ (star (e i) ⬝ᵥ B *ᵥ e i).re :=
        (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (e i))).1
      rw [← hquad]
      simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [show l i ^ 2 * (star (e i) ⬝ᵥ B *ᵥ e i).re * (star (e i) ⬝ᵥ B *ᵥ e i).re =
        (l i * (star (e i) ⬝ᵥ B *ᵥ e i).re)^2 by ring, Real.sqrt_sq (mul_nonneg (hl i) hb)]
  change (∑ i, Real.sqrt ((A * E i).trace.re * (B * E i).trace.re)) = _
  simp_rw [one_outcome]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    show ∑ i, E i = 1 from hpovm.2, mul_one, htrace]

theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (h0 : IsDensityOperator ρ0) (h1 : IsDensityOperator ρ1) :
    ∃ e : Fin (Fintype.card n) → (n → ℂ),
      (∀ a b, star (e a) ⬝ᵥ e b = if a = b then 1 else 0) ∧
      (∀ b, ρ1 *ᵥ e b = 0 ∨ e b ∈ LinearMap.range ρ1.mulVecLin) ∧
      IsPOVM (fun b => vecMulVec (e b) (star (e b))) ∧
      bhattacharyya (outcomeDist ρ0 (fun b => vecMulVec (e b) (star (e b))))
          (outcomeDist ρ1 (fun b => vecMulVec (e b) (star (e b)))) =
        (Matrix.trace (CFC.sqrt (CFC.sqrt ρ1 * ρ0 * CFC.sqrt ρ1))).re := by
  classical
  obtain ⟨P, M, hP, hPP, hM, hPM, hMP, hcomp, htrace, hker, hrange⟩ :=
    fuchs_transport ρ0 ρ1 h0.1 h1.1 transport_pinv
  obtain ⟨U, hU, μ, hμ⟩ := adapted_eigenbasis M P hM hP hPP hPM hMP
  let f := (Fintype.equivFin n).symm
  let e := fun i => U.col (f i)
  obtain ⟨horth, hPOVM⟩ := unitary_projectors U hU
  refine ⟨e, horth, ?_, hPOVM, ?_⟩
  · intro i
    exact ((hμ (f i)).2.2).imp (hker _) (hrange _)
  · exact overlap_of_compression ρ0 ρ1 M P e (fun i => μ (f i))
      h1.1 hM hP hcomp htrace hPOVM (fun i => (hμ (f i)).1)
      (fun i => (hμ (f i)).2.1) (fun i => (hμ (f i)).2.2) hker
