-- Prove2me | solution 1 for QPSpinProfile.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:12:09.382173+00:00
-- url     : https://prove2.me/submissions/398a26e8-8f60-45b3-ba6f-a1f374c00572

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_1f.hex_e9.Def_QPSpinProfile_pauliPOVM
import Definitions.hex_f0.hex_a5.Def_QPSpinProfile_SatisfiesDistortion

section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace QPSpinProfile.Dev.TN

variable {n : Type} [Fintype n] [DecidableEq n]

/-- spectral functional calculus -/
noncomputable def S (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((f i : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix n n ℂ)

theorem S_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) : A = S A hA hA.eigenvalues := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  simpa [S, Function.comp_def] using hs

theorem S_mul (A : Matrix n n ℂ) (hA : A.IsHermitian) (f g : n → ℝ) :
    S A hA f * S A hA g = S A hA (fun i => f i * g i) := by
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold S
  calc _ = (hA.eigenvectorUnitary : Matrix n n ℂ) * (diagonal (fun i => ((f i : ℝ) : ℂ)) *
          (star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)) *
          diagonal (fun i => ((g i : ℝ) : ℂ))) * star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu, Matrix.mul_one, diagonal_mul_diagonal]
        simp

theorem S_sub (A : Matrix n n ℂ) (hA : A.IsHermitian) (f g : n → ℝ) :
    S A hA f - S A hA g = S A hA (fun i => f i - g i) := by
  unfold S
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  simp

theorem S_trace (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) :
    (S A hA f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold S
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]
  simp

theorem S_posSemidef (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (S A hA f).PosSemidef := by
  unfold S
  have h := Matrix.PosSemidef.mul_mul_conjTranspose_same
    (A := diagonal (fun i => ((f i : ℝ) : ℂ)))
    (by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast hf i) (hA.eigenvectorUnitary : Matrix n n ℂ)
  simpa [Matrix.star_eq_conjTranspose] using h

theorem traceNorm_hermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold WildeQIT.traceNorm
  have hB : 0 ≤ S A hA (fun i => |hA.eigenvalues i|) :=
    Matrix.nonneg_iff_posSemidef.mpr (S_posSemidef A hA _ (fun i => abs_nonneg _))
  have hAA : Aᴴ * A = S A hA (fun i => |hA.eigenvalues i|) * S A hA (fun i => |hA.eigenvalues i|) := by
    have h1 := S_mul A hA hA.eigenvalues hA.eigenvalues
    rw [← S_eq] at h1
    rw [S_mul, hA.eq, h1]
    congr 2
    funext i
    simp [abs_mul_abs_self]
  have hAA0 : 0 ≤ Aᴴ * A :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
  have hsq : CFC.sqrt (Aᴴ * A) = S A hA (fun i => |hA.eigenvalues i|) := by
    rw [CFC.sqrt_eq_iff (Aᴴ * A) _ hAA0 hB]
    exact hAA.symm
  rw [hsq, S_trace]
  simp


theorem jordan (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ A = P - N ∧
      (P.trace).re + (N.trace).re = WildeQIT.traceNorm A := by
  refine ⟨S A hA (fun i => max (hA.eigenvalues i) 0), S A hA (fun i => max (-hA.eigenvalues i) 0),
    S_posSemidef A hA _ (fun i => le_max_right _ _), S_posSemidef A hA _ (fun i => le_max_right _ _),
    ?_, ?_⟩
  · rw [S_sub]
    conv_lhs => rw [S_eq A hA]
    congr 1
    funext i
    rcases le_total (hA.eigenvalues i) 0 with h | h <;> simp [h]
  · rw [S_trace, S_trace, traceNorm_hermitian A hA]
    simp only [Complex.ofReal_re]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (hA.eigenvalues i) 0 with h | h
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]

theorem traceNorm_le (P N : Matrix n n ℂ) (hP : P.PosSemidef) (hN : N.PosSemidef) :
    WildeQIT.traceNorm (P - N) ≤ (P.trace).re + (N.trace).re := by
  have hA : (P - N).IsHermitian := hP.isHermitian.sub hN.isHermitian
  rw [traceNorm_hermitian _ hA]
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hu' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : star U * (P - N) * U = diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    have := S_eq (P - N) hA
    unfold S at this
    rw [← hU] at this
    calc star U * (P - N) * U = star U * (U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U) * U := by
          rw [← this]
      _ = (star U * U) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu]; simp
  have hP' : (star U * P * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hP.conjTranspose_mul_mul_same U
  have hN' : (star U * N * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hN.conjTranspose_mul_mul_same U
  have htr : ∀ M : Matrix n n ℂ, (star U * M * U).trace = M.trace := by
    intro M
    rw [Matrix.trace_mul_cycle, hu', Matrix.one_mul]
  have hsplit : ∀ i, ((hA.eigenvalues i : ℝ) : ℂ) = (star U * P * U) i i - (star U * N * U) i i := by
    intro i
    have := congrFun (congrFun hdiag i) i
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, diagonal_apply_eq] at this
    simpa using this.symm
  have key : ∀ i, |hA.eigenvalues i| ≤ ((star U * P * U) i i).re + ((star U * N * U) i i).re := by
    intro i
    have h1 := congrArg Complex.re (hsplit i)
    simp only [Complex.ofReal_re, Complex.sub_re] at h1
    have a1 : 0 ≤ ((star U * P * U) i i).re := by
      have := hP'.diag_nonneg (i := i)
      exact (Complex.nonneg_iff.mp this).1
    have a2 : 0 ≤ ((star U * N * U) i i).re := by
      have := hN'.diag_nonneg (i := i)
      exact (Complex.nonneg_iff.mp this).1
    rw [h1, abs_le]; constructor <;> linarith
  calc ∑ i, |hA.eigenvalues i| ≤ ∑ i, (((star U * P * U) i i).re + ((star U * N * U) i i).re) :=
        Finset.sum_le_sum fun i _ => key i
    _ = (P.trace).re + (N.trace).re := by
        rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum]
        have e1 := htr P
        have e2 := htr N
        simp only [Matrix.trace, Matrix.diag_apply] at e1 e2
        rw [e1, e2]
        rfl

end QPSpinProfile.Dev.TN
end

section
open Matrix
open scoped ComplexOrder
namespace QPSpinProfile.Dev.PM

theorem coef (b b' c c' : Fin 2) :
    ∑ z : Fin 6, pauliPOVM z b' b * (9 * pauliPOVM z c c' - (1 : Matrix (Fin 2) (Fin 2) ℂ) c c')
      = if b = c ∧ b' = c' then 1 else 0 := by
  fin_cases b <;> fin_cases b' <;> fin_cases c <;> fin_cases c' <;>
    simp [Fin.sum_univ_succ, pauliPOVM, pauliMat, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf <;> norm_num


theorem psd_of (A : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : A = (c : ℂ) • vecMulVec w (star w)) : A.PosSemidef := by
  rw [h]
  have := Matrix.posSemidef_vecMulVec_self_star w
  exact this.smul (Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)

theorem psd_pair (k : Fin 6) :
    ((3:ℂ) • pauliPOVM k).PosSemidef ∧ (1 - (3:ℂ) • pauliPOVM k).PosSemidef := by
  have key : ∀ (w w' : Fin 2 → ℂ) (c : ℝ), 0 ≤ c →
      (3:ℂ) • pauliPOVM k = (c : ℂ) • vecMulVec w (star w) →
      1 - (3:ℂ) • pauliPOVM k = (c : ℂ) • vecMulVec w' (star w') →
      ((3:ℂ) • pauliPOVM k).PosSemidef ∧ (1 - (3:ℂ) • pauliPOVM k).PosSemidef :=
    fun w w' c hc h h' => ⟨psd_of _ w c hc h, psd_of _ w' c hc h'⟩
  fin_cases k
  · refine key ![1, 1] ![1, -1] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, -1] ![1, 1] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, Complex.I] ![1, -Complex.I] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, -Complex.I] ![1, Complex.I] (1/2) (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![1, 0] ![0, 1] 1 (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)
  · refine key ![0, 1] ![1, 0] 1 (by norm_num) ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, pauliPOVM, Matrix.add_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, pauliMat] <;> simp <;> norm_num <;> (try ring)

theorem trace_Q (k : Fin 6) : ((3:ℂ) • pauliPOVM k).trace = 1 := by
  fin_cases k <;> simp [pauliPOVM, pauliMat, Matrix.trace_fin_two] <;> norm_num

end QPSpinProfile.Dev.PM

namespace QPSpinProfile.Dev.PM
theorem herm_M (k : Fin 6) : (pauliPOVM k).IsHermitian := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [pauliPOVM, pauliMat, Matrix.conjTranspose_apply] <;> ring
end QPSpinProfile.Dev.PM
end

section
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace QPSpinProfile.Dev.L21

open QPSpinProfile.Dev.TN QPSpinProfile.Dev.PM

variable {R : Type} [Fintype R] [DecidableEq R]

/-- block `z` of the measured operator -/
noncomputable def bz (ξ : Matrix (R × Fin 2) (R × Fin 2) ℂ) (z : Fin 6) : Matrix R R ℂ :=
  Matrix.of fun r r' => ∑ b, ∑ b', pauliPOVM z b' b * ξ (r, b) (r', b')

theorem bz_herm (ξ : Matrix (R × Fin 2) (R × Fin 2) ℂ) (hξ : ξ.IsHermitian) (z : Fin 6) :
    (bz ξ z).IsHermitian := by
  have hM := herm_M z
  ext r r'
  simp only [bz, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ x y, star (pauliPOVM z x y) = pauliPOVM z y x := by
    intro x y
    have := congrFun (congrFun hM y) x
    simpa [Matrix.conjTranspose_apply] using this
  have h2 : ∀ p q, star (ξ p q) = ξ q p := by
    intro p q
    have := congrFun (congrFun hξ q) p
    simpa [Matrix.conjTranspose_apply] using this
  rw [h1, h2]


theorem recon (ξ : Matrix (R × Fin 2) (R × Fin 2) ℂ) (r r' : R) (c c' : Fin 2) :
    ∑ z : Fin 6, bz ξ z r r' * (9 * pauliPOVM z c c' - (1 : Matrix (Fin 2) (Fin 2) ℂ) c c') =
      ξ (r, c) (r', c') := by
  have e : ∑ z : Fin 6, bz ξ z r r' * (9 * pauliPOVM z c c' - (1 : Matrix (Fin 2) (Fin 2) ℂ) c c') =
      ∑ b, ∑ b', ξ (r, b) (r', b') *
        ∑ z : Fin 6, pauliPOVM z b' b * (9 * pauliPOVM z c c' - (1 : Matrix (Fin 2) (Fin 2) ℂ) c c') := by
    simp only [bz, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e]
  simp only [coef, Fin.sum_univ_two]
  fin_cases c <;> fin_cases c' <;> simp


theorem main (ξ : Matrix (R × Fin 2) (R × Fin 2) ℂ) (hξ : ξ.IsHermitian) :
    WildeQIT.traceNorm ξ ≤ 4 * WildeQIT.traceNorm (DeFinettiSDP.Hierarchy.measB pauliPOVM ξ) := by
  set X := DeFinettiSDP.Hierarchy.measB pauliPOVM ξ with hX
  have hXe : ∀ r r' z, X (r, z) (r', z) = bz ξ z r r' := by
    intro r r' z; simp [hX, DeFinettiSDP.Hierarchy.measB, bz]
  have hXoff : ∀ r r' z z', z ≠ z' → X (r, z) (r', z') = 0 := by
    intro r r' z z' h; simp [hX, DeFinettiSDP.Hierarchy.measB, h]
  have hXh : X.IsHermitian := by
    ext ⟨r, z⟩ ⟨r', z'⟩
    simp only [Matrix.conjTranspose_apply]
    by_cases h : z = z'
    · subst h
      rw [hXe, hXe]
      have := congrFun (congrFun (bz_herm ξ hξ z) r) r'
      simpa [Matrix.conjTranspose_apply] using this
    · rw [hXoff _ _ _ _ h, hXoff _ _ _ _ (Ne.symm h)]; simp
  obtain ⟨PX, NX, hPX, hNX, hXPN, hXtn⟩ := jordan X hXh
  let PZ : Fin 6 → Matrix R R ℂ := fun z => PX.submatrix (fun r => (r, z)) (fun r => (r, z))
  let NZ : Fin 6 → Matrix R R ℂ := fun z => NX.submatrix (fun r => (r, z)) (fun r => (r, z))
  have hb : ∀ z, bz ξ z = PZ z - NZ z := by
    intro z; ext r r'
    rw [← hXe, hXPN]; simp [PZ, NZ]
  have hle : ∀ z, WildeQIT.traceNorm (bz ξ z) ≤ (PZ z).trace.re + (NZ z).trace.re := by
    intro z; rw [hb]
    exact traceNorm_le _ _ (hPX.submatrix _) (hNX.submatrix _)
  have htr : ∀ Y : Matrix (R × Fin 6) (R × Fin 6) ℂ,
      Y.trace.re = ∑ z, (Y.submatrix (fun r => (r, z)) (fun r => (r, z))).trace.re := by
    intro Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_prod_type_right,
      Complex.re_sum]
  have hsum : ∑ z, ((PZ z).trace.re + (NZ z).trace.re) = WildeQIT.traceNorm X := by
    rw [← hXtn, htr PX, htr NX, ← Finset.sum_add_distrib]
  choose P N hP hN hbPN htn using fun z => jordan (bz ξ z) (bz_herm ξ hξ z)
  let Q : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ := fun z => (3 : ℂ) • pauliPOVM z
  let Qp : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ := fun z => 1 - Q z
  let Pp : Matrix (R × Fin 2) (R × Fin 2) ℂ :=
    ∑ z, (P z ⊗ₖ ((2 : ℂ) • Q z) + N z ⊗ₖ Qp z)
  let Nm : Matrix (R × Fin 2) (R × Fin 2) ℂ :=
    ∑ z, (N z ⊗ₖ ((2 : ℂ) • Q z) + P z ⊗ₖ Qp z)
  have hξeq : ξ = Pp - Nm := by
    ext ⟨r, c⟩ ⟨r', c'⟩
    rw [← recon ξ r r' c c']
    simp only [Pp, Nm, Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.kronecker_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := congrFun (congrFun (hbPN z) r) r'
    rw [Matrix.sub_apply] at this
    rw [this]
    simp only [Qp, Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQ : ∀ z, (Q z).PosSemidef := fun z => (psd_pair z).1
  have hQp : ∀ z, (Qp z).PosSemidef := fun z => (psd_pair z).2
  have hQ2 : ∀ z, ((2 : ℂ) • Q z).PosSemidef := fun z =>
    (hQ z).smul (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hPp : Pp.PosSemidef :=
    Matrix.posSemidef_sum _ fun z _ => ((hP z).kronecker (hQ2 z)).add ((hN z).kronecker (hQp z))
  have hNm : Nm.PosSemidef :=
    Matrix.posSemidef_sum _ fun z _ => ((hN z).kronecker (hQ2 z)).add ((hP z).kronecker (hQp z))
  have tQ : ∀ z, (Q z).trace = 1 := fun z => trace_Q z
  have tQ2 : ∀ z, ((2 : ℂ) • Q z).trace = 2 := fun z => by
    rw [Matrix.trace_smul, tQ]; simp
  have tQp : ∀ z, (Qp z).trace = 1 := fun z => by
    simp only [Qp, Matrix.trace_sub, tQ, Matrix.trace_one]; norm_num
  have hbound := traceNorm_le Pp Nm hPp hNm
  rw [← hξeq] at hbound
  have hPt : Pp.trace.re + Nm.trace.re = 3 * ∑ z, ((P z).trace.re + (N z).trace.re) := by
    simp only [Pp, Nm, Matrix.trace_sum, Matrix.trace_add, Matrix.trace_kronecker, tQ, tQ2, tQp,
      Complex.re_sum, Complex.add_re, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp
    ring
  have hnn : 0 ≤ WildeQIT.traceNorm X := by
    rw [traceNorm_hermitian X hXh]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  calc WildeQIT.traceNorm ξ ≤ Pp.trace.re + Nm.trace.re := hbound
    _ = 3 * ∑ z, WildeQIT.traceNorm (bz ξ z) := by rw [hPt]; simp [htn]
    _ ≤ 3 * ∑ z, ((PZ z).trace.re + (NZ z).trace.re) := by
        gcongr with z; exact hle z
    _ = 3 * WildeQIT.traceNorm X := by rw [hsum]
    _ ≤ 4 * WildeQIT.traceNorm X := by linarith

end QPSpinProfile.Dev.L21

namespace QPSpinProfile

theorem chk_lemma_2_1 : SatisfiesDistortion pauliPOVM 4 := by
  intro R _ _ ξ hξ
  exact Dev.L21.main ξ hξ

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_lemma_2_1 := @QPSpinProfile.chk_lemma_2_1
