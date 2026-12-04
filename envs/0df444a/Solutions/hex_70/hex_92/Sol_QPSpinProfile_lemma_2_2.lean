-- Prove2me | solution 1 for QPSpinProfile.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:24:54.80899+00:00
-- url     : https://prove2.me/submissions/38e665d3-4ced-4c6e-98f4-b4115b5e3e9d

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_69.hex_d4.Def_QPSpinProfile_etaJ
import Definitions.hex_58.hex_f8.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_5f.hex_9a.Def_QPSpinProfile_prodStatesOn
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
set_option autoImplicit false

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace QPSpinProfile.Dev.L22M

open QPSpinProfile.Dev.TN
open WildeQIT

variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

theorem tn_nonneg (X : Matrix m m ℂ) (hX : X.IsHermitian) : 0 ≤ traceNorm X := by
  rw [traceNorm_hermitian X hX]; exact Finset.sum_nonneg fun i _ => abs_nonneg _

theorem tn_zero : traceNorm (0 : Matrix m m ℂ) ≤ 0 := by
  have := traceNorm_le (0 : Matrix m m ℂ) 0 PosSemidef.zero PosSemidef.zero
  simpa using this

theorem tn_add (X Y : Matrix m m ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨P1, N1, hP1, hN1, e1, t1⟩ := jordan X hX
  obtain ⟨P2, N2, hP2, hN2, e2, t2⟩ := jordan Y hY
  have h := traceNorm_le (P1 + P2) (N1 + N2) (hP1.add hP2) (hN1.add hN2)
  have e : X + Y = (P1 + P2) - (N1 + N2) := by rw [e1, e2]; abel
  rw [e, ← t1, ← t2]
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.trace_add, Complex.add_re]
  ring

theorem tn_sum {α : Type} (s : Finset α) (X : α → Matrix m m ℂ) (hX : ∀ a ∈ s, (X a).IsHermitian) :
    (∑ a ∈ s, X a).IsHermitian ∧ traceNorm (∑ a ∈ s, X a) ≤ ∑ a ∈ s, traceNorm (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tn_zero
  | insert a s ha ih =>
    have h1 := hX a (Finset.mem_insert_self _ _)
    obtain ⟨h2, h3⟩ := ih fun b hb => hX b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨h1.add h2, (tn_add _ _ h1 h2).trans (by linarith)⟩

theorem psd_smul_real (X : Matrix m m ℂ) (hX : X.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    ((c : ℂ) • X).PosSemidef :=
  hX.smul (Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩)

theorem herm_smul_real (X : Matrix m m ℂ) (hX : X.IsHermitian) (c : ℝ) :
    ((c : ℂ) • X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]

theorem tn_smul (X : Matrix m m ℂ) (hX : X.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    traceNorm ((c : ℂ) • X) ≤ c * traceNorm X := by
  obtain ⟨P, N, hP, hN, e, t⟩ := jordan X hX
  have h := traceNorm_le _ _ (psd_smul_real P hP c hc) (psd_smul_real N hN c hc)
  rw [← smul_sub, ← e] at h
  refine h.trans (le_of_eq ?_)
  rw [← t, trace_smul, trace_smul]
  simp only [smul_eq_mul, Complex.re_ofReal_mul]
  ring

theorem tn_submatrix (X : Matrix m m ℂ) (hX : X.IsHermitian) (e : m' ≃ m) :
    traceNorm (X.submatrix e e) ≤ traceNorm X := by
  obtain ⟨P, N, hP, hN, eq, t⟩ := jordan X hX
  have h := traceNorm_le _ _ (hP.submatrix e) (hN.submatrix e)
  have e1 : X.submatrix e e = P.submatrix e e - N.submatrix e e := by rw [eq]; rfl
  have tr : ∀ Y : Matrix m m ℂ, (Y.submatrix e e).trace = Y.trace := by
    intro Y
    simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
    exact e.sum_comp (fun i => Y i i)
  rw [e1, ← t, ← tr P, ← tr N]
  exact h

theorem tn_kron (X : Matrix m m ℂ) (hX : X.IsHermitian) (D : Matrix m' m' ℂ) (hD : D.PosSemidef)
    (ht : D.trace = 1) : traceNorm (X ⊗ₖ D) ≤ traceNorm X := by
  obtain ⟨P, N, hP, hN, eq, t⟩ := jordan X hX
  have h := traceNorm_le _ _ (hP.kronecker hD) (hN.kronecker hD)
  have e1 : X ⊗ₖ D = P ⊗ₖ D - N ⊗ₖ D := by
    rw [eq]; ext i j; simp [sub_mul]
  rw [e1, ← t]
  simpa [Matrix.trace_kronecker, ht] using h

theorem herm_kron (X : Matrix m m ℂ) (hX : X.IsHermitian) (D : Matrix m' m' ℂ) (hD : D.IsHermitian) :
    (X ⊗ₖ D).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hX.eq, hD.eq]

theorem tn_block (B : m' → Matrix m m ℂ) (hB : ∀ z, (B z).IsHermitian)
    (X : Matrix (m × m') (m × m') ℂ)
    (hX : ∀ r z r' z', X (r, z) (r', z') = if z = z' then B z r r' else 0) :
    traceNorm X ≤ ∑ z, traceNorm (B z) := by
  have hD : ∀ z : m', (diagonal (Pi.single z (1:ℂ))).PosSemidef := by
    intro z
    rw [posSemidef_diagonal_iff]
    intro i
    by_cases h : i = z
    · subst h; simp
    · simp [h]
  have ht : ∀ z : m', (diagonal (Pi.single z (1:ℂ))).trace = 1 := by
    intro z; simp [trace_diagonal]
  have e : X = ∑ z, B z ⊗ₖ diagonal (Pi.single z (1:ℂ)) := by
    ext ⟨r, z⟩ ⟨r', z'⟩
    rw [hX, Matrix.sum_apply]
    simp only [kronecker_apply, diagonal_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [e]
  refine (tn_sum _ _ fun z _ => herm_kron _ (hB z) _ (hD z).isHermitian).2.trans ?_
  exact Finset.sum_le_sum fun z _ => tn_kron _ (hB z) _ (hD z) (ht z)

/-! ### spectral representations -/

noncomputable def Sp (U : Matrix m m ℂ) (f : m → ℝ) : Matrix m m ℂ :=
  U * diagonal (fun i => ((f i : ℝ) : ℂ)) * star U

theorem Sp_mul (U : Matrix m m ℂ) (hU : star U * U = 1) (f g : m → ℝ) :
    Sp U f * Sp U g = Sp U (fun i => f i * g i) := by
  unfold Sp
  calc _ = U * (diagonal (fun i => ((f i : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => ((g i : ℝ) : ℂ))) * star U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, diagonal_mul_diagonal]; simp

theorem Sp_trace (U : Matrix m m ℂ) (hU : star U * U = 1) (f : m → ℝ) :
    (Sp U f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  unfold Sp
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
  simp

theorem Sp_herm (U : Matrix m m ℂ) (f : m → ℝ) : (Sp U f).IsHermitian := by
  unfold Sp
  have : (diagonal (fun i => ((f i : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1; funext i; simp
  rw [star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose U this

noncomputable def ov (U V : Matrix m m ℂ) (i j : m) : ℝ := ‖(star U * V) i j‖ ^ 2

theorem ov_nonneg (U V : Matrix m m ℂ) (i j : m) : 0 ≤ ov U V i j := sq_nonneg _

theorem Sp_trace_mul (U V : Matrix m m ℂ) (f g : m → ℝ) :
    ((Sp U f * Sp V g).trace).re = ∑ i, ∑ j, f i * g j * ov U V i j := by
  set W := star U * V with hW
  have hW' : star V * U = star W := by rw [hW, star_mul, star_star]
  have e : (Sp U f * Sp V g).trace =
      (diagonal (fun i => ((f i : ℝ) : ℂ)) * W * diagonal (fun i => ((g i : ℝ) : ℂ)) * star W).trace := by
    unfold Sp
    rw [← hW']
    have : U * diagonal (fun i => ((f i : ℝ) : ℂ)) * star U * (V * diagonal (fun i => ((g i : ℝ) : ℂ)) * star V)
        = U * (diagonal (fun i => ((f i : ℝ) : ℂ)) * W * diagonal (fun i => ((g i : ℝ) : ℂ)) * star V) := by
      rw [hW]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, star_apply]
  have : (f i : ℂ) * W i j * (g j : ℂ) * star (W i j) = ((f i * g j * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    have h := Complex.mul_conj' (W i j)
    rw [← Complex.star_def] at h
    push_cast
    rw [← h]; ring
  rw [this, Complex.ofReal_re]
  rfl

theorem Sp_one (U : Matrix m m ℂ) (hU : U * star U = 1) : Sp U (fun _ => 1) = 1 := by
  unfold Sp
  simp [hU]

theorem ov_row (U V : Matrix m m ℂ) (hU : star U * U = 1) (hV : V * star V = 1) (i : m) :
    ∑ j, ov U V i j = 1 := by
  have h : (star U * V) * star (star U * V) = 1 := by
    rw [star_mul, star_star]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU]
  have := congrArg Complex.re (congrFun (congrFun h i) i)
  rw [Matrix.mul_apply, Complex.re_sum, one_apply_eq, Complex.one_re] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_apply, Complex.star_def, Complex.mul_conj']
  unfold ov
  norm_cast

/-! ### Pinsker -/

theorem hs_eq (M : Matrix m m ℂ) : ((Mᴴ * M).trace).re = ∑ p : m × m, ‖M p.1 p.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem trace_cs (M N : Matrix m m ℂ) :
    ((M * N).trace).re ≤ Real.sqrt (((Mᴴ * M).trace).re) * Real.sqrt (((Nᴴ * N).trace).re) := by
  have h1 : ((M * N).trace).re ≤ ∑ p : m × m, ‖M p.1 p.2‖ * ‖N p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : m × m => ‖M p.1 p.2‖)
    (fun p => ‖N p.2 p.1‖)
  have h3 : ∑ p : m × m, ‖N p.2 p.1‖ ^ 2 = ∑ p : m × m, ‖N p.1 p.2‖ ^ 2 :=
    (Equiv.prodComm m m).sum_comp (fun p => ‖N p.1 p.2‖ ^ 2)
  rw [h3, ← hs_eq, ← hs_eq] at h2
  exact h1.trans h2

theorem pinsker (U V : Matrix m m ℂ) (hU : star U * U = 1) (hV : star V * V = 1)
    (r s : m → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (hr1 : ∑ i, r i = 1)
    (hs1 : ∑ i, s i = 1) (supp : ∀ i j, s j = 0 → r i * ov U V i j = 0) :
    traceNorm (Sp U r - Sp V s) ^ 2 ≤
      4 * ∑ i, ∑ j, ov U V i j * (r i * (Real.log (r i) - Real.log (s j))) := by
  have hU' : U * star U = 1 := mul_eq_one_comm.mp hU
  have hV' : V * star V = 1 := mul_eq_one_comm.mp hV
  set D := ∑ i, ∑ j, ov U V i j * (r i * (Real.log (r i) - Real.log (s j))) with hD
  set a := Sp U (fun i => Real.sqrt (r i)) with ha
  set b := Sp V (fun i => Real.sqrt (s i)) with hb
  set T := ∑ i, ∑ j, Real.sqrt (r i) * Real.sqrt (s j) * ov U V i j with hT
  have hab : ((a * b).trace).re = T := Sp_trace_mul _ _ _ _
  have hba : ((b * a).trace).re = T := by rw [Matrix.trace_mul_comm, hab]
  have haa : a * a = Sp U r := by
    rw [ha, Sp_mul U hU]; congr 1; funext i; exact Real.mul_self_sqrt (hr i)
  have hbb : b * b = Sp V s := by
    rw [hb, Sp_mul V hV]; congr 1; funext i; exact Real.mul_self_sqrt (hs i)
  have taa : ((a * a).trace).re = 1 := by rw [haa, Sp_trace U hU, hr1]; simp
  have tbb : ((b * b).trace).re = 1 := by rw [hbb, Sp_trace V hV, hs1]; simp
  have DT : 2 * (1 - T) ≤ D := by
    have h1 : ∀ i j, 2 * (ov U V i j * r i) - 2 * (Real.sqrt (r i) * Real.sqrt (s j) * ov U V i j)
        ≤ ov U V i j * (r i * (Real.log (r i) - Real.log (s j))) := by
      intro i j
      rcases eq_or_lt_of_le (ov_nonneg U V i j) with hc | hc
      · simp [← hc]
      rcases eq_or_lt_of_le (hr i) with h0 | h0
      · simp [← h0]
      have hsj : 0 < s j := by
        refine lt_of_le_of_ne (hs j) fun h => ?_
        have := supp i j h.symm
        exact (mul_pos h0 hc).ne' this
      have key : 2 * (r i - Real.sqrt (r i) * Real.sqrt (s j)) ≤
          r i * (Real.log (r i) - Real.log (s j)) := by
        have hx : 0 < Real.sqrt (s j) := Real.sqrt_pos.mpr hsj
        have hy : 0 < Real.sqrt (r i) := Real.sqrt_pos.mpr h0
        have l := Real.log_le_sub_one_of_pos (div_pos hx hy)
        rw [Real.log_div hx.ne' hy.ne', Real.log_sqrt hsj.le, Real.log_sqrt h0.le] at l
        have e : r i * (Real.sqrt (s j) / Real.sqrt (r i)) = Real.sqrt (r i) * Real.sqrt (s j) := by
          have := Real.mul_self_sqrt h0.le
          field_simp
          rw [sq, this]
        have := mul_le_mul_of_nonneg_left l h0.le
        rw [mul_sub (r i) (Real.sqrt (s j) / Real.sqrt (r i)), e] at this
        nlinarith
      have := mul_le_mul_of_nonneg_left key hc.le
      nlinarith
    have h2 : ∑ i, ∑ j, ov U V i j * r i = 1 := by
      rw [← hr1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ov_row U V hU hV', one_mul]
    have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 i j
    have e : ∑ i, ∑ j, (2 * (ov U V i j * r i)
        - 2 * (Real.sqrt (r i) * Real.sqrt (s j) * ov U V i j)) = 2 * 1 - 2 * T := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, hT]
    rw [e, ← hD] at h3
    linarith
  set A := a - b with hA
  set B := a + b with hB
  have Ah : A.IsHermitian := (Sp_herm _ _).sub (Sp_herm _ _)
  have Bh : B.IsHermitian := (Sp_herm _ _).add (Sp_herm _ _)
  have tA : ((A * A).trace).re = 2 - 2 * T := by
    rw [hA]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, taa, tbb, hab, hba]
    ring
  have tB : ((B * B).trace).re = 2 + 2 * T := by
    rw [hB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re, taa, tbb, hab, hba]
    ring
  have tA0 : 0 ≤ ((A * A).trace).re := by
    have := hs_eq A
    rw [Ah.eq] at this
    rw [this]; positivity
  have tB0 : 0 ≤ ((B * B).trace).re := by
    have := hs_eq B
    rw [Bh.eq] at this
    rw [this]; positivity
  set X := Sp U r - Sp V s with hX
  have Xh : X.IsHermitian := (Sp_herm _ _).sub (Sp_herm _ _)
  have hXAB : A * B + B * A = X + X := by
    rw [hX, ← haa, ← hbb, hA, hB]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]
    abel
  set W : Matrix m m ℂ := (↑Xh.eigenvectorUnitary) with hW
  have hW1 : star W * W = 1 := Unitary.coe_star_mul_self _
  have hW2 : W * star W = 1 := Unitary.coe_mul_star_self _
  set sg : m → ℝ := fun i => if 0 ≤ Xh.eigenvalues i then 1 else -1 with hsg
  set Q := Sp W sg with hQ
  have Qh : Q.IsHermitian := Sp_herm _ _
  have QQ : Q * Q = 1 := by
    rw [hQ, Sp_mul W hW1]
    have : (fun i => sg i * sg i) = fun _ => (1:ℝ) := by
      funext i; simp only [hsg]; split <;> norm_num
    rw [this, Sp_one W hW2]
  have XS : X = Sp W Xh.eigenvalues := S_eq X Xh
  have tnX : traceNorm X = ((Q * X).trace).re := by
    rw [traceNorm_hermitian X Xh]
    conv_rhs => arg 1; arg 1; arg 2; rw [XS]
    rw [hQ, Sp_mul W hW1, Sp_trace W hW1, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hsg]
    split
    · next h => rw [abs_of_nonneg h, one_mul]
    · next h => rw [abs_of_neg (not_le.mp h), neg_one_mul]
  have b1 : ((Q * A * B).trace).re ≤ Real.sqrt (((A * A).trace).re) * Real.sqrt (((B * B).trace).re) := by
    have := trace_cs (Q * A) B
    have e : (Q * A)ᴴ * (Q * A) = A * A := by
      rw [conjTranspose_mul, Qh.eq, Ah.eq]
      calc A * Q * (Q * A) = A * (Q * Q) * A := by simp only [Matrix.mul_assoc]
        _ = A * A := by rw [QQ, Matrix.mul_one]
    rwa [e, Bh.eq] at this
  have b2 : ((Q * B * A).trace).re ≤ Real.sqrt (((A * A).trace).re) * Real.sqrt (((B * B).trace).re) := by
    have := trace_cs (A * Q) B
    have e : (((A * Q)ᴴ * (A * Q)).trace) = (A * A).trace := by
      rw [conjTranspose_mul, Qh.eq, Ah.eq]
      have : Q * A * (A * Q) = Q * (A * A) * Q := by simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_cycle, QQ, Matrix.one_mul]
    rw [e, Bh.eq] at this
    have e2 : (Q * B * A).trace = (A * Q * B).trace := by
      rw [Matrix.trace_mul_cycle]
    rwa [e2]
  have tnle : traceNorm X ≤ Real.sqrt (((A * A).trace).re) * Real.sqrt (((B * B).trace).re) := by
    have e : ((Q * (A * B + B * A)).trace).re = ((Q * A * B).trace).re + ((Q * B * A).trace).re := by
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_assoc Q A, Matrix.mul_assoc Q B]
    rw [hXAB, Matrix.mul_add, Matrix.trace_add, Complex.add_re, ← tnX] at e
    linarith
  have tn0 := tn_nonneg X Xh
  have : traceNorm X ^ 2 ≤ ((A * A).trace).re * ((B * B).trace).re := by
    have := pow_le_pow_left₀ tn0 tnle 2
    rwa [mul_pow, Real.sq_sqrt tA0, Real.sq_sqrt tB0] at this
  refine this.trans ?_
  have T1 : T ≤ 1 := by linarith
  calc ((A * A).trace).re * ((B * B).trace).re ≤ D * 4 :=
        mul_le_mul (by linarith) (by linarith) tB0 (by linarith)
    _ = 4 * D := mul_comm _ _

/-! ### entropy -/

/-- `q * (von Neumann entropy of τ / q)`, `q = tr τ`. -/
noncomputable def Phi (τ : Matrix m m ℂ) : ℝ :=
  if h : τ.IsHermitian then
    (∑ i, Real.negMulLog (h.eigenvalues i)) - Real.negMulLog (∑ i, h.eigenvalues i)
  else 0

theorem trace_eig (τ : Matrix m m ℂ) (h : τ.IsHermitian) : (τ.trace).re = ∑ i, h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues]; simp

theorem Phi_eq (τ : Matrix m m ℂ) (h : τ.IsHermitian) :
    Phi τ = -(∑ i, h.eigenvalues i * Real.log (h.eigenvalues i))
      + (τ.trace).re * Real.log (τ.trace).re := by
  unfold Phi
  rw [dif_pos h, ← trace_eig τ h]
  simp only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

theorem Phi_bounds (τ : Matrix m m ℂ) (h : τ.PosSemidef) :
    0 ≤ Phi τ ∧ Phi τ ≤ (τ.trace).re * Real.log (Fintype.card m) := by
  have hh := h.isHermitian
  have l0 : ∀ i, 0 ≤ hh.eigenvalues i := fun i => h.eigenvalues_nonneg i
  rw [Phi_eq τ hh, trace_eig τ hh]
  set l := hh.eigenvalues with hl
  set q := ∑ i, l i with hq
  have lq : ∀ i, l i ≤ q := fun i =>
    Finset.single_le_sum (fun j _ => l0 j) (Finset.mem_univ i)
  have e : -(∑ i, l i * Real.log (l i)) + q * Real.log q
      = ∑ i, l i * (Real.log q - Real.log (l i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hq]
    ring
  rw [e]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rcases eq_or_lt_of_le (l0 i) with h0 | h0
    · simp [← h0]
    exact mul_nonneg h0.le (sub_nonneg.mpr (Real.log_le_log h0 (lq i)))
  · rcases eq_or_lt_of_le (show 0 ≤ q from Finset.sum_nonneg fun j _ => l0 j) with hq0 | hq0
    · have : ∀ i, l i = 0 := fun i => le_antisymm (hq0 ▸ lq i) (l0 i)
      simp [this, ← hq0]
    have : Nonempty m := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp [hq] at hq0
    set d : ℝ := ((Fintype.card m : ℕ) : ℝ) with hd
    have d0 : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
    have step : ∀ i, l i * (Real.log q - Real.log (l i)) ≤ l i * Real.log d + (q / d - l i) := by
      intro i
      rcases eq_or_lt_of_le (l0 i) with h0 | h0
      · rw [← h0]; simp; positivity
      have := Real.log_le_sub_one_of_pos (show 0 < q / (d * l i) by positivity)
      rw [Real.log_div hq0.ne' (by positivity), Real.log_mul d0.ne' h0.ne'] at this
      have := mul_le_mul_of_nonneg_left this h0.le
      have e2 : l i * (q / (d * l i) - 1) = q / d - l i := by
        field_simp
      rw [e2] at this
      nlinarith
    refine (Finset.sum_le_sum fun i _ => step i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← hq, nsmul_eq_mul, ← hd]
    field_simp
    ring

/-- the entropy inequality: concavity gap bounds the mean squared trace distance -/
theorem entropy_gap {α : Type} [Fintype α] (τ : α → Matrix m m ℂ) (hτ : ∀ u, (τ u).PosSemidef)
    (σ : Matrix m m ℂ) (hσ : σ = ∑ u, τ u) :
    ∑ u, ((τ u).trace).re * traceNorm ((((((τ u).trace).re)⁻¹ : ℝ) : ℂ) • τ u
        - (((((σ.trace).re)⁻¹ : ℝ)) : ℂ) • σ) ^ 2
      ≤ 4 * (Phi σ - ∑ u, Phi (τ u)) := by
  have σp : σ.PosSemidef := hσ ▸ Matrix.posSemidef_sum _ fun u _ => hτ u
  have σh := σp.isHermitian
  set V : Matrix m m ℂ := (↑σh.eigenvectorUnitary) with hV
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  set μ := σh.eigenvalues with hμ
  have μ0 : ∀ j, 0 ≤ μ j := fun i => σp.eigenvalues_nonneg i
  have σS : σ = Sp V μ := S_eq σ σh
  set L := Sp V (fun j => Real.log (μ j)) with hL
  set q := (σ.trace).re with hq
  have qμ : q = ∑ j, μ j := trace_eig σ σh
  have trL : (σ * L).trace.re = ∑ j, μ j * Real.log (μ j) := by
    conv_lhs => rw [σS]
    rw [hL, Sp_mul V hV1, Sp_trace V hV1, Complex.ofReal_re]
  have sumL : ∑ u, (τ u * L).trace.re = (σ * L).trace.re := by
    rw [hσ, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have sumq : ∑ u, ((τ u).trace).re = q := by
    rw [hq, hσ, Matrix.trace_sum, Complex.re_sum]
  have main : ∀ u, ((τ u).trace).re * traceNorm ((((((τ u).trace).re)⁻¹ : ℝ) : ℂ) • τ u
        - (((q⁻¹ : ℝ)) : ℂ) • σ) ^ 2
      ≤ 4 * (-(Phi (τ u)) - (τ u * L).trace.re + ((τ u).trace).re * Real.log q) := by
    intro u
    have th := (hτ u).isHermitian
    set U : Matrix m m ℂ := (↑th.eigenvectorUnitary) with hU
    have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
    have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
    set l := th.eigenvalues with hl
    have l0 : ∀ i, 0 ≤ l i := fun i => (hτ u).eigenvalues_nonneg i
    have τS : τ u = Sp U l := S_eq (τ u) th
    set qu := ((τ u).trace).re with hqu
    have qul : qu = ∑ i, l i := trace_eig (τ u) th
    have cross : (τ u * L).trace.re = ∑ i, ∑ j, l i * Real.log (μ j) * ov U V i j := by
      conv_lhs => rw [τS]
      rw [hL, Sp_trace_mul]
    rw [Phi_eq (τ u) th, ← hqu, ← hl]
    rcases eq_or_lt_of_le (show 0 ≤ qu by rw [qul]; exact Finset.sum_nonneg fun i _ => l0 i)
      with h0 | h0
    · have lz : ∀ i, l i = 0 := fun i => by
        have := Finset.single_le_sum (fun j _ => l0 j) (Finset.mem_univ i)
        rw [← qul, ← h0] at this
        exact le_antisymm this (l0 i)
      rw [cross, ← h0]
      simp [lz]
    have qq : qu ≤ q := by
      rw [← sumq]
      refine Finset.single_le_sum (f := fun v => ((τ v).trace).re) (fun v _ => ?_) (Finset.mem_univ u)
      rw [trace_eig _ (hτ v).isHermitian]
      exact Finset.sum_nonneg fun i _ => (hτ v).eigenvalues_nonneg i
    have q0 : 0 < q := lt_of_lt_of_le h0 qq
    set r : m → ℝ := fun i => l i / qu with hr
    set s : m → ℝ := fun j => μ j / q with hs
    have e1 : (((qu⁻¹ : ℝ)) : ℂ) • τ u = Sp U r := by
      conv_lhs => rw [τS]
      unfold Sp
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3; funext i
      simp [hr, div_eq_inv_mul]
    have e2 : (((q⁻¹ : ℝ)) : ℂ) • σ = Sp V s := by
      conv_lhs => rw [σS]
      unfold Sp
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3; funext i
      simp [hs, div_eq_inv_mul]
    have dom : ∀ j, μ j = 0 → ∀ i, l i * ov U V i j = 0 := by
      intro j hj i
      have rest : (σ - τ u).PosSemidef := by
        classical
        have : σ - τ u = ∑ v ∈ Finset.univ.erase u, τ v := by
          rw [hσ, ← Finset.sum_erase_add _ _ (Finset.mem_univ u), add_sub_cancel_right]
        rw [this]
        exact Matrix.posSemidef_sum _ fun v _ => hτ v
      -- test on the eigenvector `j` of `σ`
      set P := Sp V (Pi.single j 1) with hP
      have Pp : P.PosSemidef := S_posSemidef σ σh _ (fun i => by
        by_cases h : i = j
        · subst h; simp
        · simp [h])
      have PP : P * P = P := by
        rw [hP, Sp_mul V hV1]; congr 1; funext k
        by_cases h : k = j
        · subst h; simp
        · simp [h]
      have nn : ∀ Y : Matrix m m ℂ, Y.PosSemidef → 0 ≤ (Y * P).trace.re := by
        intro Y hY
        have h1 := hY.conjTranspose_mul_mul_same P
        rw [Pp.isHermitian.eq] at h1
        have h2 : (P * Y * P).trace = (Y * P).trace := by
          rw [Matrix.trace_mul_cycle, PP, Matrix.trace_mul_comm]
        have := (Complex.nonneg_iff.mp h1.trace_nonneg).1
        rwa [h2] at this
      have zσ : (σ * P).trace.re = 0 := by
        conv_lhs => rw [σS]
        rw [hP, Sp_mul V hV1, Sp_trace V hV1, Complex.ofReal_re]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h : k = j
        · subst h; simp [hj]
        · simp [h]
      have zτ : (τ u * P).trace.re = ∑ i, l i * ov U V i j := by
        conv_lhs => rw [τS]
        rw [hP, Sp_trace_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      have h3 := nn _ rest
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, zσ, zτ] at h3
      have nonneg : ∀ i ∈ Finset.univ, 0 ≤ l i * ov U V i j :=
        fun i _ => mul_nonneg (l0 i) (ov_nonneg _ _ _ _)
      have : ∑ i, l i * ov U V i j = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg nonneg)
      exact (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp this i (Finset.mem_univ _)
    have pin := pinsker U V hU1 hV1 r s (fun i => div_nonneg (l0 i) h0.le)
      (fun j => div_nonneg (μ0 j) q0.le)
      (by rw [hr, ← Finset.sum_div, ← qul, div_self h0.ne'])
      (by rw [hs, ← Finset.sum_div, ← qμ, div_self q0.ne'])
      (fun i j h => by
        have : μ j = 0 := by
          rcases (div_eq_zero_iff.mp h) with h' | h'
          · exact h'
          · exact absurd h' q0.ne'
        simp only [hr]
        rw [div_mul_eq_mul_div, dom j this i, zero_div])
    rw [e1, e2]
    refine (mul_le_mul_of_nonneg_left pin h0.le).trans (le_of_eq ?_)
    have key : qu * ∑ i, ∑ j, ov U V i j * (r i * (Real.log (r i) - Real.log (s j)))
        = ∑ i, ∑ j, ov U V i j * (l i * Real.log (l i) - l i * Real.log qu
            - l i * Real.log (μ j) + l i * Real.log q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hh : qu * (ov U V i j * (r i * (Real.log (r i) - Real.log (s j))))
          = ov U V i j * (l i * (Real.log (r i) - Real.log (s j))) := by
        simp only [hr]; field_simp
      rw [hh]
      rcases eq_or_ne (l i) 0 with hl0 | hl0
      · simp [hl0]
      rcases eq_or_ne (μ j) 0 with hm0 | hm0
      · have : ov U V i j = 0 := by
          rcases mul_eq_zero.mp (dom j hm0 i) with h' | h'
          · exact absurd h' hl0
          · exact h'
        simp [this]
      simp only [hr, hs]
      rw [Real.log_div hl0 h0.ne', Real.log_div hm0 q0.ne']
      ring
    have row : ∀ i, ∑ j, ov U V i j = 1 := fun i => ov_row U V hU1 hV2 i
    have s1 : ∀ c : m → ℝ, ∑ i, ∑ j, ov U V i j * c i = ∑ i, c i := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, row, one_mul]
    have total : ∑ i, ∑ j, ov U V i j * (l i * Real.log (l i) - l i * Real.log qu
            - l i * Real.log (μ j) + l i * Real.log q)
        = (∑ i, l i * Real.log (l i)) - qu * Real.log qu - (τ u * L).trace.re + qu * Real.log q := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [s1 (fun i => l i * Real.log (l i)), s1 (fun i => l i * Real.log qu),
        s1 (fun i => l i * Real.log q), ← Finset.sum_mul, ← Finset.sum_mul, ← qul, cross]
      have : ∑ i, ∑ j, ov U V i j * (l i * Real.log (μ j))
          = ∑ i, ∑ j, l i * Real.log (μ j) * ov U V i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [this]
    rw [mul_left_comm, key, total]
    ring
  refine (Finset.sum_le_sum fun u _ => main u).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, sumq, sumL, trL, Phi_eq σ σh, ← hq, ← hμ]
  ring

end QPSpinProfile.Dev.L22M
end

section
set_option autoImplicit false

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace QPSpinProfile.Dev.L22Q

open QPSpinProfile WildeQIT

variable {n t : ℕ}

/-- weighted reduced operator -/
noncomputable def red {ι : Type} [DecidableEq ι] (π : Qubits n → ι)
    (W ρ : Matrix (Qubits n) (Qubits n) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y => ∑ a, ∑ b, (if π a = x ∧ π b = y then W b a else 0) * ρ a b

noncomputable def wt (F : Finset (Fin n)) (E : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun b a => ∏ k ∈ F, E k (b k) (a k)

theorem wt_psd (F : Finset (Fin n)) (E : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ k, (E k).PosSemidef) : (wt F E).PosSemidef := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have : wt ∅ E = vecMulVec (fun _ => 1) (star fun _ => 1) := by
      ext b a; simp [wt, vecMulVec_apply]
    rw [this]; exact posSemidef_vecMulVec_self_star _
  | insert k F hk ih =>
    have : wt (insert k F) E = (E k).submatrix (fun b : Qubits n => b k) (fun a => a k)
        ⊙ wt F E := by
      ext b a; simp [wt, Finset.prod_insert hk]
    rw [this]
    exact ((hE k).submatrix _).hadamard ih

theorem wt_union (F G : Finset (Fin n)) (E : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hd : Disjoint F G) (hG : ∀ k ∈ G, E k = 1) (a b : Qubits n) :
    wt (F ∪ G) E b a = if (∀ k ∈ G, a k = b k) then wt F E b a else 0 := by
  have h : ∏ k ∈ G, E k (b k) (a k) = if (∀ k ∈ G, a k = b k) then 1 else 0 := by
    have h1 : ∏ k ∈ G, E k (b k) (a k) = ∏ k ∈ G, (if a k = b k then (1:ℂ) else 0) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hG k hk, Matrix.one_apply]
      simp only [eq_comm]
    rw [h1]
    split
    · next h => exact Finset.prod_eq_one fun k hk => if_pos (h k hk)
    · next h =>
      push Not at h
      obtain ⟨k, hk, hne⟩ := h
      exact Finset.prod_eq_zero hk (if_neg hne)
  simp only [wt, Matrix.of_apply, Finset.prod_union hd, h, mul_ite, mul_one, mul_zero]

theorem trace_mul_nonneg {m : Type} [Fintype m] [DecidableEq m] (W ρ : Matrix m m ℂ)
    (hW : W.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (W * ρ).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, star_eq_conjTranspose]
  exact (hW.mul_mul_conjTranspose_same B).trace_nonneg

theorem red_psd {ι : Type} [Fintype ι] [DecidableEq ι] (π : Qubits n → ι)
    (W ρ : Matrix (Qubits n) (Qubits n) ℂ) (hW : W.PosSemidef) (hρ : ρ.PosSemidef) :
    (red π W ρ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext x y
    simp only [conjTranspose_apply, red, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : star (W a b) = W b a := hW.isHermitian.apply b a
    have h2 : star (ρ b a) = ρ a b := hρ.isHermitian.apply a b
    rw [h2]
    simp only [and_comm, apply_ite star, star_zero, h1]
  · have P : (vecMulVec (fun b => v (π b)) (star fun b => v (π b))).PosSemidef :=
      posSemidef_vecMulVec_self_star _
    have := trace_mul_nonneg _ ρ (hW.hadamard P) hρ
    refine this.trans (le_of_eq ?_)
    symm
    have lhs : star v ⬝ᵥ (red π W ρ *ᵥ v) = ∑ a, ∑ b, star (v (π a)) * W b a * ρ a b * v (π b) := by
      simp only [dotProduct, mulVec, red, Matrix.of_apply, Pi.star_apply, Finset.sum_mul,
        Finset.mul_sum]
      have : ∀ x y : ι, ∑ a, ∑ b, star (v x) * ((if π a = x ∧ π b = y then W b a else 0) * ρ a b * v y)
          = ∑ a, ∑ b, if π a = x ∧ π b = y then star (v x) * W b a * ρ a b * v y else 0 := by
        intro x y
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split
        · ring
        · simp
      simp only [this]
      rw [← Fintype.sum_prod_type' (f := fun x y => ∑ a, ∑ b,
        if π a = x ∧ π b = y then star (v x) * W b a * ρ a b * v y else 0)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (π a, π b)]
      · simp
      · intro p _ hp
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext h1.symm h2.symm)
      · simp
    rw [lhs]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hadamard_apply, vecMulVec_apply,
      Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

theorem red_sum {ι ι' β : Type} [DecidableEq ι] [DecidableEq ι'] [Fintype β]
    (π : Qubits n → ι) (π' : Qubits n → ι') (W W' ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (x y : β → ι) (x' y' : ι')
    (h : ∀ a b, (∑ s, if π a = x s ∧ π b = y s then W b a else 0)
      = if π' a = x' ∧ π' b = y' then W' b a else 0) :
    ∑ s, red π W ρ (x s) (y s) = red π' W' ρ x' y' := by
  simp only [red, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, h]

theorem red_one {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    (π : Qubits n → ι) (π' : Qubits n → ι') (W W' ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (x y : ι) (x' y' : ι')
    (h : ∀ a b, (if π a = x ∧ π b = y then W b a else 0)
      = if π' a = x' ∧ π' b = y' then W' b a else 0) :
    red π W ρ x y = red π' W' ρ x' y' := by
  simp only [red, Matrix.of_apply, h]

/-! ### outcomes -/

def E (M : Fin t → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin n → Option (Fin t)) (k : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ := (z k).elim 1 M

def Z (S : Finset (Fin n)) : Finset (Fin n → Option (Fin t)) :=
  Fintype.piFinset (fun k => if k ∈ S then Finset.univ.image some else {none})

theorem mem_Z (S : Finset (Fin n)) (z : Fin n → Option (Fin t)) :
    z ∈ Z S ↔ (∀ k ∈ S, ∃ u, z k = some u) ∧ (∀ k, k ∉ S → z k = none) := by
  unfold Z
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k
      rw [if_pos hk, Finset.mem_image] at this
      obtain ⟨u, _, hu⟩ := this
      exact ⟨u, hu.symm⟩
    · have := h k
      rwa [if_neg hk, Finset.mem_singleton] at this
  · rintro ⟨h1, h2⟩ k
    split
    · next hk =>
      obtain ⟨u, hu⟩ := h1 k hk
      rw [hu]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · next hk => rw [h2 k hk]; exact Finset.mem_singleton_self _

theorem Z_empty : (Z ∅ : Finset (Fin n → Option (Fin t))) = {fun _ => none} := by
  ext z
  rw [mem_Z, Finset.mem_singleton, funext_iff]
  simp

theorem sum_Z_insert {α : Type} [AddCommMonoid α] (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (f : (Fin n → Option (Fin t)) → α) :
    ∑ z ∈ Z (insert i S), f z = ∑ z ∈ Z S, ∑ u, f (Function.update z i (some u)) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Function.update p.1 i (some p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨z, u⟩ h
    rw [Finset.mem_product, mem_Z] at h
    rw [mem_Z]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases e : k = i
      · subst e; exact ⟨u, by simp⟩
      · rw [Function.update_of_ne e]
        exact h.1.1 k ((Finset.mem_insert.mp hk).resolve_left e)
    · rw [Finset.mem_insert, not_or] at hk
      rw [Function.update_of_ne hk.1]
      exact h.1.2 k hk.2
  · rintro ⟨z, u⟩ h ⟨z', u'⟩ h' e
    rw [Finset.mem_product, mem_Z] at h h'
    simp only at e h h'
    have hu : u = u' := by
      have := congrFun e i
      simpa using this
    have hz : z = z' := by
      funext k
      by_cases ek : k = i
      · subst ek; rw [h.1.2 _ hi, h'.1.2 _ hi]
      · have := congrFun e k
        rwa [Function.update_of_ne ek, Function.update_of_ne ek] at this
    rw [hu, hz]
  · intro w hw
    rw [mem_Z] at hw
    obtain ⟨u, hu⟩ := hw.1 i (Finset.mem_insert_self _ _)
    refine ⟨(Function.update w i none, u), ?_, ?_⟩
    · rw [Finset.mem_product, mem_Z]
      refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, Finset.mem_univ _⟩
      · have e : k ≠ i := fun e => hi (e ▸ hk)
        simp only [Function.update_of_ne e]
        exact hw.1 k (Finset.mem_insert_of_mem hk)
      · by_cases e : k = i
        · subst e; simp
        · simp only [Function.update_of_ne e]
          exact hw.2 k (by simp [e, hk])
    · simp only [Function.update_idem, ← hu, Function.update_eq_self]

/-! ### the states -/

variable (M : Fin t → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Qubits n) (Qubits n) ℂ)

def rs (A : Finset (Fin n)) (a : Qubits n) : A → Fin 2 := fun k => a k.1

noncomputable def tau (A : Finset (Fin n)) (z : Fin n → Option (Fin t)) :
    Matrix (A → Fin 2) (A → Fin 2) ℂ :=
  red (rs A) (wt (Finset.univ \ A) (E M z)) ρ

noncomputable def tau2 (A : Finset (Fin n)) (i : Fin n) (z : Fin n → Option (Fin t)) :
    Matrix ((A → Fin 2) × Fin 2) ((A → Fin 2) × Fin 2) ℂ :=
  red (fun a => (rs A a, a i)) (wt (Finset.univ \ insert i A) (E M z)) ρ

noncomputable def sg (i : Fin n) (z : Fin n → Option (Fin t)) : Matrix (Fin 2) (Fin 2) ℂ :=
  red (fun a => a i) (wt (Finset.univ \ {i}) (E M z)) ρ

noncomputable def Qz (z : Fin n → Option (Fin t)) : ℂ :=
  ∑ a, ∑ b, wt Finset.univ (E M z) b a * ρ a b

noncomputable def qz (z : Fin n → Option (Fin t)) : ℝ := (Qz M ρ z).re

theorem rs_eq (A : Finset (Fin n)) (a b : Qubits n) :
    rs A a = rs A b ↔ ∀ k ∈ A, a k = b k := by
  simp [rs, funext_iff]

theorem trace_red {ι : Type} [Fintype ι] [DecidableEq ι] (π : Qubits n → ι)
    (F G : Finset (Fin n)) (z : Fin n → Option (Fin t))
    (hd : Disjoint F G) (hu : F ∪ G = Finset.univ) (hz : ∀ k ∈ G, z k = none)
    (hπ : ∀ a b, π a = π b ↔ ∀ k ∈ G, a k = b k) :
    (red π (wt F (E M z)) ρ).trace = Qz M ρ z := by
  have h : ∀ a b, wt Finset.univ (E M z) b a
      = if π a = π b then wt F (E M z) b a else 0 := by
    intro a b
    rw [← hu, wt_union F G _ hd (fun k hk => by simp [E, hz k hk])]
    simp only [hπ]
  unfold Qz
  simp only [Matrix.trace, Matrix.diag_apply, red, Matrix.of_apply, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (π a)]
  · simp only [true_and, eq_comm]
  · intro s _ hs
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hs h1.symm
  · simp

theorem trace_tau (A : Finset (Fin n)) (z : Fin n → Option (Fin t)) (hz : ∀ k ∈ A, z k = none) :
    (tau M ρ A z).trace = Qz M ρ z :=
  trace_red M ρ _ _ A z Finset.sdiff_disjoint (Finset.sdiff_union_of_subset (Finset.subset_univ _))
    hz (rs_eq A)

theorem trace_sg (i : Fin n) (z : Fin n → Option (Fin t)) (hz : z i = none) :
    (sg M ρ i z).trace = Qz M ρ z :=
  trace_red M ρ _ _ {i} z Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.subset_univ _))
    (fun k hk => by rw [Finset.mem_singleton] at hk; rw [hk, hz]) (fun a b => by simp)

theorem E_psd (hM : ∀ u, (M u).PosSemidef) (z : Fin n → Option (Fin t)) (k : Fin n) :
    (E M z k).PosSemidef := by
  unfold E
  cases z k with
  | none => exact PosSemidef.one
  | some u => exact hM u

theorem tau_psd (hM : ∀ u, (M u).PosSemidef) (hρ : ρ.PosSemidef) (A : Finset (Fin n))
    (z : Fin n → Option (Fin t)) : (tau M ρ A z).PosSemidef :=
  red_psd _ _ _ (wt_psd _ _ (E_psd M hM z)) hρ

theorem tau2_psd (hM : ∀ u, (M u).PosSemidef) (hρ : ρ.PosSemidef) (A : Finset (Fin n)) (i : Fin n)
    (z : Fin n → Option (Fin t)) : (tau2 M ρ A i z).PosSemidef :=
  red_psd _ _ _ (wt_psd _ _ (E_psd M hM z)) hρ

theorem sg_psd (hM : ∀ u, (M u).PosSemidef) (hρ : ρ.PosSemidef) (i : Fin n)
    (z : Fin n → Option (Fin t)) : (sg M ρ i z).PosSemidef :=
  red_psd _ _ _ (wt_psd _ _ (E_psd M hM z)) hρ

theorem qz_eq (hM : ∀ u, (M u).PosSemidef) (hρ : ρ.PosSemidef) (z : Fin n → Option (Fin t)) :
    Qz M ρ z = (qz M ρ z : ℂ) ∧ 0 ≤ qz M ρ z := by
  have e : Qz M ρ z = (wt Finset.univ (E M z) * ρ).trace := by
    unfold Qz
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have := trace_mul_nonneg _ ρ (wt_psd Finset.univ _ (E_psd M hM z)) hρ
  rw [← e, Complex.nonneg_iff] at this
  refine ⟨?_, this.1⟩
  apply Complex.ext
  · simp [qz]
  · simp [← this.2]

/-! identities -/

theorem split_wt (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) (z : Fin n → Option (Fin t))
    (a b : Qubits n) :
    wt (Finset.univ \ A) (E M z) b a
      = E M z i (b i) (a i) * wt (Finset.univ \ insert i A) (E M z) b a := by
  have : Finset.univ \ A = insert i (Finset.univ \ insert i A) := by
    ext k
    by_cases h : k = i
    · subst h; simp [hi]
    · simp [h]
  rw [this]
  unfold wt
  simp only [Matrix.of_apply]
  rw [Finset.prod_insert (by simp)]

theorem tau2_trR (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) (z : Fin n → Option (Fin t))
    (hz : z i = none) (x y : A → Fin 2) :
    ∑ u, tau2 M ρ A i z (x, u) (y, u) = tau M ρ A z x y := by
  refine red_sum _ _ _ _ _ _ _ _ _ fun a b => ?_
  rw [split_wt M A i hi z a b]
  have hE : E M z i (b i) (a i) = if a i = b i then 1 else 0 := by
    simp only [E, hz, Option.elim_none, Matrix.one_apply, eq_comm]
  rw [hE]
  simp only [Prod.mk.injEq]
  rw [Finset.sum_eq_single (a i)]
  · by_cases h : a i = b i
    · simp [h]
    · simp [h, Ne.symm h]
  · intro u _ hu
    rw [if_neg]
    rintro ⟨⟨_, h⟩, _⟩
    exact hu h.symm
  · simp

theorem tau2_trL (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) (z : Fin n → Option (Fin t))
    (hz : ∀ k ∈ A, z k = none) (u v : Fin 2) :
    ∑ x, tau2 M ρ A i z (x, u) (x, v) = sg M ρ i z u v := by
  refine red_sum _ _ _ _ _ _ _ _ _ fun a b => ?_
  have hu : Finset.univ \ {i} = (Finset.univ \ insert i A) ∪ A := by
    ext k
    by_cases h : k = i
    · subst h; simp [hi]
    · by_cases h' : k ∈ A <;> simp [h, h']
  have hd : Disjoint (Finset.univ \ insert i A) A := by
    rw [Finset.disjoint_left]
    intro k hk hkA
    simp [hkA] at hk
  rw [hu, wt_union _ _ _ hd (fun k hk => by simp [E, hz k hk])]
  simp only [← rs_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single (rs A a)]
  · by_cases h : rs A a = rs A b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro s _ hs
    rw [if_neg]
    rintro ⟨⟨h, _⟩, _⟩
    exact hs h.symm
  · simp

theorem tau2_meas (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) (z : Fin n → Option (Fin t))
    (u : Fin t) (x y : A → Fin 2) :
    ∑ b, ∑ b', M u b' b * tau2 M ρ A i z (x, b) (y, b')
      = tau M ρ A (Function.update z i (some u)) x y := by
  have hw : ∀ a b : Qubits n, wt (Finset.univ \ A) (E M (Function.update z i (some u))) b a
      = M u (b i) (a i) * wt (Finset.univ \ insert i A) (E M z) b a := by
    intro a b
    rw [split_wt M A i hi]
    congr 1
    · simp [E]
    · unfold wt
      simp only [Matrix.of_apply]
      refine Finset.prod_congr rfl fun k hk => ?_
      have : k ≠ i := by
        rintro rfl
        simp at hk
      simp only [E, Function.update_of_ne this]
  simp only [tau2, tau, red, Matrix.of_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun b b' => ∑ a, ∑ c, M u b' b *
    ((if (rs A a, a i) = (x, b) ∧ (rs A c, c i) = (y, b') then
      wt (Finset.univ \ insert i A) (E M z) c a else 0) * ρ a c))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (a i, c i)]
  · rw [hw]
    simp only [Prod.mk.injEq, and_true]
    split
    · ring
    · simp
  · rintro ⟨s, s'⟩ _ hs
    rw [if_neg, zero_mul, mul_zero]
    simp only [Prod.mk.injEq]
    rintro ⟨⟨_, h1⟩, _, h2⟩
    exact hs (Prod.ext h1.symm h2.symm)
  · simp

theorem tau_eff_sum (hM : ∑ u, M u = 1) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (z : Fin n → Option (Fin t)) (hz : z i = none) :
    ∑ u, tau M ρ A (Function.update z i (some u)) = tau M ρ A z := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [← tau2_meas M ρ A i hi z, ← tau2_trR M ρ A i hi z hz]
  have key : ∀ b b' : Fin 2, ∑ u, M u b' b = if b = b' then 1 else 0 := by
    intro b b'
    rw [← Matrix.sum_apply, hM, Matrix.one_apply]
    simp only [eq_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, key, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem sum_tau (hM : ∑ u, M u = 1) (A S : Finset (Fin n)) (hd : Disjoint A S) :
    ∑ z ∈ Z S, tau M ρ A z = tau M ρ A (fun _ => none) := by
  induction S using Finset.induction_on with
  | empty => rw [Z_empty, Finset.sum_singleton]
  | insert i S hi ih =>
    rw [Finset.disjoint_insert_right] at hd
    rw [sum_Z_insert S i hi, ← ih hd.2]
    refine Finset.sum_congr rfl fun z hz => ?_
    exact tau_eff_sum M ρ hM A i hd.1 z (((mem_Z S z).mp hz).2 i hi)

theorem Q_none (ρtr : ρ.trace = 1) : Qz M ρ (fun _ => none) = 1 := by
  rw [← trace_tau M ρ ∅ _ (by simp), ← ρtr]
  have : tau M ρ ∅ (fun _ => none) = red (rs ∅) (wt Finset.univ (E M fun _ => none)) ρ := by
    unfold tau; rw [Finset.sdiff_empty]
  rw [this]
  have hw : ∀ a b : Qubits n, wt Finset.univ (E M fun _ => none) b a = if a = b then 1 else 0 := by
    intro a b
    have := wt_union ∅ Finset.univ (E M fun _ => none) (Finset.disjoint_empty_left _)
      (fun k _ => rfl) a b
    rw [Finset.empty_union] at this
    rw [this]
    have h0 : wt ∅ (E M fun _ => none) b a = 1 := by simp [wt]
    rw [h0]
    simp only [Finset.mem_univ, forall_const, ← funext_iff]
  have : IsEmpty ↥(∅ : Finset (Fin n)) := ⟨fun k => Finset.notMem_empty _ k.2⟩
  have : Unique (↥(∅ : Finset (Fin n)) → Fin 2) :=
    ⟨⟨fun k => isEmptyElim k⟩, fun f => funext fun k => isEmptyElim k⟩
  have e : ∀ a : Qubits n, rs ∅ a = default := fun a => Subsingleton.elim _ _
  have e2 : ∀ (a : Qubits n) (s : ↥(∅ : Finset (Fin n)) → Fin 2), (rs ∅ a = s) = True :=
    fun a s => eq_true (Subsingleton.elim _ _)
  simp only [Matrix.trace, Matrix.diag_apply, red, Matrix.of_apply, e2, and_self, if_true, hw,
    Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem sum_qz (hM : ∑ u, M u = 1) (ρtr : ρ.trace = 1) (S : Finset (Fin n)) :
    ∑ z ∈ Z S, qz M ρ z = 1 := by
  have h : ∑ z ∈ Z S, Qz M ρ z = 1 := by
    have e : ∀ z : Fin n → Option (Fin t), Qz M ρ z = (tau M ρ ∅ z).trace :=
      fun z => (trace_tau M ρ ∅ z (by simp)).symm
    simp only [e]
    rw [← Matrix.trace_sum, sum_tau M ρ hM ∅ S (Finset.disjoint_empty_left _), ← e,
      Q_none M ρ ρtr]
  unfold qz
  rw [← Complex.re_sum, h, Complex.one_re]

theorem tau_insert (A : Finset (Fin n)) (i : Fin n) (z : Fin n → Option (Fin t))
    (x y : ↥(insert i A) → Fin 2) :
    tau M ρ (insert i A) z x y = tau2 M ρ A i z
      (fun k => x ⟨k.1, Finset.mem_insert_of_mem k.2⟩, x ⟨i, Finset.mem_insert_self _ _⟩)
      (fun k => y ⟨k.1, Finset.mem_insert_of_mem k.2⟩, y ⟨i, Finset.mem_insert_self _ _⟩) := by
  have h : ∀ (a : Qubits n) (x : ↥(insert i A) → Fin 2),
      rs (insert i A) a = x ↔ (rs A a, a i)
        = (fun k => x ⟨k.1, Finset.mem_insert_of_mem k.2⟩, x ⟨i, Finset.mem_insert_self _ _⟩) := by
    intro a x
    rw [Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext ⟨k, hk⟩
      rcases Finset.mem_insert.mp hk with e | e
      · subst e; exact h2
      · exact congrFun h1 ⟨k, e⟩
  exact red_one _ _ _ _ _ _ _ _ _ fun a b => by simp only [h]

theorem siteMarg_tau (J : Finset (Fin n)) (z : Fin n → Option (Fin t)) (hz : ∀ k ∈ J, z k = none)
    (i : J) : siteMarg i (tau M ρ J z) = sg M ρ i.1 z := by
  ext u v
  simp only [siteMarg, marg, submatrix_apply, Matrix.of_apply]
  refine red_sum _ _ _ _ _ _ _ _ _ fun a b => ?_
  have hu : Finset.univ \ {i.1} = (Finset.univ \ J) ∪ J.erase i.1 := by
    ext k
    by_cases h : k = i.1
    · subst h; simp
    · by_cases h' : k ∈ J <;> simp [h, h']
  have hd : Disjoint (Finset.univ \ J) (J.erase i.1) :=
    Finset.disjoint_of_subset_right (Finset.erase_subset _ _) Finset.sdiff_disjoint
  rw [hu, wt_union _ _ _ hd (fun k hk => by simp [E, hz k (Finset.mem_of_mem_erase hk)])]
  have char : ∀ (a : Qubits n) (u : Fin 2) (w : {s : J // ¬ s = i} → Fin 2),
      rs J a = (fun s => if h : s = i then u else w ⟨s, h⟩) ↔
        a i.1 = u ∧ (fun s : {s : J // ¬ s = i} => a s.1.1) = w := by
    intro a u w
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrFun h i
        simpa [rs] using this
      · funext s
        have := congrFun h s.1
        simpa [rs, s.2] using this
    · rintro ⟨h1, h2⟩
      funext s
      by_cases e : s = i
      · subst e; simpa [rs] using h1
      · rw [dif_neg e]
        exact congrFun h2 ⟨s, e⟩
  have key : (∀ k ∈ J.erase i.1, a k = b k) ↔
      (fun s : {s : J // ¬ s = i} => a s.1.1) = (fun s => b s.1.1) := by
    rw [funext_iff]
    constructor
    · intro h s
      refine h _ (Finset.mem_erase.mpr ⟨fun e => s.2 (Subtype.ext e), s.1.2⟩)
    · intro h k hk
      rw [Finset.mem_erase] at hk
      exact h ⟨⟨k, hk.2⟩, fun e => hk.1 (congrArg Subtype.val e)⟩
  simp only [char, key]
  rw [Finset.sum_eq_single (fun s : {s : J // ¬ s = i} => a s.1.1)]
  · by_cases h : (fun s : {s : J // ¬ s = i} => a s.1.1) = (fun s => b s.1.1)
    · simp [← h]
    · simp [h, Ne.symm h]
  · intro s _ hs
    rw [if_neg]
    rintro ⟨⟨_, h⟩, _⟩
    exact hs h.symm
  · simp

theorem marg_eq_tau (I : Finset (Fin n)) :
    marg (fun i => i ∈ I) ρ = tau M ρ I (fun _ => none) := by
  ext x y
  simp only [marg, tau, red, Matrix.of_apply]
  set e := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I) (fun _ => Fin 2)).symm with he
  have ev : ∀ (a : {i // i ∈ I} → Fin 2) (c : {i // i ∉ I} → Fin 2),
      e (a, c) = fun s => if h : s ∈ I then a ⟨s, h⟩ else c ⟨s, h⟩ := by
    intro a c; funext s; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply]
  have r1 : ∀ (a : {i // i ∈ I} → Fin 2) c, rs I (e (a, c)) = a := by
    intro a c; funext k; simp [rs, ev, k.2]
  have wte : ∀ (a b : {i // i ∈ I} → Fin 2) c d,
      wt (Finset.univ \ I) (E M fun _ => none) (e (b, d)) (e (a, c))
        = if c = d then 1 else 0 := by
    intro a b c d
    have := wt_union (n := n) ∅ (Finset.univ \ I) (E M fun _ => none)
      (Finset.disjoint_empty_left _) (fun k _ => rfl) (e (a, c)) (e (b, d))
    rw [Finset.empty_union] at this
    rw [this]
    have : (∀ k ∈ Finset.univ \ I, e (a, c) k = e (b, d) k) ↔ c = d := by
      rw [funext_iff]
      constructor
      · intro h k
        have := h k.1 (by simp [k.2])
        simpa [ev, k.2] using this
      · intro h k hk
        have hk' : k ∉ I := (Finset.mem_sdiff.mp hk).2
        simp [ev, hk', h]
    simp only [this]
    simp [wt]
  symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [r1, and_self, if_true, wte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
      simp only [ev]
    · intro b _ hb
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [r1, hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun b _ => ?_
    simp [r1, ha]
  · simp

end QPSpinProfile.Dev.L22Q
end

section
set_option autoImplicit false

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace QPSpinProfile.Dev.L22

open QPSpinProfile WildeQIT QPSpinProfile.Dev.L22M QPSpinProfile.Dev.L22Q

theorem tn_nn {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) : 0 ≤ traceNorm X := by
  unfold traceNorm
  exact (Complex.nonneg_iff.mp (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.trace_nonneg).1

/-! ### tensor products of one-qubit operators -/

def tens {ι : Type} [Fintype ι] (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ k, f k (x k) (y k)

theorem tens_psd {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ k, (f k).PosSemidef) : (tens f).PosSemidef := by
  have key : ∀ s : Finset ι, (Matrix.of fun x y : ι → Fin 2 =>
      ∏ k ∈ s, f k (x k) (y k)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (Matrix.of fun x y : ι → Fin 2 => ∏ k ∈ (∅ : Finset ι), f k (x k) (y k))
          = vecMulVec (fun _ => 1) (star fun _ => 1) := by
        ext b a; simp [vecMulVec_apply]
      rw [this]; exact posSemidef_vecMulVec_self_star _
    | insert k s hk ih =>
      have : (Matrix.of fun x y : ι → Fin 2 => ∏ j ∈ insert k s, f j (x j) (y j))
          = (f k).submatrix (fun x : ι → Fin 2 => x k) (fun y => y k)
            ⊙ (Matrix.of fun x y : ι → Fin 2 => ∏ j ∈ s, f j (x j) (y j)) := by
        ext x y; simp [Finset.prod_insert hk]
      rw [this]
      exact ((hf k).submatrix _).hadamard ih
  exact key Finset.univ

theorem tens_trace {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (tens f).trace = ∏ k, (f k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tens, Matrix.of_apply]
  rw [Fintype.prod_sum]

theorem tens_hull {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ k, (f k).PosSemidef) (ht : ∀ k, (f k).trace = 1) :
    tens f ∈ convexHull ℝ (prodStatesOn ι) := by
  have hh := fun k => (hf k).isHermitian
  set U : ι → Matrix (Fin 2) (Fin 2) ℂ := fun k => ((hh k).eigenvectorUnitary : Matrix _ _ ℂ)
    with hU
  set l : ι → Fin 2 → ℝ := fun k => (hh k).eigenvalues with hl
  have l0 : ∀ k j, 0 ≤ l k j := fun k j => (hf k).eigenvalues_nonneg j
  have l1 : ∀ k, ∑ j, l k j = 1 := by
    intro k
    rw [← trace_eig (f k) (hh k), ht, Complex.one_re]
  have ent : ∀ k a b, f k a b = ∑ j, (l k j : ℂ) * (U k a j * star (U k b j)) := by
    intro k a b
    have : f k = U k * diagonal (fun i => ((l k i : ℝ) : ℂ)) * star (U k) :=
      QPSpinProfile.Dev.TN.S_eq (f k) (hh k)
    conv_lhs => rw [this]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, star_apply]
    ring
  have unit : ∀ k j, ∑ a, ‖U k a j‖ ^ 2 = 1 := by
    intro k j
    have h : star (U k) * U k = 1 := Unitary.coe_star_mul_self _
    have := congrArg Complex.re (congrFun (congrFun h j) j)
    rw [Matrix.mul_apply, Complex.re_sum, one_apply_eq, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  set V : (ι → Fin 2) → Matrix (ι → Fin 2) (ι → Fin 2) ℂ := fun c =>
    vecMulVec (fun x => ∏ k, U k (x k) (c k)) (star fun x => ∏ k, U k (x k) (c k)) with hV
  have e : tens f = ∑ c : ι → Fin 2, (∏ k, l k (c k)) • V c := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [tens, Matrix.of_apply, ent]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hV, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, star_prod,
      Complex.real_smul, Complex.ofReal_prod, Finset.prod_mul_distrib]
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun c _ => Finset.prod_nonneg fun k _ => l0 _ _) ?_ ?_
  · rw [← Fintype.prod_sum (fun k j => l k j)]
    exact Finset.prod_eq_one fun k _ => l1 k
  · intro c _
    exact subset_convexHull ℝ _ ⟨fun k a => U k a (c k), fun k => unit k (c k), rfl⟩

/-- marginal of a tensor product -/
theorem marg_tens {n : ℕ} (J I : Finset (Fin n)) (hI : I ⊆ J)
    (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ht : ∀ k ∈ J, (f k).trace = 1) :
    (marg (fun s : J => s.1 ∈ I) (tens fun k : J => f k.1)).submatrix
        (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩)
      = tens (fun k : I => f k.1) := by
  ext x y
  simp only [submatrix_apply, marg, Matrix.of_apply, tens]
  have fac : ∀ w : {s : J // ¬ s.1 ∈ I} → Fin 2,
      (∏ k : J, f k.1 (if h : k.1 ∈ I then x ⟨k.1, h⟩ else w ⟨k, h⟩)
          (if h : k.1 ∈ I then y ⟨k.1, h⟩ else w ⟨k, h⟩))
        = (∏ k : I, f k.1 (x k) (y k)) * ∏ s : {s : J // ¬ s.1 ∈ I}, f s.1.1 (w s) (w s) := by
    intro w
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun s : J => s.1 ∈ I)]
    congr 1
    · refine Fintype.prod_equiv
        { toFun := fun s : {s : J // s.1 ∈ I} => (⟨s.1.1, s.2⟩ : I)
          invFun := fun k => ⟨⟨k.1, hI k.2⟩, k.2⟩
          left_inv := fun s => rfl
          right_inv := fun k => rfl } _ _ fun s => ?_
      simp [s.2]
    · refine Finset.prod_congr rfl fun s _ => ?_
      simp [s.2]
  simp only [fac]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (s : {s : J // ¬ s.1 ∈ I}) (a : Fin 2) =>
    f s.1.1 a a)]
  have : ∏ s : {s : J // ¬ s.1 ∈ I}, ∑ a, f s.1.1 a a = 1 :=
    Finset.prod_eq_one fun s _ => ht _ s.1.2
  rw [this, mul_one]

/-! ### the normalised states -/

variable {n t : ℕ} (M : Fin t → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Qubits n) (Qubits n) ℂ)

noncomputable def inv (z : Fin n → Option (Fin t)) : ℂ := (((qz M ρ z)⁻¹ : ℝ) : ℂ)

noncomputable def si (k : Fin n) (z : Fin n → Option (Fin t)) : Matrix (Fin 2) (Fin 2) ℂ :=
  inv M ρ z • sg M ρ k z

noncomputable def rn (A : Finset (Fin n)) (z : Fin n → Option (Fin t)) :
    Matrix (A → Fin 2) (A → Fin 2) ℂ := inv M ρ z • tau M ρ A z

noncomputable def xi (A : Finset (Fin n)) (i : Fin n) (z : Fin n → Option (Fin t)) :
    Matrix ((A → Fin 2) × Fin 2) ((A → Fin 2) × Fin 2) ℂ :=
  inv M ρ z • tau2 M ρ A i z - (rn M ρ A z) ⊗ₖ (si M ρ i z)

noncomputable def Dl (A : Finset (Fin n)) (i : Fin n) (z : Fin n → Option (Fin t)) : ℝ :=
  traceNorm (xi M ρ A i z)

noncomputable def g (A : Finset (Fin n)) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  ∑ z ∈ Z S, qz M ρ z * Dl M ρ A i z ^ 2

noncomputable def hh (A S : Finset (Fin n)) : ℝ := ∑ z ∈ Z S, Phi (tau M ρ A z)

noncomputable def FF (S I : Finset (Fin n)) : ℝ :=
  ∑ z ∈ Z S, qz M ρ z * traceNorm (rn M ρ I z - tens (fun k : I => si M ρ k.1 z)) ^ 2

section
variable (hM : ∀ u, (M u).PosSemidef) (hM1 : ∑ u, M u = 1) (hρ : ρ.PosSemidef) (ρtr : ρ.trace = 1)
include hM hρ

theorem inv_psd {m : Type} [Fintype m] [DecidableEq m] (z : Fin n → Option (Fin t))
    (X : Matrix m m ℂ) (hX : X.PosSemidef) : (inv M ρ z • X).PosSemidef :=
  psd_smul_real X hX _ (inv_nonneg.mpr (qz_eq M ρ hM hρ z).2)

theorem tau_zero (A : Finset (Fin n)) (z : Fin n → Option (Fin t)) (hz : ∀ k ∈ A, z k = none)
    (hq : qz M ρ z = 0) : tau M ρ A z = 0 := by
  refine (tau_psd M ρ hM hρ A z).trace_eq_zero_iff.mp ?_
  rw [trace_tau M ρ A z hz, (qz_eq M ρ hM hρ z).1, hq, Complex.ofReal_zero]

theorem q_smul_rn (A : Finset (Fin n)) (z : Fin n → Option (Fin t)) (hz : ∀ k ∈ A, z k = none) :
    (qz M ρ z : ℂ) • rn M ρ A z = tau M ρ A z := by
  by_cases hq : qz M ρ z = 0
  · rw [tau_zero M ρ hM hρ A z hz hq, hq]; simp
  · unfold rn inv
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq, Complex.ofReal_one, one_smul]

theorem si_trace (k : Fin n) (z : Fin n → Option (Fin t)) (hz : z k = none)
    (hq : qz M ρ z ≠ 0) : (si M ρ k z).trace = 1 := by
  unfold si inv
  rw [trace_smul, trace_sg M ρ k z hz, (qz_eq M ρ hM hρ z).1, smul_eq_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hq, Complex.ofReal_one]

theorem si_psd (k : Fin n) (z : Fin n → Option (Fin t)) : (si M ρ k z).PosSemidef :=
  inv_psd M ρ hM hρ z _ (sg_psd M ρ hM hρ k z)

theorem rn_psd (A : Finset (Fin n)) (z : Fin n → Option (Fin t)) : (rn M ρ A z).PosSemidef :=
  inv_psd M ρ hM hρ z _ (tau_psd M ρ hM hρ A z)

theorem xi_herm (A : Finset (Fin n)) (i : Fin n) (z : Fin n → Option (Fin t)) :
    (xi M ρ A i z).IsHermitian :=
  (inv_psd M ρ hM hρ z _ (tau2_psd M ρ hM hρ A i z)).isHermitian.sub
    (herm_kron _ (rn_psd M ρ hM hρ A z).isHermitian _ (si_psd M ρ hM hρ i z).isHermitian)

include hM1

theorem step (κ : ℝ) (hκ : SatisfiesDistortion M κ) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (z : Fin n → Option (Fin t)) (hzi : z i = none) (hz : ∀ k ∈ A, z k = none) :
    qz M ρ z * Dl M ρ A i z ^ 2 ≤ 4 * κ ^ 2 *
      (Phi (tau M ρ A z) - ∑ u, Phi (tau M ρ A (Function.update z i (some u)))) := by
  set τ : Fin t → Matrix (A → Fin 2) (A → Fin 2) ℂ :=
    fun u => tau M ρ A (Function.update z i (some u)) with hτ
  set qu : Fin t → ℝ := fun u => qz M ρ (Function.update z i (some u)) with hqu
  set q := qz M ρ z with hq
  have hzu : ∀ u, ∀ k ∈ A, Function.update z i (some u) k = none := by
    intro u k hk
    rw [Function.update_of_ne (fun e : k = i => hi (e ▸ hk))]
    exact hz k hk
  have τp : ∀ u, (τ u).PosSemidef := fun u => tau_psd M ρ hM hρ _ _
  have τtr : ∀ u, ((τ u).trace).re = qu u := by
    intro u
    simp only [hτ, hqu]
    rw [trace_tau M ρ A _ (hzu u)]
    rfl
  have στ : tau M ρ A z = ∑ u, τ u := (tau_eff_sum M ρ hM1 A i hi z hzi).symm
  have σtr : ((tau M ρ A z).trace).re = q := by rw [trace_tau M ρ A z hz]; rfl
  have sumq : ∑ u, qu u = q := by
    rw [← σtr, στ, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun u _ => (τtr u).symm
  have q0 : ∀ u, 0 ≤ qu u := fun u => (qz_eq M ρ hM hρ _).2
  have gap := entropy_gap τ τp (tau M ρ A z) στ
  simp only [τtr, σtr] at gap
  set d : Fin t → ℝ := fun u => traceNorm ((((qu u)⁻¹ : ℝ) : ℂ) • τ u
    - (((q⁻¹ : ℝ)) : ℂ) • tau M ρ A z) with hd
  change ∑ u, qu u * d u ^ 2 ≤ 4 * (Phi (tau M ρ A z) - ∑ u, Phi (τ u)) at gap
  change q * Dl M ρ A i z ^ 2 ≤ 4 * κ ^ 2 * (Phi (tau M ρ A z) - ∑ u, Phi (τ u))
  have gap0 : 0 ≤ ∑ u, qu u * d u ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (q0 u) (sq_nonneg _)
  rcases eq_or_lt_of_le (show 0 ≤ q from (qz_eq M ρ hM hρ z).2) with h0 | h0
  · rw [← h0, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  set B : Fin t → Matrix (A → Fin 2) (A → Fin 2) ℂ := fun u =>
    (((q⁻¹ : ℝ)) : ℂ) • τ u - (((q⁻¹ * (q⁻¹ * qu u) : ℝ)) : ℂ) • tau M ρ A z with hB
  have Bh : ∀ u, (B u).IsHermitian := fun u =>
    (herm_smul_real _ (τp u).isHermitian _).sub
      (herm_smul_real _ (tau_psd M ρ hM hρ A z).isHermitian _)
  have block : ∀ r u r' u', DeFinettiSDP.Hierarchy.measB M (xi M ρ A i z) (r, u) (r', u')
      = if u = u' then B u r r' else 0 := by
    intro r u r' u'
    simp only [DeFinettiSDP.Hierarchy.measB, Matrix.of_apply]
    refine if_congr Iff.rfl ?_ rfl
    have msg : ∑ b, ∑ b', M u b' b * sg M ρ i z b b' = (qu u : ℂ) := by
      have e : ∀ b b', sg M ρ i z b b' = ∑ x, tau2 M ρ A i z (x, b) (x, b') :=
        fun b b' => (tau2_trL M ρ A i hi z hz b b').symm
      have h1 : ∑ b, ∑ b', M u b' b * sg M ρ i z b b' = (τ u).trace := by
        simp only [e, Finset.mul_sum, Matrix.trace, Matrix.diag_apply, hτ,
          ← tau2_meas M ρ A i hi z u]
        rw [eq_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      rw [h1, trace_tau M ρ A _ (hzu u)]
      exact (qz_eq M ρ hM hρ _).1
    have m2 : ∑ b, ∑ b', M u b' b * tau2 M ρ A i z (r, b) (r', b') = τ u r r' :=
      tau2_meas M ρ A i hi z u r r'
    have e1 : ∀ b b', M u b' b * xi M ρ A i z (r, b) (r', b')
        = inv M ρ z * (M u b' b * tau2 M ρ A i z (r, b) (r', b'))
          - (inv M ρ z * tau M ρ A z r r' * inv M ρ z) * (M u b' b * sg M ρ i z b b') := by
      intro b b'
      simp only [xi, rn, si, Matrix.sub_apply, Matrix.smul_apply, kronecker_apply, smul_eq_mul]
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [m2, msg]
    simp only [hB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, inv, ← hq]
    push_cast
    ring
  set p : Fin t → ℝ := fun u => qu u / q with hp
  have Bn : ∀ u, traceNorm (B u) ≤ p u * d u := by
    intro u
    rcases eq_or_lt_of_le (q0 u) with hu | hu
    · have τ0 : τ u = 0 := tau_zero M ρ hM hρ A _ (hzu u) hu.symm
      have : B u = 0 := by
        simp only [hB, τ0, ← hu]; simp
      rw [this]
      refine tn_zero.trans ?_
      simp [hp, ← hu]
    · have : B u = ((p u : ℝ) : ℂ) • ((((qu u)⁻¹ : ℝ) : ℂ) • τ u
          - (((q⁻¹ : ℝ)) : ℂ) • tau M ρ A z) := by
        rw [smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have a1 : p u * (qu u)⁻¹ = q⁻¹ := by
          simp only [hp]; field_simp
        have a2 : p u * q⁻¹ = q⁻¹ * (q⁻¹ * qu u) := by
          simp only [hp]; field_simp
        rw [a1, a2]
      rw [this]
      exact tn_smul _ ((herm_smul_real _ (τp u).isHermitian _).sub
        (herm_smul_real _ (tau_psd M ρ hM hρ A z).isHermitian _)) _ (div_nonneg (q0 u) h0.le)
  have p0 : ∀ u, 0 ≤ p u := fun u => div_nonneg (q0 u) h0.le
  have p1 : ∑ u, p u = 1 := by
    simp only [hp]
    rw [← Finset.sum_div, sumq, div_self h0.ne']
  have dist := hκ (A → Fin 2) (xi M ρ A i z) (xi_herm M ρ hM hρ A i z)
  have blk := tn_block B Bh _ block
  have le1 : Dl M ρ A i z ≤ |κ| * ∑ u, p u * d u := by
    refine dist.trans (le_trans (mul_le_mul_of_nonneg_right (le_abs_self κ) (tn_nn _)) ?_)
    exact mul_le_mul_of_nonneg_left (blk.trans (Finset.sum_le_sum fun u _ => Bn u)) (abs_nonneg _)
  have jen : (∑ u, p u * d u) ^ 2 ≤ ∑ u, p u * d u ^ 2 :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ p d (fun u _ => p0 u) p1
      (fun u _ => tn_nn _) 2
  have le2 : Dl M ρ A i z ^ 2 ≤ κ ^ 2 * ∑ u, p u * d u ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ Dl M ρ A i z from tn_nn _) le1 2
    rw [mul_pow, sq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left jen (sq_nonneg _))
  have e3 : q * (κ ^ 2 * ∑ u, p u * d u ^ 2) = κ ^ 2 * ∑ u, qu u * d u ^ 2 := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hp]; field_simp
  calc q * Dl M ρ A i z ^ 2 ≤ q * (κ ^ 2 * ∑ u, p u * d u ^ 2) :=
        mul_le_mul_of_nonneg_left le2 h0.le
    _ = κ ^ 2 * ∑ u, qu u * d u ^ 2 := e3
    _ ≤ κ ^ 2 * (4 * (Phi (tau M ρ A z) - ∑ u, Phi (τ u))) :=
        mul_le_mul_of_nonneg_left gap (sq_nonneg _)
    _ = 4 * κ ^ 2 * (Phi (tau M ρ A z) - ∑ u, Phi (τ u)) := by ring

theorem g_le (κ : ℝ) (hκ : SatisfiesDistortion M κ) (A S : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (hiS : i ∉ S) (hd : Disjoint A S) :
    g M ρ A i S ≤ 4 * κ ^ 2 * (hh M ρ A S - hh M ρ A (insert i S)) := by
  unfold g hh
  rw [sum_Z_insert S i hiS, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mem_Z] at hz
  exact step M ρ hM hM1 hρ κ hκ A i hi z (hz.2 i hiS)
    fun k hk => hz.2 k (Finset.disjoint_left.mp hd hk)

omit hM1 in
theorem hh_nonneg (A S : Finset (Fin n)) : 0 ≤ hh M ρ A S :=
  Finset.sum_nonneg fun z _ => (Phi_bounds _ (tau_psd M ρ hM hρ A z)).1

omit hM1 in
include ρtr in
theorem hh_empty (A : Finset (Fin n)) : hh M ρ A ∅ ≤ A.card := by
  unfold hh
  rw [Z_empty, Finset.sum_singleton]
  refine (Phi_bounds _ (tau_psd M ρ hM hρ A _)).2.trans ?_
  rw [trace_tau M ρ A _ (fun _ _ => rfl), Q_none M ρ ρtr, Complex.one_re, one_mul]
  have : Fintype.card (A → Fin 2) = 2 ^ A.card := by simp
  rw [this]
  push_cast
  rw [Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

end

/-! ### telescoping -/

def ex (I : Finset (Fin n)) (x : I → Fin 2) : Qubits n :=
  fun k => if h : k ∈ I then x ⟨k, h⟩ else 0

noncomputable def X (I A : Finset (Fin n)) (z : Fin n → Option (Fin t)) :
    Matrix (I → Fin 2) (I → Fin 2) ℂ :=
  Matrix.of fun x y => rn M ρ A z (rs A (ex I x)) (rs A (ex I y)) *
    ∏ k ∈ I \ A, si M ρ k z (ex I x k) (ex I y k)

def split (I A : Finset (Fin n)) (i : Fin n) (hA : A ⊆ I) (hiI : i ∈ I) (hiA : i ∉ A) :
    (I → Fin 2) ≃ ((A → Fin 2) × Fin 2) × (↥(I \ insert i A) → Fin 2) where
  toFun x := ((rs A (ex I x), ex I x i), fun k => ex I x k.1)
  invFun p := fun k => if h : k.1 ∈ A then p.1.1 ⟨k.1, h⟩ else
    if h' : k.1 = i then p.1.2 else p.2 ⟨k.1, by
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or]; exact ⟨k.2, h', h⟩⟩
  left_inv x := by
    funext k
    by_cases h : k.1 ∈ A
    · simp [h, rs, ex, hA h]
    · by_cases h' : k.1 = i
      · simp only [dif_neg h, dif_pos h', ex, dif_pos hiI]
        exact congrArg x (Subtype.ext h'.symm)
      · simp [h, h', ex, k.2]
  right_inv p := by
    obtain ⟨⟨a, b⟩, c⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext k
      simp [rs, ex, hA k.2, k.2]
    · simp [ex, hiI, hiA]
    · funext ⟨k, hk⟩
      have hk' := hk
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hk'
      simp [ex, hk'.1, hk'.2.1, hk'.2.2]

theorem X_step (hM : ∀ u, (M u).PosSemidef) (hρ : ρ.PosSemidef) (I A : Finset (Fin n)) (i : Fin n)
    (hA : A ⊆ I) (hiI : i ∈ I) (hiA : i ∉ A) (z : Fin n → Option (Fin t))
    (hz : ∀ k ∈ I, z k = none) (hq : qz M ρ z ≠ 0) :
    (X M ρ I (insert i A) z - X M ρ I A z).IsHermitian ∧
      traceNorm (X M ρ I (insert i A) z - X M ρ I A z) ≤ Dl M ρ A i z := by
  set D := tens (fun k : ↥(I \ insert i A) => si M ρ k.1 z) with hD
  have Dp : D.PosSemidef := tens_psd _ fun k => si_psd M ρ hM hρ _ _
  have Dt : D.trace = 1 := by
    rw [hD, tens_trace]
    exact Finset.prod_eq_one fun k _ =>
      si_trace M ρ hM hρ _ _ (hz _ (Finset.mem_sdiff.mp k.2).1) hq
  have e : X M ρ I (insert i A) z - X M ρ I A z
      = ((xi M ρ A i z) ⊗ₖ D).submatrix (split I A i hA hiI hiA) (split I A i hA hiI hiA) := by
    ext x y
    have prodD : ∏ k ∈ I \ insert i A, si M ρ k z (ex I x k) (ex I y k)
        = D (fun k => ex I x k.1) (fun k => ex I y k.1) := by
      simp only [hD, tens, Matrix.of_apply]
      exact (Finset.prod_coe_sort _ (fun k => si M ρ k z (ex I x k) (ex I y k))).symm
    have sd : I \ A = insert i (I \ insert i A) := by
      ext k
      by_cases h : k = i
      · subst h; simp [hiI, hiA]
      · simp [h]
    have P2 : ∏ k ∈ I \ A, si M ρ k z (ex I x k) (ex I y k)
        = si M ρ i z (ex I x i) (ex I y i) * D (fun k => ex I x k.1) (fun k => ex I y k.1) := by
      rw [sd, Finset.prod_insert (by simp), prodD]
    have R : rn M ρ (insert i A) z (rs (insert i A) (ex I x)) (rs (insert i A) (ex I y))
        = inv M ρ z * tau2 M ρ A i z (rs A (ex I x), ex I x i) (rs A (ex I y), ex I y i) := by
      simp only [rn, Matrix.smul_apply, smul_eq_mul, tau_insert]
      rfl
    simp only [X, Matrix.sub_apply, Matrix.of_apply, submatrix_apply, kronecker_apply]
    rw [R, prodD, P2]
    simp only [split, Equiv.coe_fn_mk, xi, Matrix.sub_apply, Matrix.smul_apply, kronecker_apply,
      smul_eq_mul]
    ring
  have xh := xi_herm M ρ hM hρ A i z
  have kh := herm_kron _ xh _ Dp.isHermitian
  rw [e]
  exact ⟨kh.submatrix _, (tn_submatrix _ kh _).trans (tn_kron _ xh D Dp Dt)⟩

theorem X_empty (hM : ∀ u, (M u).PosSemidef) (hρ : ρ.PosSemidef) (I : Finset (Fin n))
    (z : Fin n → Option (Fin t)) (hq : qz M ρ z ≠ 0) :
    X M ρ I ∅ z = tens (fun k : I => si M ρ k.1 z) := by
  ext x y
  have : IsEmpty ↥(∅ : Finset (Fin n)) := ⟨fun k => Finset.notMem_empty _ k.2⟩
  have : Unique (↥(∅ : Finset (Fin n)) → Fin 2) :=
    ⟨⟨fun k => isEmptyElim k⟩, fun f => funext fun k => isEmptyElim k⟩
  have r : rn M ρ ∅ z (rs ∅ (ex I x)) (rs ∅ (ex I y)) = 1 := by
    have h1 : (rn M ρ ∅ z).trace = 1 := by
      unfold rn inv
      rw [trace_smul, trace_tau M ρ ∅ z (by simp), (qz_eq M ρ hM hρ z).1, smul_eq_mul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hq, Complex.ofReal_one]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at h1
    rw [Subsingleton.elim (rs ∅ (ex I x)) default, Subsingleton.elim (rs ∅ (ex I y)) default]
    exact h1
  simp only [X, Matrix.of_apply, r, one_mul, Finset.sdiff_empty, tens]
  rw [← Finset.prod_coe_sort I (fun k => si M ρ k z (ex I x k) (ex I y k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [ex, k.2]

theorem X_full (I : Finset (Fin n)) (z : Fin n → Option (Fin t)) :
    X M ρ I I z = rn M ρ I z := by
  ext x y
  have : ∀ x : I → Fin 2, rs I (ex I x) = x := by
    intro x; funext k; simp [rs, ex, k.2]
  simp [X, this]

/-! ### averaging over orderings -/

def At (π : Equiv.Perm (Fin n)) (s : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val < s)).image π

def Sm (p : ℕ) (π : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => p ≤ k.val ∧ k.val < p + m)).image π

theorem mem_At (π : Equiv.Perm (Fin n)) (s : ℕ) (x : Fin n) :
    x ∈ At π s ↔ (π.symm x).val < s := by
  simp only [At, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩; simpa using hk
  · intro h; exact ⟨_, h, π.apply_symm_apply x⟩

theorem mem_Sm (p : ℕ) (π : Equiv.Perm (Fin n)) (m : ℕ) (x : Fin n) :
    x ∈ Sm p π m ↔ p ≤ (π.symm x).val ∧ (π.symm x).val < p + m := by
  simp only [Sm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩; simpa using hk
  · intro h; exact ⟨_, h, π.apply_symm_apply x⟩

theorem At_succ (π : Equiv.Perm (Fin n)) (s : ℕ) (hs : s < n) :
    At π (s + 1) = insert (π ⟨s, hs⟩) (At π s) := by
  ext x
  rw [Finset.mem_insert, mem_At, mem_At, ← π.symm_apply_eq, Fin.ext_iff]
  simp only
  omega

theorem card_At (π : Equiv.Perm (Fin n)) (s : ℕ) (hs : s ≤ n) : (At π s).card = s := by
  induction s with
  | zero => simp [At]
  | succ s ih =>
    rw [At_succ π s (by omega), Finset.card_insert_of_notMem, ih (by omega)]
    rw [mem_At]
    simp

theorem card_Sm (p : ℕ) (π : Equiv.Perm (Fin n)) (m : ℕ) (h : p + m ≤ n) :
    (Sm p π m).card = m := by
  have : Sm p π m = At π (p + m) \ At π p := by
    ext x
    rw [Finset.mem_sdiff, mem_Sm, mem_At, mem_At]
    omega
  rw [this, Finset.card_sdiff_of_subset, card_At π _ h, card_At π _ (by omega)]
  · omega
  · intro x hx
    rw [mem_At] at hx ⊢
    omega

theorem disj (p : ℕ) (π : Equiv.Perm (Fin n)) (m s : ℕ) (hs : s ≤ p) :
    Disjoint (At π s) (Sm p π m) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_At] at h1
  rw [mem_Sm] at h2
  omega

theorem shift (p : ℕ) (π : Equiv.Perm (Fin n)) (m s : ℕ) (hs : s < p) (h : p + m < n) :
    let σ := π * Equiv.swap (⟨s, by omega⟩ : Fin n) ⟨p + m, h⟩
    At σ s = At π s ∧ Sm p σ (m + 1) = insert (π ⟨s, by omega⟩) (Sm p π m) := by
  intro σ
  set a : Fin n := ⟨s, by omega⟩ with ha
  set b : Fin n := ⟨p + m, h⟩ with hb
  have av : a.val = s := rfl
  have bv : b.val = p + m := rfl
  have symm : ∀ x, σ.symm x = Equiv.swap a b (π.symm x) := by
    intro x
    rw [Equiv.symm_apply_eq]
    change x = π (Equiv.swap a b (Equiv.swap a b (π.symm x)))
    rw [Equiv.swap_apply_self, Equiv.apply_symm_apply]
  have val : ∀ k : Fin n, (k = a ∧ (Equiv.swap a b k).val = p + m) ∨
      (k = b ∧ (Equiv.swap a b k).val = s) ∨
      (k ≠ a ∧ k ≠ b ∧ (Equiv.swap a b k).val = k.val) := by
    intro k
    by_cases h1 : k = a
    · left; subst h1; exact ⟨rfl, by rw [Equiv.swap_apply_left]⟩
    by_cases h2 : k = b
    · right; left; subst h2; exact ⟨rfl, by rw [Equiv.swap_apply_right]⟩
    right; right
    exact ⟨h1, h2, by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
  constructor
  · ext x
    rw [mem_At, mem_At, symm]
    rcases val (π.symm x) with ⟨e, v⟩ | ⟨e, v⟩ | ⟨_, _, v⟩
    · rw [v, e, av]; omega
    · rw [v, e, bv]; omega
    · rw [v]
  · ext x
    rw [Finset.mem_insert, mem_Sm, mem_Sm, symm, ← π.symm_apply_eq]
    rcases val (π.symm x) with ⟨e, v⟩ | ⟨e, v⟩ | ⟨n1, n2, v⟩
    · rw [v]
      constructor
      · intro _; exact Or.inl e
      · intro _; omega
    · rw [v]
      constructor
      · intro hh; omega
      · rintro (hh | hh)
        · rw [e] at hh
          have := congrArg Fin.val hh
          rw [av, bv] at this
          omega
        · rw [e, bv] at hh; omega
    · rw [v]
      have : (π.symm x).val ≠ p + m := fun c => n2 (Fin.ext c)
      constructor
      · intro hh; right; omega
      · rintro (hh | hh)
        · exact absurd hh n1
        · omega

/-- Uniformity: averaging over orderings is averaging over disjoint pairs. -/
theorem sym_avg (p m : ℕ) (h : p + m ≤ n) (G : Finset (Fin n) → Finset (Fin n) → ℝ) (B : ℝ)
    (hG : ∑ π : Equiv.Perm (Fin n), G (Sm p π m) (At π p)
      ≤ B * Fintype.card (Equiv.Perm (Fin n))) :
    ∃ S : Finset (Fin n), S.card = m ∧
      ∑ I ∈ (Finset.univ \ S).powersetCard p, G S I ≤ B * ((n - m).choose p) := by
  set P := (Finset.univ : Finset (Fin n)).powersetCard m with hP
  set D : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    P.sigma (fun S => (Finset.univ \ S).powersetCard p) with hD
  set f : Equiv.Perm (Fin n) → Σ _ : Finset (Fin n), Finset (Fin n) :=
    fun π => ⟨Sm p π m, At π p⟩ with hf
  have maps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), f π ∈ D := by
    intro π _
    rw [hD, Finset.mem_sigma, hP, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, card_Sm p π m h⟩, ?_, card_At π p (by omega)⟩
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, Finset.disjoint_left.mp (disj p π m p le_rfl) hx⟩
  have surj : ∀ d ∈ D, ∃ π, f π = d := by
    rintro ⟨S, I⟩ hd
    rw [hD, Finset.mem_sigma, hP, Finset.mem_powersetCard, Finset.mem_powersetCard] at hd
    obtain ⟨⟨_, hS⟩, hI, hIc⟩ := hd
    simp only at hS hI hIc
    have hdis : ∀ x ∈ I, x ∉ S := fun x hx => (Finset.mem_sdiff.mp (hI hx)).2
    set c0 : Fin n → Fin 3 := fun k => if k.val < p then 0 else if k.val < p + m then 1 else 2
      with hc0
    set c : Fin n → Fin 3 := fun x => if x ∈ I then 0 else if x ∈ S then 1 else 2 with hc
    have e1 : Finset.univ.filter (fun k => c0 k = 0) = At (1 : Equiv.Perm (Fin n)) p := by
      ext k
      rw [Finset.mem_filter, mem_At]
      simp only [Finset.mem_univ, true_and, hc0, Equiv.Perm.one_symm, Equiv.Perm.one_apply]
      split_ifs <;> simp_all
    have e2 : Finset.univ.filter (fun k => c0 k = 1) = Sm p (1 : Equiv.Perm (Fin n)) m := by
      ext k
      rw [Finset.mem_filter, mem_Sm]
      simp only [Finset.mem_univ, true_and, hc0, Equiv.Perm.one_symm, Equiv.Perm.one_apply]
      split_ifs <;> simp_all
    have f1 : Finset.univ.filter (fun x => c x = 0) = I := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
      split_ifs <;> simp_all
    have f2 : Finset.univ.filter (fun x => c x = 1) = S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
      split_ifs with a b
      · simp [hdis x a]
      · simp [b]
      · simp [b]
    have cnt : ∀ (d : Fin n → Fin 3), (Finset.univ.filter (fun k => d k = 2)).card
        = n - (Finset.univ.filter (fun k => d k = 0)).card
          - (Finset.univ.filter (fun k => d k = 1)).card := by
      intro d
      have := Finset.card_eq_sum_card_fiberwise (f := d) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at this
      omega
    have cards : ∀ col : Fin 3, Fintype.card {k // c0 k = col} = Fintype.card {x // c x = col} := by
      have a0 : (Finset.univ.filter (fun k => c0 k = 0)).card
          = (Finset.univ.filter (fun x => c x = 0)).card := by
        rw [e1, f1, card_At _ _ (by omega), hIc]
      have a1 : (Finset.univ.filter (fun k => c0 k = 1)).card
          = (Finset.univ.filter (fun x => c x = 1)).card := by
        rw [e2, f2, card_Sm _ _ _ h, hS]
      intro col
      rw [Fintype.card_subtype, Fintype.card_subtype]
      fin_cases col
      · exact a0
      · exact a1
      · change (Finset.univ.filter (fun k => c0 k = 2)).card
          = (Finset.univ.filter (fun x => c x = 2)).card
        rw [cnt, cnt, a0, a1]
    set π : Equiv.Perm (Fin n) :=
      Equiv.ofFiberEquiv (f := c0) (g := c) (fun col => Fintype.equivOfCardEq (cards col)) with hπ
    have key : ∀ k, c (π k) = c0 k := fun k => Equiv.ofFiberEquiv_map _ k
    have key' : ∀ x, c0 (π.symm x) = c x := fun x => by
      rw [← key, π.apply_symm_apply]
    refine ⟨π, ?_⟩
    have g1 : Sm p π m = S := by
      ext x
      have : x ∈ S ↔ c x = 1 := by
        conv_lhs => rw [← f2]
        simp
      rw [this, ← key', mem_Sm]
      simp only [hc0]
      split_ifs <;> simp <;> omega
    have g2 : At π p = I := by
      ext x
      have : x ∈ I ↔ c x = 0 := by
        conv_lhs => rw [← f1]
        simp
      rw [this, ← key', mem_At]
      simp only [hc0]
      split_ifs <;> simp <;> omega
    simp only [hf, g1, g2]
  -- all fibres have the same size
  have fib : ∀ d1 ∈ D, ∀ d2 ∈ D, (Finset.univ.filter (fun π => f π = d1)).card
      = (Finset.univ.filter (fun π => f π = d2)).card := by
    intro d1 h1 d2 h2
    obtain ⟨π1, e1⟩ := surj d1 h1
    obtain ⟨π2, e2⟩ := surj d2 h2
    have act : ∀ (σ π : Equiv.Perm (Fin n)),
        f (σ * π) = ⟨(f π).1.image σ, (f π).2.image σ⟩ := by
      intro σ π
      have : ((σ * π : Equiv.Perm (Fin n)) : Fin n → Fin n) = σ ∘ π := rfl
      simp only [hf, Sm, At, Finset.image_image, this]
    set σ := π2 * π1⁻¹ with hσ
    have s12 : σ * π1 = π2 := by simp [hσ]
    have s21 : σ⁻¹ * π2 = π1 := by rw [← s12]; simp
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [act, hπ.2, ← e1, ← act, s12, e2]
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨σ⁻¹ * π, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [act, hπ.2, ← e2, ← act, s21, e1]
  have hDne : D.Nonempty := ⟨f 1, maps 1 (Finset.mem_univ _)⟩
  obtain ⟨d0, hd0⟩ := hDne
  set N := (Finset.univ.filter (fun π => f π = d0)).card with hN
  have Npos : 0 < N := by
    obtain ⟨π, e⟩ := surj d0 hd0
    exact Finset.card_pos.mpr ⟨π, by simp [e]⟩
  have total : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = D.card * N := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := D) maps
    rw [Finset.card_univ] at this
    rw [this, Finset.sum_congr rfl fun d hd => fib d hd d0 hd0, Finset.sum_const, smul_eq_mul]
    push_cast; rfl
  have sumG : ∑ π : Equiv.Perm (Fin n), G (Sm p π m) (At π p)
      = N * ∑ d ∈ D, G d.1 d.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : ∀ π ∈ Finset.univ.filter (fun π => f π = d), G (Sm p π m) (At π p) = G d.1 d.2 := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      rw [← hπ.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, fib d hd d0 hd0]
  have le : ∑ d ∈ D, G d.1 d.2 ≤ B * D.card := by
    rw [sumG, total] at hG
    have : (N:ℝ) * ∑ d ∈ D, G d.1 d.2 ≤ N * (B * D.card) := hG.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this (by exact_mod_cast Npos)
  have cD : (D.card : ℝ) = P.card * ((n - m).choose p) := by
    have : D.card = P.card * (n - m).choose p := by
      rw [hD, Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hP, Finset.mem_powersetCard] at hS
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS.1, Finset.card_univ,
        Fintype.card_fin, hS.2]
    exact_mod_cast this
  have Pne : P.Nonempty := by
    rw [hP, Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]; omega
  have : ∑ S ∈ P, ∑ I ∈ (Finset.univ \ S).powersetCard p, G S I
      ≤ ∑ _S ∈ P, B * ((n - m).choose p) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have e : ∑ S ∈ P, ∑ I ∈ (Finset.univ \ S).powersetCard p, G S I = ∑ d ∈ D, G d.1 d.2 := by
      rw [hD, Finset.sum_sigma]
    rw [e]
    refine le.trans (le_of_eq ?_)
    rw [cD]; ring
  obtain ⟨S, hS, hle⟩ := Finset.exists_le_of_sum_le Pne this
  rw [hP, Finset.mem_powersetCard] at hS
  exact ⟨S, hS.2, hle⟩

section
variable (hM : ∀ u, (M u).PosSemidef) (hM1 : ∑ u, M u = 1) (hρ : ρ.PosSemidef) (ρtr : ρ.trace = 1)
include hM hρ

theorem F_le (p m : ℕ) (hpn : p ≤ n) (π : Equiv.Perm (Fin n)) :
    FF M ρ (Sm p π m) (At π p) ≤ p * ∑ s : Fin p,
      g M ρ (At π s) (π ⟨s.1, lt_of_lt_of_le s.2 hpn⟩) (Sm p π m) := by
  unfold FF g
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mem_Z] at hz
  have hzI : ∀ k ∈ At π p, z k = none := fun k hk =>
    hz.2 k (Finset.disjoint_left.mp (disj p π m p le_rfl) hk)
  rw [← Finset.mul_sum, mul_left_comm]
  by_cases hq : qz M ρ z = 0
  · simp [hq]
  refine mul_le_mul_of_nonneg_left ?_ (qz_eq M ρ hM hρ z).2
  set I := At π p with hI
  have stepk : ∀ s : Fin p,
      (X M ρ I (At π (s.1 + 1)) z - X M ρ I (At π s.1) z).IsHermitian ∧
      traceNorm (X M ρ I (At π (s.1 + 1)) z - X M ρ I (At π s.1) z)
        ≤ Dl M ρ (At π s) (π ⟨s.1, lt_of_lt_of_le s.2 hpn⟩) z := by
    intro s
    have hs : s.1 < n := lt_of_lt_of_le s.2 hpn
    rw [At_succ π s.1 hs]
    refine X_step M ρ hM hρ I (At π s.1) (π ⟨s.1, hs⟩) ?_ ?_ ?_ z hzI hq
    · intro x hx
      rw [mem_At] at hx
      rw [hI, mem_At]
      exact lt_trans hx s.2
    · rw [hI, mem_At]; simp
    · rw [mem_At]; simp
  have tele : rn M ρ I z - tens (fun k : I => si M ρ k.1 z)
      = ∑ s : Fin p, (X M ρ I (At π (s.1 + 1)) z - X M ρ I (At π s.1) z) := by
    rw [Fin.sum_univ_eq_sum_range (fun s => X M ρ I (At π (s + 1)) z - X M ρ I (At π s) z),
      Finset.sum_range_sub (fun s => X M ρ I (At π s) z), ← hI]
    have h0 : At π 0 = ∅ := by simp [At]
    rw [h0, X_full, X_empty M ρ hM hρ I z hq]
  have le : traceNorm (rn M ρ I z - tens (fun k : I => si M ρ k.1 z))
      ≤ ∑ s : Fin p, Dl M ρ (At π s) (π ⟨s.1, lt_of_lt_of_le s.2 hpn⟩) z := by
    rw [tele]
    exact (tn_sum _ _ fun s _ => (stepk s).1).2.trans (Finset.sum_le_sum fun s _ => (stepk s).2)
  refine (pow_le_pow_left₀ (tn_nn _) le 2).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p)))
    (f := fun s => Dl M ρ (At π s) (π ⟨s.1, lt_of_lt_of_le s.2 hpn⟩) z)
  simpa using this

include hM1 ρtr

theorem depth (κ : ℝ) (hκ : SatisfiesDistortion M κ) (p m : ℕ) (hpn : p ≤ n) (hm : m ≤ n - p) :
    ∃ m' ≤ m, ∑ π : Equiv.Perm (Fin n), FF M ρ (Sm p π m') (At π p)
      ≤ 4 * κ ^ 2 * (p:ℝ) ^ 3 / ((m:ℝ) + 1) * Fintype.card (Equiv.Perm (Fin n)) := by
  set N : ℝ := ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) with hN
  set G : ℕ → ℝ := fun m' => ∑ s : Fin p, ∑ π : Equiv.Perm (Fin n),
    g M ρ (At π s) (π ⟨s.1, lt_of_lt_of_le s.2 hpn⟩) (Sm p π m') with hG
  have one : ∀ s : Fin p, ∑ m' ∈ Finset.range (m + 1), ∑ π : Equiv.Perm (Fin n),
      g M ρ (At π s) (π ⟨s.1, lt_of_lt_of_le s.2 hpn⟩) (Sm p π m') ≤ 4 * κ ^ 2 * (p * N) := by
    intro s
    have hs : s.1 < n := lt_of_lt_of_le s.2 hpn
    set i : Equiv.Perm (Fin n) → Fin n := fun π => π ⟨s.1, hs⟩ with hi
    set a : ℕ → ℝ := fun m' => ∑ π : Equiv.Perm (Fin n), hh M ρ (At π s) (Sm p π m') with ha
    set b : ℕ → ℝ := fun m' => ∑ π : Equiv.Perm (Fin n),
      hh M ρ (At π s) (insert (i π) (Sm p π m')) with hb
    have le1 : ∀ m', ∑ π : Equiv.Perm (Fin n), g M ρ (At π s) (i π) (Sm p π m')
        ≤ 4 * κ ^ 2 * (a m' - b m') := by
      intro m'
      simp only [ha, hb]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun π _ => ?_
      refine g_le M ρ hM hM1 hρ κ hκ _ _ _ ?_ ?_ (disj p π m' s.1 s.2.le)
      · rw [mem_At]; simp [hi]
      · have := s.2
        rw [mem_Sm]; simp [hi]
    have ba : ∀ m' < m, b m' = a (m' + 1) := by
      intro m' hm'
      have hlt : p + m' < n := by omega
      set sw := Equiv.swap (⟨s.1, hs⟩ : Fin n) ⟨p + m', hlt⟩ with hsw
      simp only [ha, hb]
      rw [← Equiv.sum_comp (Equiv.mulRight sw)
        (fun π => hh M ρ (At π s) (Sm p π (m' + 1)))]
      refine Finset.sum_congr rfl fun π _ => ?_
      obtain ⟨h1, h2⟩ := shift p π m' s.1 s.2 hlt
      rw [Equiv.coe_mulRight, h1, h2]
    have tel : ∑ m' ∈ Finset.range (m + 1), (a m' - b m') = a 0 - b m := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ' a, Finset.sum_range_succ b]
      rw [Finset.sum_congr rfl fun k hk => ba k (Finset.mem_range.mp hk)]
      ring
    have bm : 0 ≤ b m := Finset.sum_nonneg fun π _ => hh_nonneg M ρ hM hρ _ _
    have a0 : a 0 ≤ p * N := by
      have : ∀ π : Equiv.Perm (Fin n), hh M ρ (At π s) (Sm p π 0) ≤ p := by
        intro π
        have e : Sm p π 0 = ∅ := by
          refine Finset.card_eq_zero.mp (card_Sm p π 0 (by omega))
        rw [e]
        refine (hh_empty M ρ hM hρ ρtr _).trans ?_
        rw [card_At π _ hs.le]
        exact_mod_cast s.2.le
      refine (Finset.sum_le_sum fun π _ => this π).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    refine (Finset.sum_le_sum fun m' _ => le1 m').trans ?_
    rw [← Finset.mul_sum, tel]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have all : ∑ m' ∈ Finset.range (m + 1), G m' ≤ 4 * κ ^ 2 * (p:ℝ) ^ 2 * N := by
    simp only [hG]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun s _ => one s).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have : ∑ m' ∈ Finset.range (m + 1), G m'
      ≤ ∑ _m' ∈ Finset.range (m + 1), 4 * κ ^ 2 * (p:ℝ) ^ 2 * N / ((m:ℝ) + 1) := by
    refine all.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨m', hm', hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_add_one) this
  refine ⟨m', Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'), ?_⟩
  have := Finset.sum_le_sum (s := Finset.univ) fun π _ => F_le M ρ hM hρ p m' hpn π
  refine this.trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg p)).trans (le_of_eq ?_)
  ring

end

/-! ### connection with `etaJ` -/

theorem marg_prod (J : Finset (Fin n)) (z : Fin n → Option (Fin t)) (hz : ∀ k ∈ J, z k = none) :
    marg (fun i => i ∈ J) (wt Finset.univ (E M z) * ρ) = tau M ρ J z := by
  ext x y
  simp only [marg, tau, red, Matrix.of_apply, Matrix.mul_apply]
  set e := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ J) (fun _ => Fin 2)).symm with he
  have ev : ∀ (a : {i // i ∈ J} → Fin 2) (c : {i // i ∉ J} → Fin 2),
      (fun s => if h : s ∈ J then a ⟨s, h⟩ else c ⟨s, h⟩) = e (a, c) := by
    intro a c; funext s; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply]
  simp only [ev]
  have r1 : ∀ (a : {i // i ∈ J} → Fin 2) c, rs J (e (a, c)) = a := by
    intro a c; funext k; rw [← ev]; simp [rs, k.2]
  have key : ∀ (w : {i // i ∉ J} → Fin 2) (a : Qubits n),
      wt Finset.univ (E M z) (e (x, w)) a
        = if rs J a = x then wt (Finset.univ \ J) (E M z) (e (y, w)) a else 0 := by
    intro w a
    have := wt_union (n := n) (Finset.univ \ J) J (E M z) Finset.sdiff_disjoint
      (fun k hk => by simp [E, hz k hk]) a (e (x, w))
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ _)] at this
    rw [this]
    have c1 : (∀ k ∈ J, a k = e (x, w) k) ↔ rs J a = x := by
      rw [funext_iff]
      constructor
      · intro h k
        have := h k.1 k.2
        rw [← ev] at this
        simpa [rs, k.2] using this
      · intro h k hk
        rw [← ev]
        simpa [rs, hk] using h ⟨k, hk⟩
    have c2 : wt (Finset.univ \ J) (E M z) (e (x, w)) a
        = wt (Finset.univ \ J) (E M z) (e (y, w)) a := by
      simp only [wt, Matrix.of_apply]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k ∉ J := (Finset.mem_sdiff.mp hk).2
      rw [← ev, ← ev]
      simp [hk']
    simp only [c1, c2]
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp (fun b => (if rs J a = x ∧ rs J b = y then
    wt (Finset.univ \ J) (E M z) b a else 0) * ρ a b), Fintype.sum_prod_type,
    Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [r1, and_true]
  · intro b _ hb
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [r1, hb]
  · simp

def ext (J : Finset (Fin n)) (z : {i // i ∉ J} → Fin t) : Fin n → Option (Fin t) :=
  fun k => if h : k ∉ J then some (z ⟨k, h⟩) else none

theorem ext_none (J : Finset (Fin n)) (z : {i // i ∉ J} → Fin t) : ∀ k ∈ J, ext J z k = none :=
  fun k hk => by simp [ext, hk]

theorem sum_ext {α : Type} [AddCommMonoid α] (J : Finset (Fin n))
    (f : (Fin n → Option (Fin t)) → α) :
    ∑ z : {i // i ∉ J} → Fin t, f (ext J z) = ∑ z ∈ Z (Finset.univ \ J), f z := by
  refine Finset.sum_bij (fun z _ => ext J z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    rw [mem_Z]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hk' : k ∉ J := (Finset.mem_sdiff.mp hk).2
      exact ⟨z ⟨k, hk'⟩, by simp [ext, hk']⟩
    · have hk' : k ∈ J := by simpa using hk
      exact ext_none J z k hk'
  · intro a _ b _ h
    funext ⟨k, hk⟩
    have := congrFun h k
    simpa [ext, hk] using this
  · intro w hw
    rw [mem_Z] at hw
    have : ∀ k : {i // i ∉ J}, ∃ u, w k.1 = some u := fun k =>
      hw.1 k.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, k.2⟩)
    choose u hu using this
    refine ⟨u, Finset.mem_univ _, ?_⟩
    funext k
    by_cases h : k ∈ J
    · rw [ext_none J u k h, hw.2 k (by simp [h])]
    · simp only [ext, dif_pos h]
      exact (hu ⟨k, h⟩).symm

theorem etaJ_term (J : Finset (Fin n)) (z : {i // i ∉ J} → Fin t) :
    condProb M J ρ z = qz M ρ (ext J z) ∧
      (Matrix.of fun x y => ∏ i : J, siteMarg i (condState M J ρ z) (x i) (y i))
        = tens (fun k : J => si M ρ k.1 (ext J z)) := by
  have pe : prodEffect M J z = wt Finset.univ (E M (ext J z)) := by
    ext x y
    simp only [prodEffect, wt, Matrix.of_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : k ∈ J
    · simp [h, E, ext]
    · simp [h, E, ext]
  have cp : condProb M J ρ z = qz M ρ (ext J z) := by
    unfold condProb qz Qz
    rw [pe]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  refine ⟨cp, ?_⟩
  have cs : condState M J ρ z = inv M ρ (ext J z) • tau M ρ J (ext J z) := by
    unfold condState inv
    rw [cp, pe, marg_prod M ρ J _ (ext_none J z), Complex.ofReal_inv]
  have sm : ∀ i : J, siteMarg i (condState M J ρ z) = si M ρ i.1 (ext J z) := by
    intro i
    unfold si
    rw [cs, ← siteMarg_tau M ρ J _ (ext_none J z) i]
    ext u v
    simp only [siteMarg, marg, submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  simp only [sm]
  rfl

theorem main (hP : DeFinettiSDP.Hierarchy.IsPOVM M) (κ : ℝ) (hκ : SatisfiesDistortion M κ)
    (p m : ℕ) (hρd : IsDensityOperator ρ) (hpn : p ≤ n) (hm : m ≤ n - p) :
    ∃ J : Finset (Fin n), (Finset.univ \ J).card ≤ m ∧
      etaJ M J ρ ∈ convexHull ℝ (prodStatesOn J) ∧
      IsDensityOperator (etaJ M J ρ) ∧
      ((J.card.choose p : ℝ))⁻¹ * ∑ I ∈ J.powersetCard p,
          traceNorm (marg (fun i => i ∈ I) ρ -
            (marg (fun s : J => s.1 ∈ I) (etaJ M J ρ)).submatrix
              (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩)) ^ 2
        ≤ 4 * κ ^ 2 * (p : ℝ) ^ 3 / ((m : ℝ) + 1) := by
  obtain ⟨hM, hM1⟩ := hP
  obtain ⟨hρ, ρtr⟩ := hρd
  obtain ⟨m', hm', hsum⟩ := depth M ρ hM hM1 hρ ρtr κ hκ p m hpn hm
  obtain ⟨S, hS, hle⟩ := sym_avg p m' (by omega) (FF M ρ) _ hsum
  set J := Finset.univ \ S with hJ
  have JS : Finset.univ \ J = S := by rw [hJ, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  have Jc : J.card = n - m' := by
    rw [hJ, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hS]
  have zJ : ∀ z ∈ (Z S : Finset (Fin n → Option (Fin t))), ∀ k ∈ J, z k = none := by
    intro z hz k hk
    exact ((mem_Z S z).mp hz).2 k (Finset.mem_sdiff.mp hk).2
  set q := qz M ρ with hq
  have q0 : ∀ z, 0 ≤ q z := fun z => (qz_eq M ρ hM hρ z).2
  have q1 : ∑ z ∈ Z S, q z = 1 := sum_qz M ρ hM1 ρtr S
  set T : (Fin n → Option (Fin t)) → Matrix (J → Fin 2) (J → Fin 2) ℂ :=
    fun z => tens (fun k : J => si M ρ k.1 z) with hT
  -- sums over positive-probability outcomes
  have drop : ∀ {α : Type} [AddCommMonoid α] (f : (Fin n → Option (Fin t)) → α),
      (∀ z, q z = 0 → f z = 0) →
      ∑ z ∈ Finset.univ.filter (fun z => 0 < condProb M J ρ z), f (ext J z) = ∑ z ∈ Z S, f z := by
    intro α _ f hf
    rw [← JS, ← sum_ext J f]
    refine Finset.sum_filter_of_ne fun z _ h => ?_
    rw [(etaJ_term M ρ J z).1, ← hq]
    refine lt_of_le_of_ne (q0 _) fun e => h (hf _ e.symm)
  have eta : etaJ M J ρ = ∑ z ∈ Finset.univ.filter (fun z => 0 < condProb M J ρ z),
      q (ext J z) • T (ext J z) := by
    unfold etaJ
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [(etaJ_term M ρ J z).2, (etaJ_term M ρ J z).1, Complex.coe_smul]
  have eta' : etaJ M J ρ = ∑ z ∈ Z S, (q z : ℂ) • T z := by
    rw [eta, drop (fun z => q z • T z) (fun z h => by simp [h])]
    simp only [Complex.coe_smul]
  have Tp : ∀ z, (T z).PosSemidef := fun z => tens_psd _ fun k => si_psd M ρ hM hρ _ _
  have sit : ∀ z ∈ Z S, q z ≠ 0 → ∀ k ∈ J, (si M ρ k z).trace = 1 :=
    fun z hz h k hk => si_trace M ρ hM hρ k z (zJ z hz k hk) h
  refine ⟨J, by rw [JS, hS]; exact hm', ?_, ?_, ?_⟩
  · rw [eta]
    refine (convex_convexHull ℝ _).sum_mem (fun z _ => q0 _) ?_ ?_
    · rw [drop q (fun z h => h), q1]
    · intro z hz
      rw [Finset.mem_filter, (etaJ_term M ρ J z).1] at hz
      exact tens_hull _ (fun k => si_psd M ρ hM hρ _ _)
        fun k => si_trace M ρ hM hρ _ _ (ext_none J z _ k.2) hz.2.ne'
  · rw [eta']
    refine ⟨Matrix.posSemidef_sum _ fun z _ => psd_smul_real _ (Tp z) _ (q0 z), ?_⟩
    rw [Matrix.trace_sum]
    have : ∀ z ∈ Z S, ((q z : ℂ) • T z).trace = (q z : ℂ) := by
      intro z hz
      rw [trace_smul, smul_eq_mul]
      by_cases h : q z = 0
      · simp [h]
      have : (T z).trace = 1 := by
        rw [hT, tens_trace]
        exact Finset.prod_eq_one fun k _ => sit z hz h _ k.2
      rw [this, mul_one]
    rw [Finset.sum_congr rfl this, ← Complex.ofReal_sum, q1, Complex.ofReal_one]
  have chJ : (0:ℝ) < J.card.choose p := by
    rw [Jc]; exact_mod_cast Nat.choose_pos (by omega)
  rw [inv_mul_le_iff₀ chJ]
  have each : ∀ I ∈ J.powersetCard p,
      traceNorm (marg (fun i => i ∈ I) ρ -
        (marg (fun s : J => s.1 ∈ I) (etaJ M J ρ)).submatrix
          (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩)) ^ 2 ≤ FF M ρ S I := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    have hIS : Disjoint I S := by
      rw [Finset.disjoint_left]
      intro k hk
      exact (Finset.mem_sdiff.mp (hI.1 hk)).2
    have zI : ∀ z ∈ (Z S : Finset (Fin n → Option (Fin t))), ∀ k ∈ I, z k = none :=
      fun z hz k hk => zJ z hz k (hI.1 hk)
    set V : (Fin n → Option (Fin t)) → Matrix (I → Fin 2) (I → Fin 2) ℂ :=
      fun z => tens (fun k : I => si M ρ k.1 z) with hV
    have Vp : ∀ z, (V z).PosSemidef := fun z => tens_psd _ fun k => si_psd M ρ hM hρ _ _
    have m1 : marg (fun i => i ∈ I) ρ = ∑ z ∈ Z S, (q z : ℂ) • rn M ρ I z := by
      rw [marg_eq_tau M ρ I, ← sum_tau M ρ hM1 I S hIS]
      exact Finset.sum_congr rfl fun z hz => (q_smul_rn M ρ hM hρ I z (zI z hz)).symm
    have m2 : (marg (fun s : J => s.1 ∈ I) (etaJ M J ρ)).submatrix
          (fun (x : I → Fin 2) (s : {s : J // s.1 ∈ I}) => x ⟨s.1.1, s.2⟩)
              (fun (x : I → Fin 2) (s : {s : J // s.1 ∈ I}) => x ⟨s.1.1, s.2⟩)
        = ∑ z ∈ Z S, (q z : ℂ) • V z := by
      have lin : (marg (fun s : J => s.1 ∈ I) (etaJ M J ρ)).submatrix
            (fun (x : I → Fin 2) (s : {s : J // s.1 ∈ I}) => x ⟨s.1.1, s.2⟩)
              (fun (x : I → Fin 2) (s : {s : J // s.1 ∈ I}) => x ⟨s.1.1, s.2⟩)
          = ∑ z ∈ Z S, (q z : ℂ) • (marg (fun s : J => s.1 ∈ I) (T z)).submatrix
              (fun (x : I → Fin 2) (s : {s : J // s.1 ∈ I}) => x ⟨s.1.1, s.2⟩)
              (fun (x : I → Fin 2) (s : {s : J // s.1 ∈ I}) => x ⟨s.1.1, s.2⟩) := by
        rw [eta']
        ext x y
        simp only [submatrix_apply, marg, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [lin]
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases h : q z = 0
      · simp [h]
      rw [hT]
      simp only [hV]
      rw [marg_tens J I hI.1 (fun k => si M ρ k z) (sit z hz h)]
    rw [m1, m2, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    have dh : ∀ z, (rn M ρ I z - V z).IsHermitian := fun z =>
      (rn_psd M ρ hM hρ I z).isHermitian.sub (Vp z).isHermitian
    have le : traceNorm (∑ z ∈ Z S, (q z : ℂ) • (rn M ρ I z - V z))
        ≤ ∑ z ∈ Z S, q z * traceNorm (rn M ρ I z - V z) :=
      (tn_sum _ _ fun z _ => herm_smul_real _ (dh z) _).2.trans
        (Finset.sum_le_sum fun z _ => tn_smul _ (dh z) _ (q0 z))
    refine (pow_le_pow_left₀ (tn_nn _) le 2).trans ?_
    exact Real.pow_arith_mean_le_arith_mean_pow (Z S) q
      (fun z => traceNorm (rn M ρ I z - V z)) (fun z _ => q0 z) q1 (fun z _ => tn_nn _) 2
  refine (Finset.sum_le_sum each).trans (hle.trans ?_)
  rw [Jc]
  refine le_of_eq (mul_comm _ _)

end QPSpinProfile.Dev.L22

namespace QPSpinProfile

theorem chk_lemma_2_2 : ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℕ) (M : Fin t → Matrix (Fin 2) (Fin 2) ℂ) (κ : ℝ),
      DeFinettiSDP.Hierarchy.IsPOVM M → SatisfiesDistortion M κ →
      ∀ (n p m : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ),
        WildeQIT.IsDensityOperator ρ → 2 ≤ p → p ≤ n → m ≤ n - p →
        ∃ J : Finset (Fin n), (Finset.univ \ J).card ≤ m ∧
          etaJ M J ρ ∈ convexHull ℝ (prodStatesOn J) ∧
          WildeQIT.IsDensityOperator (etaJ M J ρ) ∧
          ((J.card.choose p : ℝ))⁻¹ * ∑ I ∈ J.powersetCard p,
              WildeQIT.traceNorm (marg (fun i => i ∈ I) ρ -
                (marg (fun s : J => s.1 ∈ I) (etaJ M J ρ)).submatrix
                  (fun x s => x ⟨s.1.1, s.2⟩) (fun x s => x ⟨s.1.1, s.2⟩)) ^ 2
            ≤ C * κ ^ 2 * (p : ℝ) ^ 3 / ((m : ℝ) + 1) := by
  refine ⟨4, by norm_num, fun t M κ hP hκ n p m ρ hρ _ hpn hm => ?_⟩
  exact Dev.L22.main M ρ hP κ hκ p m hρ hpn hm

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_lemma_2_2 := @QPSpinProfile.chk_lemma_2_2
