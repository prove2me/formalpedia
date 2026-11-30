-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.trace_norm_energy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:53.886656+00:00
-- url     : https://prove2.me/submissions/63c3c324-5cf6-4e20-b936-33c9f42c83e5

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel
import Theorems.hex_83.hex_91.Thm_LindbladTolerant_Testing_TN_hermitian_trace_norm_toolkit
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open PauliMixedness.Randomized
namespace PMAux.TN
lemma sum_eig_sq {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    ((B * B).trace : ℂ) = ∑ i, ((hB.eigenvalues i : ℂ))^2 := by
  have hs := hB.spectral_theorem
  set U := hB.eigenvectorUnitary
  set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  have : B * B = Unitary.conjStarAlgAut ℂ _ U (D * D) := by
    rw [map_mul, ← hs]
  rw [this, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
lemma trace_mul_self_herm {ι : Type} [Fintype ι] (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (B * B).trace = ∑ i, ∑ j, B i j * star (B i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := congrFun (congrFun hB j) i
  simpa [Matrix.conjTranspose_apply] using this.symm
lemma traceNorm_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    QAlgorithms.traceNorm B ^ 2 ≤ Fintype.card ι * ∑ i, ∑ j, Complex.normSq (B i j) := by
  rw [(LindbladTolerant.Testing.TN.hermitian_trace_norm_toolkit).1 B hB]
  have h1 : (∑ i, |hB.eigenvalues i|) ^ 2 ≤ Fintype.card ι * ∑ i, |hB.eigenvalues i| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |hB.eigenvalues i|)
    simpa [Finset.card_univ] using this
  have h2 : ∑ i, |hB.eigenvalues i| ^ 2 = ∑ i, ∑ j, Complex.normSq (B i j) := by
    have e := sum_eig_sq B hB
    rw [trace_mul_self_herm B hB] at e
    have e2 := congrArg Complex.re e
    simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow,
      Complex.ofReal_re] at e2
    simp only [sq_abs]; exact e2.symm
  rw [← h2]; exact h1
lemma lp_sum (i j k l : Bool) :
    ∑ a : Fin 4, localPauli a i j * star (localPauli a k l) = if i = k ∧ j = l then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [localPauli, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ] <;> norm_num
lemma word_sum {N : ℕ} (I J K L : QAlgorithms.Qubits N) :
    ∑ Q : Word N, wordMatrix Q I J * star (wordMatrix Q K L) =
      if I = K ∧ J = L then (2 : ℂ)^N else 0 := by
  simp only [wordMatrix, QAlgorithms.kronAll, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q a => localPauli a (I q) (J q) * star (localPauli a (K q) (L q)))]
  simp only [lp_sum]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · apply Finset.prod_eq_zero_iff.mpr
    by_contra hc
    push Not at hc
    apply h
    constructor <;> funext q <;> have := hc q (Finset.mem_univ q) <;> split_ifs at this with hh
    · exact hh.1
    · exact absurd rfl this
    · exact hh.2
    · exact absurd rfl this
lemma parseval {N : ℕ} (B : Operator N) :
    ∑ Q : Word N, (wordMatrix Q * B).trace * star ((wordMatrix Q * B).trace) =
      (2 : ℂ)^N * ∑ I, ∑ J, B I J * star (B I J) := by
  have e : ∀ Q : Word N, (wordMatrix Q * B).trace * star ((wordMatrix Q * B).trace) =
      ∑ I, ∑ J, ∑ K, ∑ L, (wordMatrix Q K L * star (wordMatrix Q I J)) * (B L K * star (B J I)) := by
    intro Q
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
    ring
  simp only [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Word N)]
  simp only [← Finset.sum_mul, word_sum]
  simp only [ite_mul, zero_mul, Finset.mul_sum]
  have h : ∀ (y x : QAlgorithms.Qubits N), (∑ x_1, ∑ x_2, if x_1 = x then (if x_2 = y then
      (2:ℂ) ^ N * (B x_2 x_1 * star (B y x)) else 0) else 0) = 2 ^ N * (B y x * star (B y x)) := by
    intro y x
    rw [Fintype.sum_eq_single x (fun b hb => by simp [hb])]
    simp
  simp only [ite_and]
  simp only [h]
  exact Finset.sum_comm
lemma lp_trace (a : Fin 4) : ∑ b : Bool, localPauli a b b = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [localPauli, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ] <;> norm_num
lemma word_trace {N : ℕ} (Q : Word N) :
    (wordMatrix Q).trace = if Q = (fun _ => 0) then (2 : ℂ)^N else 0 := by
  simp only [Matrix.trace, Matrix.diag, wordMatrix, QAlgorithms.kronAll, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun q b => localPauli (Q q) b b)]
  simp only [lp_trace]
  split_ifs with h
  · subst h; simp
  · apply Finset.prod_eq_zero_iff.mpr
    have : ∃ q, Q q ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨q, hq⟩ := this
    exact ⟨q, Finset.mem_univ _, by simp [hq]⟩
lemma lp_herm (a : Fin 4) (i j : Bool) : star (localPauli a j i) = localPauli a i j := by
  fin_cases a <;> cases i <;> cases j <;>
    simp [localPauli, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply]
lemma word_herm {N : ℕ} (Q : Word N) : (wordMatrix Q).IsHermitian := by
  ext I J
  simp [Matrix.conjTranspose_apply, wordMatrix, QAlgorithms.kronAll, star_prod, lp_herm]
lemma trace_im_zero {ι : Type} [Fintype ι] (A ρ : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hρ : ρ.IsHermitian) : (A * ρ).trace.im = 0 := by
  have h : star ((A * ρ).trace) = (A * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h
lemma mm_herm (N : ℕ) : (maximallyMixed N).IsHermitian := by
  ext I J
  by_cases h : I = J
  · subst h; simp [maximallyMixed, Matrix.conjTranspose_apply]
  · simp [maximallyMixed, Matrix.conjTranspose_apply, Matrix.one_apply, h, Ne.symm h]
lemma card_qubits (N : ℕ) : (Fintype.card (QAlgorithms.Qubits N) : ℝ) = 2 ^ N := by
  simp [QAlgorithms.Qubits]
lemma energy_eq (N : ℕ) (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (2 : ℝ)^N * ∑ I, ∑ J, Complex.normSq ((ρ - maximallyMixed N) I J) = totalPauliEnergy ρ := by
  set B := ρ - maximallyMixed N
  have hp := congrArg Complex.re (parseval B)
  have lhs : ((2 : ℂ)^N * ∑ I, ∑ J, B I J * star (B I J)).re =
      (2 : ℝ)^N * ∑ I, ∑ J, Complex.normSq (B I J) := by
    rw [show (2 : ℂ)^N = ((2 : ℝ)^N : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
    simp [Complex.re_sum, Complex.star_def, Complex.mul_conj]
  rw [← lhs, ← hp, Complex.re_sum]
  unfold totalPauliEnergy
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hQB : (wordMatrix Q * B).trace = (wordMatrix Q * ρ).trace - ((2 : ℂ)^N)⁻¹ * (wordMatrix Q).trace := by
    simp [B, maximallyMixed, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul]
  rw [hQB, word_trace]
  split_ifs with h
  · subst h
    have : wordMatrix (N := N) (fun _ => 0) = 1 := by
      ext I J
      simp [wordMatrix, QAlgorithms.kronAll, localPauli, Matrix.one_apply, Finset.prod_boole,
        funext_iff]
    rw [this, one_mul, hρ.2]
    simp
  · rw [mul_zero, sub_zero, Complex.star_def, Complex.mul_conj]
    have him := trace_im_zero _ ρ (word_herm Q) hρ.1.1
    simp [Complex.normSq_apply, him, pauliCoeff, QAlgorithms.effectProb, sq]
end PMAux.TN
theorem solution (N : ℕ) (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.traceNorm (ρ - maximallyMixed N) ^ 2 ≤ totalPauliEnergy ρ ∧
    QAlgorithms.traceNorm (ρ - maximallyMixed N) ≤ 2 := by
  have hB : (ρ - maximallyMixed N).IsHermitian := hρ.1.1.sub (PMAux.TN.mm_herm N)
  have TK := (LindbladTolerant.Testing.TN.hermitian_trace_norm_toolkit
    (ι := QAlgorithms.Qubits N))
  constructor
  · have h := PMAux.TN.traceNorm_sq_le _ hB
    rw [PMAux.TN.card_qubits] at h
    rw [← PMAux.TN.energy_eq N ρ hρ]; exact h
  · have htri := TK.2.2.1 ρ (-maximallyMixed N) hρ.1.1 (PMAux.TN.mm_herm N).neg
    rw [← sub_eq_add_neg] at htri
    have h1 : QAlgorithms.traceNorm ρ = 1 := by
      rw [TK.2.1 ρ hρ.1, hρ.2]; simp
    have h2 : QAlgorithms.traceNorm (-maximallyMixed N) = 1 := by
      have e : -maximallyMixed N = ((-((2 : ℝ)^N)⁻¹ : ℝ) : ℂ) • (1 : Operator N) := by
        simp [maximallyMixed]
      rw [e, TK.2.2.2.1, TK.2.1 1 Matrix.PosSemidef.one]
      simp [Matrix.trace_one, QAlgorithms.Qubits]
      rw [show ((2:ℂ)^N).re = (2:ℝ)^N by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]]
      field_simp
    linarith
