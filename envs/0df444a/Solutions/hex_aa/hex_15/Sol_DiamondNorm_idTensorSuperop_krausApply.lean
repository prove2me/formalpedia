-- Prove2me | solution 1 for DiamondNorm.idTensorSuperop_krausApply
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:14:41.445333+00:00
-- url     : https://prove2.me/submissions/7dd33617-9ce3-48d9-ac9a-dd18cfda583b

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace TN


theorem trace_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

theorem traceNorm_eq_sum_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hA : (Mᴴ * M).IsHermitian) :
    traceNorm M = ∑ i, Real.sqrt (hA.eigenvalues i) := by
  rw [traceNorm, trace_cfc Real.sqrt hA]
  rw [Complex.re_sum]
  simp

theorem trace_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) := by
  have h := trace_cfc (id : ℝ → ℝ) hA
  rwa [cfc_id (R := ℝ) A] at h

theorem frobNorm_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hA : (Mᴴ * M).IsHermitian) :
    frobNorm M = Real.sqrt (∑ i, hA.eigenvalues i) := by
  have htr : (Mᴴ * M).trace.re = ∑ i, hA.eigenvalues i := by
    rw [trace_eq_sum_eigenvalues hA, Complex.re_sum]
    simp
  have hentry : (Mᴴ * M).trace.re = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def, Complex.norm_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply]
  rw [frobNorm, Matrix.frobenius_norm_def, ← htr, hentry, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The Frobenius norm is at most the trace norm. -/
theorem frobNorm_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    frobNorm M ≤ traceNorm M := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self M
  have hA := hpsd.1
  have hnn : ∀ i, 0 ≤ hA.eigenvalues i := fun i => hpsd.eigenvalues_nonneg i
  rw [frobNorm_sq_eq M hA, traceNorm_eq_sum_sqrt M hA]
  have hsum : (∑ i, hA.eigenvalues i) ≤ (∑ i, Real.sqrt (hA.eigenvalues i)) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset ι)) (f := fun i => Real.sqrt (hA.eigenvalues i))
      (fun i _ => Real.sqrt_nonneg _)
    calc (∑ i, hA.eigenvalues i)
        = ∑ i, Real.sqrt (hA.eigenvalues i) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => (Real.sq_sqrt (hnn i)).symm)
      _ ≤ (∑ i, Real.sqrt (hA.eigenvalues i)) ^ 2 := this
  calc Real.sqrt (∑ i, hA.eigenvalues i)
      ≤ Real.sqrt ((∑ i, Real.sqrt (hA.eigenvalues i)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ∑ i, Real.sqrt (hA.eigenvalues i) :=
        Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))

/-- The trace norm is at most the dimension times the Frobenius norm. -/
theorem traceNorm_le_card_mul_frobNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    traceNorm M ≤ (Fintype.card ι : ℝ) * frobNorm M := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self M
  have hA := hpsd.1
  have hnn : ∀ i, 0 ≤ hA.eigenvalues i := fun i => hpsd.eigenvalues_nonneg i
  rw [frobNorm_sq_eq M hA, traceNorm_eq_sum_sqrt M hA]
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      Real.sqrt (hA.eigenvalues i) ≤ Real.sqrt (∑ j, hA.eigenvalues j) := by
    intro i _
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  calc ∑ i, Real.sqrt (hA.eigenvalues i)
      ≤ (Finset.univ : Finset ι).card • Real.sqrt (∑ j, hA.eigenvalues j) :=
        Finset.sum_le_card_nsmul _ _ _ hle
    _ = (Fintype.card ι : ℝ) * Real.sqrt (∑ j, hA.eigenvalues j) := by
        rw [nsmul_eq_mul, Finset.card_univ]


theorem kron_apply' {A B C D : Type*} (U : Matrix A C ℂ) (V : Matrix B D ℂ)
    (x : A × B) (y : C × D) :
    (U ⊗ₖ V) x y = U x.1 y.1 * V x.2 y.2 := rfl

theorem frobNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    frobNorm X = ‖X‖ := rfl

/-- Pull a summation-independent `if` out of a finite sum. -/
theorem sum_ite_const {α M : Type*} [Fintype α] [AddCommMonoid M] (c : Prop) [Decidable c]
    (f : α → M) : (∑ a : α, if c then f a else 0) = if c then ∑ a : α, f a else 0 := by
  split <;> simp

theorem idTensorSuperop_krausApply {R ι κ K : Type*} [Fintype R] [DecidableEq R] [Fintype ι]
    [Fintype κ] [Fintype K] (E : K → Matrix κ ι ℂ) (X : Matrix (R × ι) (R × ι) ℂ) :
    idTensorSuperop (krausApply E) X
      = ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ E k) * X * (((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ := by
  classical
  ext p q
  simp only [idTensorSuperop, krausApply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, kron_apply', Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul, map_zero,
    apply_ite (star : ℂ → ℂ), star_zero, sum_ite_const,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul, Finset.mul_sum, one_mul, map_one]

theorem idTensorSuperop_sub {R ι κ : Type*} (Φ Ψ : Superop ι κ)
    (X : Matrix (R × ι) (R × ι) ℂ) :
    idTensorSuperop (R := R) (Φ - Ψ) X
      = idTensorSuperop (R := R) Φ X - idTensorSuperop (R := R) Ψ X := by
  ext p q
  simp [idTensorSuperop]

/-- A Kraus-represented map, tensored with the identity, is Frobenius bounded. -/
theorem frobNorm_idTensor_krausApply_le {R ι κ K : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [Fintype κ] [Fintype K] (E : K → Matrix κ ι ℂ)
    (X : Matrix (R × ι) (R × ι) ℂ) :
    frobNorm (idTensorSuperop (krausApply E) X)
      ≤ (∑ k, frobNorm ((1 : Matrix R R ℂ) ⊗ₖ E k) ^ 2) * frobNorm X := by
  rw [idTensorSuperop_krausApply, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
  calc ‖((1 : Matrix R R ℂ) ⊗ₖ E k) * X * (((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ‖
      ≤ ‖((1 : Matrix R R ℂ) ⊗ₖ E k) * X‖ * ‖(((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ‖ :=
        Matrix.frobenius_norm_mul _ _
    _ ≤ (‖(1 : Matrix R R ℂ) ⊗ₖ E k‖ * ‖X‖) * ‖(((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ‖ := by
        gcongr
        exact Matrix.frobenius_norm_mul _ _
    _ = ‖(1 : Matrix R R ℂ) ⊗ₖ E k‖ ^ 2 * ‖X‖ := by
        rw [Matrix.frobenius_norm_conjTranspose]; ring


/-- **The diamond-norm supremum is over a bounded set** for a difference of CP maps. -/
theorem bddAbove_diamondSet {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T0 T1 : Superop A B) (h0 : CP T0) (h1 : CP T1) :
    BddAbove {v : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ, traceNorm X ≤ 1 ∧
      v = traceNorm (idTensorSuperop (R := A) (T0 - T1) X)} := by
  classical
  obtain ⟨m0, K0, hK0⟩ := h0
  obtain ⟨m1, K1, hK1⟩ := h1
  have hT0 : T0 = krausApply K0 := funext hK0
  have hT1 : T1 = krausApply K1 := funext hK1
  set C0 : ℝ := ∑ k, frobNorm ((1 : Matrix A A ℂ) ⊗ₖ K0 k) ^ 2 with hC0
  set C1 : ℝ := ∑ k, frobNorm ((1 : Matrix A A ℂ) ⊗ₖ K1 k) ^ 2 with hC1
  have hC0nn : 0 ≤ C0 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hC1nn : 0 ≤ C1 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  refine ⟨(Fintype.card (A × B) : ℝ) * (C0 + C1), ?_⟩
  rintro v ⟨X, hX, rfl⟩
  have hfX : frobNorm X ≤ 1 := le_trans (frobNorm_le_traceNorm X) hX
  have hfX0 : 0 ≤ frobNorm X := norm_nonneg _
  have hsplit : frobNorm (idTensorSuperop (R := A) (T0 - T1) X)
      ≤ (C0 + C1) * frobNorm X := by
    rw [idTensorSuperop_sub]
    refine le_trans (norm_sub_le _ _) ?_
    have b0 : frobNorm (idTensorSuperop (R := A) T0 X) ≤ C0 * frobNorm X := by
      rw [hT0, hC0]; exact frobNorm_idTensor_krausApply_le K0 X
    have b1 : frobNorm (idTensorSuperop (R := A) T1 X) ≤ C1 * frobNorm X := by
      rw [hT1, hC1]; exact frobNorm_idTensor_krausApply_le K1 X
    calc frobNorm (idTensorSuperop (R := A) T0 X) + frobNorm (idTensorSuperop (R := A) T1 X)
        ≤ C0 * frobNorm X + C1 * frobNorm X := by gcongr
      _ = (C0 + C1) * frobNorm X := by ring
  calc traceNorm (idTensorSuperop (R := A) (T0 - T1) X)
      ≤ (Fintype.card (A × B) : ℝ) * frobNorm (idTensorSuperop (R := A) (T0 - T1) X) :=
        traceNorm_le_card_mul_frobNorm _
    _ ≤ (Fintype.card (A × B) : ℝ) * ((C0 + C1) * frobNorm X) := by
        gcongr <;> linarith
    _ ≤ (Fintype.card (A × B) : ℝ) * ((C0 + C1) * 1) := by
        gcongr <;> linarith
    _ = (Fintype.card (A × B) : ℝ) * (C0 + C1) := by ring

/-- **The diamond norm dominates every test value**, for a difference of CP maps.
This is the fact that makes a diamond-norm hypothesis usable. -/
theorem le_diamond {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T0 T1 : Superop A B) (h0 : CP T0) (h1 : CP T1)
    (X : Matrix (A × A) (A × A) ℂ) (hX : traceNorm X ≤ 1) :
    traceNorm (idTensorSuperop (R := A) (T0 - T1) X) ≤ diamond (T0 - T1) :=
  le_csSup (bddAbove_diamondSet T0 T1 h0 h1) ⟨X, hX, rfl⟩

/-- A channel is a CP map. -/
theorem cp_of_isChannel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Φ : Superop ι κ} (h : IsChannel Φ) : CP Φ := by
  obtain ⟨m, E, _, hE⟩ := h
  exact ⟨m, E, hE⟩

end TN

theorem solution {R iota kappa K : Type*} [Fintype R] [DecidableEq R]
    [Fintype iota] [Fintype kappa] [Fintype K] (E : K → Matrix kappa iota ℂ)
    (X : Matrix (R × iota) (R × iota) ℂ) :
    idTensorSuperop (krausApply E) X
      = ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ E k) * X * (((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ :=
  TN.idTensorSuperop_krausApply E X

end
