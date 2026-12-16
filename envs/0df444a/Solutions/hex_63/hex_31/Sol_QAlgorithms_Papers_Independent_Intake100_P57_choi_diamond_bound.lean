-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P57.choi_diamond_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:20:10.593909+00:00
-- url     : https://prove2.me/submissions/a8d9f892-0b59-41a7-9658-f11ccd70c6a6

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34
import Definitions.hex_e4.hex_ba.Def_QAlgorithms_Papers_Independent_Support50_P11
import Definitions.hex_7b.hex_34.Def_QAlgorithms_Papers_Independent_Intake100_P57
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_da.hex_45.Def_QAlgorithms_Papers_Independent_Dependency50_P07

set_option autoImplicit false
set_option maxHeartbeats 4000000

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi diamondDistance)
open QAlgorithms.Papers.Independent.Support50.P11 (choiState)
open QAlgorithms.Papers.Independent.Intake100.P57 (sourceChoi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace POLY

namespace UPoly

universe u v

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {m : Type v} [Fintype m] [DecidableEq m]

theorem cfc_sqrt_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix n n ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

/-- Bridge to the Type-0 `WildeQIT.traceNorm`, used only inside the transport. -/
theorem traceNorm_bridge0 {k : Type} [Fintype k] [DecidableEq k] (M : Matrix k k ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  rw [WildeQIT.traceNorm, QAlgorithms.traceNorm,
    cfc_sqrt_eq _ (Matrix.posSemidef_conjTranspose_mul_self M)]

theorem submatrix_conjTranspose (M : Matrix n n ℂ) (e : m ≃ n) :
    (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by
  ext i j; simp [Matrix.conjTranspose_apply]

theorem trace_submatrix_equiv (M : Matrix n n ℂ) (e : m ≃ n) :
    (M.submatrix e e).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => M j j)

theorem sqrt_submatrix_equiv (A : Matrix n n ℂ) (hA : A.PosSemidef) (e : m ≃ n) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e := by
  have hS : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsub : ((CFC.sqrt A).submatrix e e).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv e).mpr hS
  refine CFC.sqrt_unique ?_ hsub.nonneg
  rw [Matrix.submatrix_mul_equiv (CFC.sqrt A) (CFC.sqrt A) e e e,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- **Trace norm is invariant under reindexing, across universes.** -/
theorem traceNorm_submatrix_equiv (M : Matrix n n ℂ) (e : m ≃ n) :
    QAlgorithms.traceNorm (M.submatrix e e) = QAlgorithms.traceNorm M := by
  have hcj : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmul : (M.submatrix e e)ᴴ * (M.submatrix e e) = (Mᴴ * M).submatrix e e := by
    rw [hcj, Matrix.submatrix_mul_equiv Mᴴ M e e e]
  have hA : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, hmul,
    cfc_sqrt_eq _ ((Matrix.posSemidef_submatrix_equiv e).mpr hA),
    cfc_sqrt_eq _ hA, sqrt_submatrix_equiv _ hA e, trace_submatrix_equiv]

theorem unitary_submatrix {U : Matrix n n ℂ} (e : m ≃ n)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U.submatrix e e ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Matrix.star_eq_conjTranspose]
  have h1 : (U.submatrix e e)ᴴ * (U.submatrix e e) = (Uᴴ * U).submatrix e e := by
    rw [submatrix_conjTranspose, Matrix.submatrix_mul_equiv Uᴴ U e e e]
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [h1, hUU]
  ext i j; simp [Matrix.one_apply, Matrix.submatrix_apply]

theorem contraction_submatrix {A : Matrix n n ℂ} (e : m ≃ n) (h : Aᴴ * A ≤ 1) :
    (A.submatrix e e)ᴴ * (A.submatrix e e) ≤ 1 := by
  have hc : (A.submatrix e e)ᴴ * (A.submatrix e e) = (Aᴴ * A).submatrix e e := by
    rw [submatrix_conjTranspose, Matrix.submatrix_mul_equiv Aᴴ A e e e]
  rw [hc]
  have h1 : ((1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have h2 : (((1 : Matrix n n ℂ) - Aᴴ * A).submatrix e e).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv e).mpr h1
  have h3 : ((1 : Matrix m m ℂ) - (Aᴴ * A).submatrix e e).PosSemidef := by
    have : ((1 : Matrix n n ℂ) - Aᴴ * A).submatrix e e
        = (1 : Matrix m m ℂ) - (Aᴴ * A).submatrix e e := by
      ext i j; simp [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply]
    rwa [this] at h2
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr h3)

theorem trace_mul_submatrix (X U : Matrix n n ℂ) (e : m ≃ n) :
    (X.submatrix e e * U.submatrix e e).trace = (X * U).trace := by
  rw [Matrix.submatrix_mul_equiv X U e e e, trace_submatrix_equiv]

theorem submatrix_symm_cancel (U : Matrix m m ℂ) (e : m ≃ n) :
    (U.submatrix e.symm e.symm).submatrix e e = U := by
  rw [Matrix.submatrix_submatrix]
  simp [Equiv.symm_comp_self]

/-- **Trace-norm duality, transported to an arbitrary universe.** -/
theorem traceNorm_dual_upoly (X : Matrix n n ℂ) :
    IsGreatest {t : ℝ | ∃ U ∈ Matrix.unitaryGroup n ℂ, t = ‖(X * U).trace‖}
        (QAlgorithms.traceNorm X)
      ∧ ∀ A : Matrix n n ℂ, Aᴴ * A ≤ 1 → ‖(X * A).trace‖ ≤ QAlgorithms.traceNorm X := by
  classical
  set e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm with he
  set X' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := X.submatrix e e with hX'
  have hdual := BenyOreshkov.AQEC.traceNorm_dual X'
  have htn : WildeQIT.traceNorm X' = QAlgorithms.traceNorm X := by
    rw [traceNorm_bridge0, hX', traceNorm_submatrix_equiv]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨U', hU', heq⟩ := hdual.1.1
    refine ⟨U'.submatrix e.symm e.symm, unitary_submatrix e.symm hU', ?_⟩
    rw [← htn, heq, ← trace_mul_submatrix X (U'.submatrix e.symm e.symm) e,
      submatrix_symm_cancel U' e, ← hX']
  · rintro t ⟨U, hU, rfl⟩
    rw [← htn, ← trace_mul_submatrix X U e, ← hX']
    exact hdual.1.2 ⟨U.submatrix e e, unitary_submatrix e hU, rfl⟩
  · intro A hA
    rw [← htn, ← trace_mul_submatrix X A e, ← hX']
    exact hdual.2 (A.submatrix e e) (contraction_submatrix e hA)

end UPoly

namespace SF

theorem frobNorm_eq_sqrt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A := by rw [frobNorm_eq_sqrt]; positivity

/-- The spectral norm is at most the Frobenius norm. -/
theorem specNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A ≤ frobNorm A := by
  rw [show specNorm A = ‖A‖ from rfl, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) ?_
  intro v
  have hap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v
      = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := rfl
  rw [hap, EuclideanSpace.norm_eq]
  -- per-row Cauchy-Schwarz
  have hrow : ∀ i : m, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2
      ≤ (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    intro i
    set row : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => conj (A i j)) with hrowdef
    have hinner : inner ℂ row v = (A *ᵥ WithLp.ofLp v) i := by
      rw [PiLp.inner_apply, Matrix.mulVec]
      simp only [hrowdef, dotProduct, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    have hcs : ‖inner ℂ row v‖ ≤ ‖row‖ * ‖v‖ := norm_inner_le_norm (𝕜 := ℂ) row v
    rw [hinner] at hcs
    have hrn : ‖row‖ ^ 2 = ∑ j, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [hrowdef]
    calc ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2 ≤ (‖row‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, hrn]
  have hsum : (∑ i, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2)
      ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hrow i)
  rw [frobNorm_eq_sqrt]
  rw [show Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖
      = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]]
  exact Real.sqrt_le_sqrt hsum

end SF

namespace KR

variable {m m' o : Type*} [Fintype m] [Fintype m'] [DecidableEq m'] [Fintype o] [DecidableEq o]


/-- The `k`-slice of a vector indexed by a product. -/
noncomputable def slice (w : m' × o → ℂ) (k : o) : EuclideanSpace ℂ m' := WithLp.toLp 2 (fun i => w (i, k))

/-- Matrix-vector product packaged back into Euclidean space. -/
noncomputable def mv (A : Matrix m m' ℂ) (x : EuclideanSpace ℂ m') : EuclideanSpace ℂ m :=
  (EuclideanSpace.equiv m ℂ).symm (A *ᵥ WithLp.ofLp x)

theorem norm_mv_le (A : Matrix m m' ℂ) (x : EuclideanSpace ℂ m') :
    ‖mv A x‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x

theorem mv_apply (A : Matrix m m' ℂ) (x : EuclideanSpace ℂ m') (i : m) :
    mv A x i = (A *ᵥ WithLp.ofLp x) i := rfl

theorem mulVec_kronecker_one (A : Matrix m m' ℂ) (w : m' × o → ℂ) (i : m) (k : o) :
    ((A ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ w) (i, k) = (A *ᵥ WithLp.ofLp (slice w k)) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  rw [Finset.sum_eq_single k]
  · simp [Matrix.kronecker_apply, slice]
  · intro b _ hb
    simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Tensoring with an identity does not increase the L2 operator norm.** -/
theorem specNorm_kronecker_one (A : Matrix m m' ℂ) :
    ‖A ⊗ₖ (1 : Matrix o o ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) ?_
  intro v
  have hap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (A ⊗ₖ (1 : Matrix o o ℂ))) v
      = (EuclideanSpace.equiv (m × o) ℂ).symm
          ((A ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ WithLp.ofLp v) := rfl
  rw [hap, EuclideanSpace.norm_eq]
  have hsplit : (∑ p : m × o, ‖((EuclideanSpace.equiv (m × o) ℂ).symm
      ((A ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ WithLp.ofLp v)) p‖ ^ 2)
      = ∑ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    conv_rhs => rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mv_apply, ← mulVec_kronecker_one A (WithLp.ofLp v) i k]
    rfl
  rw [hsplit]
  have hsum : (∑ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2) ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
    have hterm : ∀ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2
        ≤ ‖A‖ ^ 2 * ‖slice (WithLp.ofLp v) k‖ ^ 2 := by
      intro k
      calc ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2
          ≤ (‖A‖ * ‖slice (WithLp.ofLp v) k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_mv_le A _) 2
        _ = ‖A‖ ^ 2 * ‖slice (WithLp.ofLp v) k‖ ^ 2 := by ring
    refine le_trans (Finset.sum_le_sum (fun k _ => hterm k)) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
    conv_rhs => rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    rfl
  calc Real.sqrt (∑ k : o, ‖mv A (slice (WithLp.ofLp v) k)‖ ^ 2)
      ≤ Real.sqrt (‖A‖ ^ 2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ‖A‖ * ‖v‖ := by
        rw [show ‖A‖ ^ 2 * ‖v‖ ^ 2 = (‖A‖ * ‖v‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end KR

namespace TN

variable {n : Type*} [Fintype n] [DecidableEq n]


/-- A unitary is a contraction. -/
theorem unitary_contraction {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ * U ≤ 1 := le_of_eq (Matrix.mem_unitaryGroup_iff'.mp hU)

/-- **The trace norm satisfies the triangle inequality.** -/
theorem traceNorm_add_le (M N : Matrix n n ℂ) :
    QAlgorithms.traceNorm (M + N) ≤ QAlgorithms.traceNorm M + QAlgorithms.traceNorm N := by
  obtain ⟨U, hU, hUeq⟩ := (UPoly.traceNorm_dual_upoly (M + N)).1.1
  have hc := unitary_contraction hU
  have h1 := (UPoly.traceNorm_dual_upoly M).2 U hc
  have h2 := (UPoly.traceNorm_dual_upoly N).2 U hc
  rw [hUeq, Matrix.add_mul, Matrix.trace_add]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-- **The trace norm is absolutely homogeneous.** -/
theorem traceNorm_smul (c : ℂ) (M : Matrix n n ℂ) :
    QAlgorithms.traceNorm (c • M) = ‖c‖ * QAlgorithms.traceNorm M := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hUeq⟩ := (UPoly.traceNorm_dual_upoly (c • M)).1.1
    have hb := (UPoly.traceNorm_dual_upoly M).2 U (unitary_contraction hU)
    rw [hUeq, Matrix.smul_mul, Matrix.trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)
  · obtain ⟨U, hU, hUeq⟩ := (UPoly.traceNorm_dual_upoly M).1.1
    have hub := (UPoly.traceNorm_dual_upoly (c • M)).1.2
    have hmem : ‖((c • M) * U).trace‖ ∈
        {t : ℝ | ∃ V ∈ Matrix.unitaryGroup n ℂ, t = ‖((c • M) * V).trace‖} := ⟨U, hU, rfl⟩
    have := hub hmem
    rw [Matrix.smul_mul, Matrix.trace_smul, norm_smul] at this
    have hq : QAlgorithms.traceNorm M = ‖(M * U).trace‖ := by
      exact hUeq
    rwa [hq]

theorem specNorm_eq (A : Matrix n n ℂ) : specNorm A = ‖A‖ := rfl

/-- An operator-norm contraction is a contraction in the Loewner sense. -/
theorem contraction_of_norm_le_one {A : Matrix n n ℂ} (h : ‖A‖ ≤ 1) : Aᴴ * A ≤ 1 := by
  have hps : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg (Aᴴ * A) hps.nonneg).mp ?_
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg A]

/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (M : Matrix n n ℂ) : 0 ≤ QAlgorithms.traceNorm M := by
  have h0 := (UPoly.traceNorm_dual_upoly M).1.1
  obtain ⟨U, _, hUeq⟩ := h0
  rw [hUeq]
  exact norm_nonneg _

/-- **Hoelder bound: conjugation scales the trace norm by the squared operator norm.** -/
theorem traceNorm_conj_le (B M : Matrix n n ℂ) :
    QAlgorithms.traceNorm (B * M * Bᴴ) ≤ specNorm B ^ 2 * QAlgorithms.traceNorm M := by
  rw [specNorm_eq]
  rcases eq_or_lt_of_le (norm_nonneg B) with hB | hB
  · have hB0 : B = 0 := norm_eq_zero.mp hB.symm
    subst hB0
    rw [show ((0 : Matrix n n ℂ) * M * (0 : Matrix n n ℂ)ᴴ) = 0 by simp]
    rw [show QAlgorithms.traceNorm (0 : Matrix n n ℂ) = 0 by
      simp [QAlgorithms.traceNorm, cfc_zero]]
    simp
  · obtain ⟨U, hU, hUeq⟩ := (UPoly.traceNorm_dual_upoly (B * M * Bᴴ)).1.1
    have hsq : (0:ℝ) < ‖B‖ ^ 2 := by positivity
    set A : Matrix n n ℂ := (((‖B‖ ^ 2)⁻¹ : ℝ) : ℂ) • (Bᴴ * U * B) with hA
    have hUB : ‖U * B‖ = ‖B‖ := CStarRing.norm_coe_unitary_mul ⟨U, hU⟩ B
    have hmid : ‖Bᴴ * U * B‖ ≤ ‖B‖ ^ 2 := by
      rw [show Bᴴ * U * B = Bᴴ * (U * B) by noncomm_ring]
      refine le_trans (norm_mul_le _ _) ?_
      rw [hUB, Matrix.l2_opNorm_conjTranspose]
      rw [sq]
    have hnormA : ‖A‖ ≤ 1 := by
      rw [hA, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ hsq, mul_one]
      exact hmid
    have hbound := (UPoly.traceNorm_dual_upoly M).2 A (contraction_of_norm_le_one hnormA)
    have hcyc : (B * M * Bᴴ * U).trace = (M * (Bᴴ * U * B)).trace := by
      rw [show B * M * Bᴴ * U = B * (M * Bᴴ * U) by noncomm_ring, Matrix.trace_mul_comm,
        show M * Bᴴ * U * B = M * (Bᴴ * U * B) by noncomm_ring]
    have hcan : ((‖B‖ ^ 2 : ℝ) : ℂ) * ((((‖B‖ ^ 2)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hsq), Complex.ofReal_one]
    have hscale : (M * (Bᴴ * U * B)).trace = ((‖B‖ ^ 2 : ℝ) : ℂ) * (M * A).trace := by
      rw [hA, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      conv_rhs => rw [← mul_assoc, hcan, one_mul]
    rw [hUeq, hcyc, hscale, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsq)]
    exact mul_le_mul_of_nonneg_left hbound (le_of_lt hsq)

end TN

namespace CORE

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]



theorem traceNorm_zero : QAlgorithms.traceNorm (0 : Matrix n n ℂ) = 0 := by
  simp [QAlgorithms.traceNorm, cfc_zero]

/-- Iterated triangle inequality for the trace norm. -/
theorem traceNorm_sum_le {K : Type*} (s : Finset K) (f : K → Matrix n n ℂ) :
    QAlgorithms.traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, QAlgorithms.traceNorm (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [traceNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (TN.traceNorm_add_le _ _) (by linarith)


theorem idTensorSuperop_krausApply_add {m : ℕ} (K : Fin m → Matrix O I ℂ)
    (X Y : Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply K) (X + Y)
      = idTensorSuperop (R := I) (krausApply K) X
        + idTensorSuperop (R := I) (krausApply K) Y := by
  ext p q
  simp only [idTensorSuperop, Matrix.of_apply, Matrix.add_apply, krausApply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun i' _ => ?_)))
  ring

theorem idTensorSuperop_krausApply_zero {m : ℕ} (K : Fin m → Matrix O I ℂ) :
    idTensorSuperop (R := I) (krausApply K) (0 : Matrix (I × I) (I × I) ℂ) = 0 := by
  ext p q
  simp only [idTensorSuperop, Matrix.of_apply, Matrix.zero_apply]
  rw [show (Matrix.of fun (_ _ : I) => (0:ℂ)) = (0 : Matrix I I ℂ) from rfl]
  simp [krausApply]

/-- A Kraus map extended by a reference is additive over finite sums. -/
theorem idTensorSuperop_krausApply_sum {m : ℕ} {K' : Type*} (K : Fin m → Matrix O I ℂ)
    (s : Finset K') (f : K' → Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply K) (∑ k ∈ s, f k)
      = ∑ k ∈ s, idTensorSuperop (R := I) (krausApply K) (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [idTensorSuperop_krausApply_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, idTensorSuperop_krausApply_add, ih]

/-- **Columns of the square root decompose a positive semidefinite matrix into pure terms.** -/
theorem posSemidef_eq_sum_columns (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    rho = ∑ k : n, (Matrix.of fun p q =>
      (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) q k) : Matrix n n ℂ) := by
  have hS : (CFC.sqrt rho).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho)
  have hsq : CFC.sqrt rho * (CFC.sqrt rho)ᴴ = rho := by
    rw [hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self rho h.nonneg]
  ext p q
  have hL : rho p q = ∑ k : n, (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) q k) := by
    conv_lhs => rw [← hsq]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hL, Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.of_apply])

/-- The column norms of the square root sum to the trace. -/
theorem sum_sq_columns (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (∑ k : n, ∑ p : n, ‖(CFC.sqrt rho) p k‖ ^ 2) = rho.trace.re := by
  have hS : (CFC.sqrt rho).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho)
  have hsq : CFC.sqrt rho * (CFC.sqrt rho)ᴴ = rho := by
    rw [hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self rho h.nonneg]
  conv_rhs => rw [← hsq]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [Complex.re_sum]
  have hin : ∀ p : n, (∑ k : n, (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) p k)).re
      = ∑ k : n, ‖(CFC.sqrt rho) p k‖ ^ 2 := by
    intro p
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.mul_conj']
    simp [← Complex.ofReal_pow]
  rw [Finset.sum_congr rfl (fun p (_ : p ∈ Finset.univ) => hin p)]
  exact Finset.sum_comm


/-- A vector on reference-input, read as a matrix. -/
def reshape (psi : I × I → ℂ) : Matrix I I ℂ := Matrix.of fun r i => psi (r, i)

/-- **The Choi sandwich.** Extending a Kraus map by an untouched reference and feeding it a pure
state is the Choi matrix conjugated by the reshaped vector tensored with an identity. -/
theorem idTensorSuperop_pureDensity {m : ℕ} (K : Fin m → Matrix O I ℂ) (psi : I × I → ℂ) :
    idTensorSuperop (R := I) (krausApply K) (Matrix.of fun p q => psi p * conj (psi q))
      = (reshape psi ⊗ₖ (1 : Matrix O O ℂ)) * choi (krausApply K)
        * (reshape psi ⊗ₖ (1 : Matrix O O ℂ))ᴴ := by
  have hexp : ∀ (X Y Z : Matrix (I × O) (I × O) ℂ) (p q : I × O),
      (X * Y * Z) p q = ∑ a, ∑ b, X p a * Y a b * Z b q := by
    intro X Y Z p q
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  ext p q
  obtain ⟨r, o⟩ := p
  obtain ⟨r', o'⟩ := q
  have hL : idTensorSuperop (R := I) (krausApply K)
      (Matrix.of fun p q => psi p * conj (psi q)) (r, o) (r', o')
      = ∑ j, ∑ i', ∑ i, K j o i * (psi (r, i) * conj (psi (r', i'))) * conj (K j o' i') := by
    rw [idTensorSuperop]
    simp only [Matrix.of_apply, krausApply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  have hR : ((reshape psi ⊗ₖ (1 : Matrix O O ℂ)) * choi (krausApply K)
      * (reshape psi ⊗ₖ (1 : Matrix O O ℂ))ᴴ) (r, o) (r', o')
      = ∑ i, ∑ i', psi (r, i) * (∑ j, K j o i * conj (K j o' i')) * conj (psi (r', i')) := by
    rw [hexp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hcollapse : ∀ (k : O), (∑ b : I × O, (reshape psi ⊗ₖ (1 : Matrix O O ℂ)) (r, o) (i, k)
        * choi (krausApply K) (i, k) b
        * ((reshape psi ⊗ₖ (1 : Matrix O O ℂ))ᴴ) b (r', o'))
        = ∑ i', (reshape psi ⊗ₖ (1 : Matrix O O ℂ)) (r, o) (i, k)
          * choi (krausApply K) (i, k) (i', o') * conj (psi (r', i')) := by
      intro k
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      rw [Finset.sum_eq_single o']
      · simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, reshape, Matrix.of_apply,
          Matrix.one_apply_eq, mul_one, RCLike.star_def]
      · intro b _ hb
        simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ o') h
    rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hcollapse k)]
    rw [Finset.sum_eq_single o]
    · refine Finset.sum_congr rfl (fun i' _ => ?_)
      simp only [Matrix.kronecker_apply, reshape, Matrix.of_apply, Matrix.one_apply_eq, mul_one,
        choi, krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, RCLike.star_def]
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, ite_and, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    · intro b _ hb
      simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ o) h
  rw [hL, hR, Finset.sum_comm]
  have hswap : ∀ y : I, (∑ x : Fin m, ∑ i : I,
      K x o i * (psi (r, i) * conj (psi (r', y))) * conj (K x o' y))
      = ∑ i : I, ∑ x : Fin m,
        K x o i * (psi (r, i) * conj (psi (r', y))) * conj (K x o' y) :=
    fun _ => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hswap y), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem frobNorm_reshape_sq (psi : I × I → ℂ) :
    frobNorm (reshape psi) ^ 2 = ∑ p : I × I, ‖psi p‖ ^ 2 := by
  rw [frobNorm, Matrix.frobenius_norm_def]
  rw [show ((∑ i, ∑ j, ‖reshape psi i j‖ ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ 2
      = ∑ i, ∑ j, ‖reshape psi i j‖ ^ (2:ℝ) by
    rw [← Real.rpow_natCast (_ ^ (1 / (2:ℝ))) 2, ← Real.rpow_mul (by positivity)]
    norm_num]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rfl

/-- **The pure-state Choi bound.** -/
theorem traceNorm_pure_le {m m' : ℕ} (KF : Fin m → Matrix O I ℂ) (KG : Fin m' → Matrix O I ℂ)
    (psi : I × I → ℂ) :
    QAlgorithms.traceNorm (idTensorSuperop (R := I) (krausApply KF)
        (Matrix.of fun p q => psi p * conj (psi q))
      - idTensorSuperop (R := I) (krausApply KG)
        (Matrix.of fun p q => psi p * conj (psi q)))
      ≤ (∑ p : I × I, ‖psi p‖ ^ 2)
        * QAlgorithms.traceNorm (choi (krausApply KF) - choi (krausApply KG)) := by
  set A : Matrix (I × O) (I × O) ℂ := reshape psi ⊗ₖ (1 : Matrix O O ℂ) with hAdef
  have hdiff : idTensorSuperop (R := I) (krausApply KF)
        (Matrix.of fun p q => psi p * conj (psi q))
      - idTensorSuperop (R := I) (krausApply KG)
        (Matrix.of fun p q => psi p * conj (psi q))
      = A * (choi (krausApply KF) - choi (krausApply KG)) * Aᴴ := by
    rw [idTensorSuperop_pureDensity, idTensorSuperop_pureDensity, hAdef,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  refine le_trans (TN.traceNorm_conj_le A _) ?_
  have hAsq : specNorm A ^ 2 ≤ ∑ p : I × I, ‖psi p‖ ^ 2 := by
    have hk : specNorm A ≤ specNorm (reshape psi) := by
      rw [hAdef]
      exact KR.specNorm_kronecker_one (reshape psi)
    have hfr : specNorm (reshape psi) ≤ frobNorm (reshape psi) :=
      SF.specNorm_le_frobNorm (reshape psi)
    calc specNorm A ^ 2 ≤ frobNorm (reshape psi) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg A) (le_trans hk hfr) 2
      _ = ∑ p : I × I, ‖psi p‖ ^ 2 := frobNorm_reshape_sq psi
  have hnn : 0 ≤ QAlgorithms.traceNorm (choi (krausApply KF) - choi (krausApply KG)) :=
    TN.traceNorm_nonneg _
  exact mul_le_mul_of_nonneg_right hAsq hnn

/-- The core bound, given any decomposition into pure terms of total weight one. -/
theorem traceNorm_idTensor_le_aux {m m' : ℕ} (KF : Fin m → Matrix O I ℂ)
    (KG : Fin m' → Matrix O I ℂ) (psis : (I × I) → (I × I) → ℂ)
    (rho : Matrix (I × I) (I × I) ℂ)
    (hrho : rho = ∑ k : I × I, (Matrix.of fun p q => psis k p * conj (psis k q)
      : Matrix (I × I) (I × I) ℂ))
    (hsum : (∑ k : I × I, ∑ p : I × I, ‖psis k p‖ ^ 2) = 1) :
    QAlgorithms.traceNorm (idTensorSuperop (R := I) (krausApply KF) rho
        - idTensorSuperop (R := I) (krausApply KG) rho)
      ≤ QAlgorithms.traceNorm (choi (krausApply KF) - choi (krausApply KG)) := by
  subst hrho
  rw [idTensorSuperop_krausApply_sum, idTensorSuperop_krausApply_sum, ← Finset.sum_sub_distrib]
  refine le_trans (traceNorm_sum_le Finset.univ _) ?_
  refine le_trans (Finset.sum_le_sum (fun k _ => traceNorm_pure_le KF KG (psis k))) ?_
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **The core Choi bound for an arbitrary density matrix.** -/
theorem traceNorm_idTensor_le {m m' : ℕ} (KF : Fin m → Matrix O I ℂ) (KG : Fin m' → Matrix O I ℂ)
    (rho : Matrix (I × I) (I × I) ℂ) (hrho : IsDensityMatrix rho) :
    QAlgorithms.traceNorm (idTensorSuperop (R := I) (krausApply KF) rho
        - idTensorSuperop (R := I) (krausApply KG) rho)
      ≤ QAlgorithms.traceNorm (choi (krausApply KF) - choi (krausApply KG)) := by
  refine traceNorm_idTensor_le_aux KF KG (fun k p => (CFC.sqrt rho) p k) rho
    (posSemidef_eq_sum_columns rho hrho.1) ?_
  rw [sum_sq_columns rho hrho.1, hrho.2]
  simp

/-- A one-dimensional projector is a density matrix. -/
theorem isDensityMatrix_unit (p : I × I) :
    IsDensityMatrix ((Matrix.of fun (a : I × I) (_ : Unit) => if a = p then (1:ℂ) else 0)
      * (Matrix.of fun (a : I × I) (_ : Unit) => if a = p then (1:ℂ) else 0)ᴴ) := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Finset.univ_unique, Finset.sum_singleton, RCLike.star_def]
  simp [Finset.sum_ite_eq', apply_ite conj]

/-- `sourceChoi` is `choiState` reindexed by the swap. -/
theorem sourceChoi_eq (E : Superop I O) :
    sourceChoi E = (choiState E).submatrix (Equiv.prodComm O I) (Equiv.prodComm O I) := by
  ext p q
  rfl

theorem traceNorm_sourceChoi_sub (F G : Superop I O) :
    QAlgorithms.traceNorm (sourceChoi F - sourceChoi G)
      = (Fintype.card I : ℝ)⁻¹ * QAlgorithms.traceNorm (choi F - choi G) := by
  have hsub : sourceChoi F - sourceChoi G
      = ((choiState F - choiState G)).submatrix (Equiv.prodComm O I) (Equiv.prodComm O I) := by
    rw [sourceChoi_eq, sourceChoi_eq]
    ext p q
    simp [Matrix.sub_apply]
  rw [hsub, UPoly.traceNorm_submatrix_equiv]
  have hcs : choiState F - choiState G = ((Fintype.card I : ℂ))⁻¹ • (choi F - choi G) := by
    rw [choiState, choiState, ← smul_sub]
  rw [hcs, TN.traceNorm_smul]
  congr 1
  rw [norm_inv, Complex.norm_natCast]

/-- **Lemma II.3: the normalized Choi bound on the diamond distance.** -/
theorem choi_diamond_bound_core [Nonempty I] [Nonempty O]
    (F G : Superop I O) (hF : IsChannel F) (hG : IsChannel G) :
    2 * diamondDistance F G ≤ 2 * (Fintype.card I : ℝ)
      * QAlgorithms.traceNorm (sourceChoi F - sourceChoi G) := by
  obtain ⟨mF, KF, hkF, hrepF⟩ := hF
  obtain ⟨mG, KG, hkG, hrepG⟩ := hG
  have hFe : F = krausApply KF := funext hrepF
  have hGe : G = krausApply KG := funext hrepG
  have hcard : (0:ℝ) < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := I)
  rw [traceNorm_sourceChoi_sub]
  have hR : 2 * (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)⁻¹
      * QAlgorithms.traceNorm (choi F - choi G))
      = 2 * QAlgorithms.traceNorm (choi F - choi G) := by
    field_simp
  rw [hR]
  have hnn : 0 ≤ QAlgorithms.traceNorm (choi F - choi G) := TN.traceNorm_nonneg _
  have hbound : diamondDistance F G ≤ QAlgorithms.traceNorm (choi F - choi G) / 2 := by
    rw [diamondDistance]
    refine csSup_le ?_ ?_
    · obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨_, ⟨_, isDensityMatrix_unit (i, i), rfl⟩⟩
    · rintro v ⟨rho, hrho, rfl⟩
      have hc := traceNorm_idTensor_le KF KG rho hrho
      rw [← hFe, ← hGe] at hc
      linarith
  linarith

end CORE

end POLY
end

-- ===== the target theorem, at top level =====

noncomputable section

open QAlgorithms.Papers.Independent.Intake100.P57 (sourceChoi)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

theorem solution {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Nonempty I] [Nonempty O]
    (F G : Superop I O) (hF : IsChannel F) (hG : IsChannel G) :
    2 * diamondDistance F G ≤ 2 * (Fintype.card I : ℝ) *
      traceNorm (sourceChoi F - sourceChoi G) :=
  POLY.CORE.choi_diamond_bound_core F G hF hG

end
