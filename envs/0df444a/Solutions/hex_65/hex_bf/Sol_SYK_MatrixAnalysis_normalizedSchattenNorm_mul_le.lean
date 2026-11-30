-- Prove2me | solution 1 for SYK.MatrixAnalysis.normalizedSchattenNorm_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:07.058541+00:00
-- url     : https://prove2.me/submissions/ecdf0d81-82e7-457f-8a47-815b178880db

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_01.hex_ea.Thm_SYK_MatrixAnalysis_schatten_holder

section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SYK.MatrixAnalysis.PositiveTrace
open scoped Matrix.Norms.L2Operator
namespace SYK.MatrixAnalysis.ExpAux
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
section
open scoped ComplexOrder
end
end SYK.MatrixAnalysis.ExpAux
namespace SYK.MatrixAnalysis.SVDAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
open Polynomial
private theorem sv_nonneg (T : E →ₗ[𝕜] E) (i : Fin (Module.finrank 𝕜 E)) :
    0 ≤ sv T i := T.singularValues_nonneg i
private theorem singularValues_sum_rpow (T : E →ₗ[𝕜] E) {p : ℝ} (hp : 0 < p) :
    T.singularValues.sum (fun _ s => s ^ p) =
      ∑ i : Fin (Module.finrank 𝕜 E), sv T i ^ p := by
  unfold sv
  have hfin : (∑ i : Fin (Module.finrank 𝕜 E), T.singularValues (i : ℕ) ^ p) =
      ∑ i ∈ Finset.range (Module.finrank 𝕜 E), T.singularValues i ^ p := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin]
  refine T.singularValues.sum_of_support_subset
    (s := Finset.range (Module.finrank 𝕜 E)) ?_ (fun _ (s : ℝ) => s ^ p) ?_
  · intro i hi
    by_contra h
    have hz := T.singularValues_of_finrank_le (Nat.le_of_not_gt (Finset.mem_range.not.mp h))
    exact (Finsupp.mem_support_iff.mp hi) hz
  · intro i hi
    simp [Real.zero_rpow hp.ne']
end SYK.MatrixAnalysis.SVDAux
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace Schatten
variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end Schatten
namespace SchattenAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
private theorem sum_sv_rpow_eq_sum_range (T : E →ₗ[𝕜] E) (p : ℝ) :
    ∑ i : Fin (Module.finrank 𝕜 E), SVDAux.sv T i ^ p =
      ∑ i ∈ Finset.range (Module.finrank 𝕜 E), T.singularValues i ^ p :=
  Fin.sum_univ_eq_sum_range (fun i => T.singularValues i ^ p) _
private theorem holder (T S : E →ₗ[𝕜] E) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hrecip : 1 / r = 1 / p + 1 / q) :
    (∑ i : Fin (Module.finrank 𝕜 E), SVDAux.sv (T ∘ₗ S) i ^ r) ^ (1 / r) ≤
      (∑ i : Fin (Module.finrank 𝕜 E), SVDAux.sv T i ^ p) ^ (1 / p) *
        (∑ i : Fin (Module.finrank 𝕜 E), SVDAux.sv S i ^ q) ^ (1 / q) := by
  simp only [sum_sv_rpow_eq_sum_range]
  exact schatten_holder T S hp hq hr hrecip
end SchattenAux
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
private theorem normalizedSchattenNorm_eq_sum {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    normalizedSchattenNorm p A =
      ((∑ i, SVDAux.sv (Matrix.toEuclideanLin A) i ^ p) / (Fintype.card n : ℝ)) ^ (1 / p) := by
  unfold normalizedSchattenNorm Schatten.normalizedNorm Schatten.powerSum
  rw [SVDAux.singularValues_sum_rpow _ hp,
    show (Module.finrank 𝕜 (EuclideanSpace 𝕜 n) : ℝ) = Fintype.card n by
      rw [finrank_euclideanSpace]]
private theorem toEuclideanLin_mul' (A B : Matrix n n 𝕜) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul _ (EuclideanSpace.basisFun n 𝕜).toBasis]
private theorem sum_sv_rpow_nonneg (A : Matrix n n 𝕜) (p : ℝ) :
    0 ≤ ∑ i, SVDAux.sv (Matrix.toEuclideanLin A) i ^ p :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (SVDAux.sv_nonneg _ i) _
section WordBounds
open scoped Nat
section
open scoped ComplexOrder
end
end WordBounds
end
end SYK.MatrixAnalysis
end
end
end

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
namespace SYK.MatrixAnalysis
theorem _root_.solution
    [Nonempty n]
    {p q r : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hrecip : 1 / r = 1 / p + 1 / q)
    (A B : Matrix n n 𝕜) :
    normalizedSchattenNorm r (A * B) ≤
      normalizedSchattenNorm p A * normalizedSchattenNorm q B := by
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := SchattenAux.holder (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) hp hq hr hrecip
  rw [← toEuclideanLin_mul'] at h
  have hNr : (Fintype.card n : ℝ) ^ (1 / r) =
      (Fintype.card n : ℝ) ^ (1 / p) * (Fintype.card n : ℝ) ^ (1 / q) := by
    rw [hrecip, Real.rpow_add hN]
  rw [normalizedSchattenNorm_eq_sum (by linarith), normalizedSchattenNorm_eq_sum (by linarith),
    normalizedSchattenNorm_eq_sum (by linarith),
    Real.div_rpow (sum_sv_rpow_nonneg (A * B) r) hN.le,
    Real.div_rpow (sum_sv_rpow_nonneg A p) hN.le, Real.div_rpow (sum_sv_rpow_nonneg B q) hN.le,
    div_mul_div_comm, hNr]
  have hpos : 0 < (Fintype.card n : ℝ) ^ (1 / p) * (Fintype.card n : ℝ) ^ (1 / q) :=
    mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)
  exact div_le_div_of_nonneg_right h hpos.le
end SYK.MatrixAnalysis
