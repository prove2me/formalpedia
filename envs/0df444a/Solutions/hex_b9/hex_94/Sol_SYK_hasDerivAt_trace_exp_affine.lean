-- Prove2me | solution 1 for SYK.hasDerivAt_trace_exp_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:54.393446+00:00
-- url     : https://prove2.me/submissions/1e60d875-587d-4866-befb-8442e82becfc

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
namespace SYK
section FiniteDimensionalGibbs
variable {d : Type*} [Fintype d] [DecidableEq d]
section PhysicalGibbs
end PhysicalGibbs
section TraceExponentialDerivative
variable {d : Type*} [Fintype d] [DecidableEq d]
omit [DecidableEq d] in
@[simp]
private theorem matrixTraceCLM_apply (A : Matrix d d ℂ) :
    matrixTraceCLM A = Matrix.trace A := rfl
private theorem trace_pow_mul_cycle (A B : Matrix d d ℂ)
    {n i : ℕ} (hi : i ≤ n) :
    Matrix.trace (A ^ (n - i) * B * A ^ i) =
      Matrix.trace (B * A ^ n) := by
  calc
    Matrix.trace (A ^ (n - i) * B * A ^ i) =
        Matrix.trace (A ^ i * A ^ (n - i) * B) :=
      Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace (A ^ n * B) := by
      congr 1
      rw [← pow_add, Nat.add_sub_of_le hi]
    _ = Matrix.trace (B * A ^ n) := Matrix.trace_mul_comm _ _
private theorem hasDerivAt_trace_exp_term
    [Nonempty d]
    (A B : Matrix d d ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ matrixTraceCLM
        (((((n + 1).factorial : ℝ))⁻¹) •
          (A + s • B) ^ (n + 1)))
      (matrixTraceCLM
        ((((n.factorial : ℝ))⁻¹) •
          (B * (A + t • B) ^ n))) t := by
  letI : NormedAddCommGroup (Matrix d d ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix d d ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedSpace
  have hpath : HasDerivAt (fun s : ℝ ↦ A + s • B) B t := by
    convert (hasDerivAt_const t A).add ((hasDerivAt_id t).smul_const B) using 1 <;>
      first | rfl | simp
  have hpow := hpath.fun_pow' (n + 1)
  have hscaled := hpow.const_smul (((n + 1).factorial : ℝ)⁻¹)
  have htrace : HasDerivAt
      (fun s : ℝ ↦ matrixTraceCLM
        (((n + 1).factorial : ℝ)⁻¹ • (A + s • B) ^ (n + 1)))
      (matrixTraceCLM
        (((n + 1).factorial : ℝ)⁻¹ •
          ∑ i ∈ Finset.range (n + 1),
            (A + t • B) ^ ((n + 1).pred - i) * B *
              (A + t • B) ^ i)) t := by
    convert (matrixTraceCLM (d := d)).hasFDerivAt.comp_hasDerivAt t hscaled using 1 <;>
      rfl
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      Matrix.trace
          ((A + t • B) ^ ((n + 1).pred - i) * B *
            (A + t • B) ^ i) =
        Matrix.trace (B * (A + t • B) ^ n) := by
    simpa using trace_pow_mul_cycle (A + t • B) B (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hsum :
      ∑ i ∈ Finset.range (n + 1),
          Matrix.trace
            ((A + t • B) ^ ((n + 1).pred - i) * B *
              (A + t • B) ^ i) =
        ∑ _i ∈ Finset.range (n + 1),
          Matrix.trace (B * (A + t • B) ^ n) := by
    exact Finset.sum_congr rfl fun i hi ↦ hterm i hi
  have hderiv :
      matrixTraceCLM
          (((n + 1).factorial : ℝ)⁻¹ •
            ∑ i ∈ Finset.range (n + 1),
              (A + t • B) ^ ((n + 1).pred - i) * B *
                (A + t • B) ^ i) =
        matrixTraceCLM
          ((n.factorial : ℝ)⁻¹ • (B * (A + t • B) ^ n)) := by
    simp only [matrixTraceCLM_apply, map_smul, Matrix.trace_sum]
    rw [hsum]
    rw [Finset.sum_const, Finset.card_range]
    rw [Nat.factorial_succ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    push_cast
    ring
  rw [← hderiv]
  convert htrace using 1
end TraceExponentialDerivative
end FiniteDimensionalGibbs
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK
theorem _root_.solution [Nonempty d]
    (A B : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.trace (NormedSpace.exp (A + s • B)))
      (Matrix.trace (B * NormedSpace.exp (A + t • B))) t := by
  letI : NormedAddCommGroup (Matrix d d ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix d d ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedSpace
  let C : ℝ → Matrix d d ℂ := fun s ↦ A + s • B
  let g : ℕ → ℝ → ℂ := fun n s ↦ matrixTraceCLM
    ((((n + 1).factorial : ℝ)⁻¹) • C s ^ (n + 1))
  let g' : ℕ → ℝ → ℂ := fun n s ↦ matrixTraceCLM
    (((n.factorial : ℝ)⁻¹) • (B * C s ^ n))
  let R : ℝ := ‖A‖ + (|t| + 1) * ‖B‖
  let K : ℝ := ‖matrixTraceCLM (d := d)‖ * ‖B‖
  let u : ℕ → ℝ := fun n ↦ K * ‖((n.factorial : ℝ)⁻¹)‖ * R ^ n
  have hR : 0 ≤ R := by positivity
  have hK : 0 ≤ K := by positivity
  have hu : Summable u := by
    have h := NormedSpace.norm_expSeries_summable'
      (𝕂 := ℝ) (𝔸 := ℝ) R
    have h' := h.mul_left K
    simpa [u, norm_smul, abs_of_nonneg hR, mul_assoc] using h'
  have hCnorm {y : ℝ} (hy : y ∈ Set.Ioo (t - 1) (t + 1)) : ‖C y‖ ≤ R := by
    have hyt : |y - t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have hyabs : |y| ≤ |t| + 1 := by
      calc
        |y| = |t + (y - t)| := by ring_nf
        _ ≤ |t| + |y - t| := abs_add_le _ _
        _ ≤ |t| + 1 := by linarith
    calc
      ‖C y‖ = ‖A + y • B‖ := rfl
      _ ≤ ‖A‖ + ‖y • B‖ := norm_add_le _ _
      _ = ‖A‖ + |y| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R := by
        dsimp [R]
        gcongr
  have hg (n : ℕ) (y : ℝ) (_hy : y ∈ Set.Ioo (t - 1) (t + 1)) :
      HasDerivAt (g n) (g' n y) y := by
    simpa [g, g', C] using hasDerivAt_trace_exp_term A B n y
  have hg_bound (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (t - 1) (t + 1)) :
      ‖g' n y‖ ≤ u n := by
    have hpow : ‖C y ^ n‖ ≤ R ^ n := by
      exact (norm_pow_le (C y) n).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hCnorm hy) n)
    calc
      ‖g' n y‖ = ‖matrixTraceCLM
          (((n.factorial : ℝ)⁻¹) • (B * C y ^ n))‖ := rfl
      _ ≤ ‖matrixTraceCLM (d := d)‖ *
          ‖((n.factorial : ℝ)⁻¹) • (B * C y ^ n)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖matrixTraceCLM (d := d)‖ *
          (‖((n.factorial : ℝ)⁻¹)‖ * ‖B * C y ^ n‖) := by
        rw [norm_smul]
      _ ≤ ‖matrixTraceCLM (d := d)‖ *
          (‖((n.factorial : ℝ)⁻¹)‖ * (‖B‖ * ‖C y ^ n‖)) := by
        gcongr
        exact norm_mul_le _ _
      _ ≤ ‖matrixTraceCLM (d := d)‖ *
          (‖((n.factorial : ℝ)⁻¹)‖ * (‖B‖ * R ^ n)) := by
        gcongr
      _ = u n := by simp [u, K]; ring
  have hg0 : Summable fun n ↦ g n t := by
    have htail : Summable fun n : ℕ ↦
        (((n + 1).factorial : ℝ)⁻¹) • C t ^ (n + 1) := by
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (C t)).comp_injective
        Nat.succ_injective
    rcases htail with ⟨a, ha⟩
    refine ⟨matrixTraceCLM (d := d) a, ?_⟩
    simpa [g, Function.comp_def] using
      ha.map (matrixTraceCLM (d := d)) (matrixTraceCLM (d := d)).continuous
  have htmem : t ∈ Set.Ioo (t - 1) (t + 1) := by constructor <;> linarith
  have htailDeriv : HasDerivAt (fun s ↦ ∑' n, g n s) (∑' n, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg hg_bound htmem hg0 htmem
  have hfull (s : ℝ) : Summable fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹) • C s ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (C s)
  have hfun (s : ℝ) :
      Matrix.trace (NormedSpace.exp (C s)) =
        Matrix.trace (1 : Matrix d d ℂ) + ∑' n, g n s := by
    rw [show NormedSpace.exp (C s) =
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • C s ^ n by
      simpa using congrFun (NormedSpace.exp_eq_tsum ℝ) (C s)]
    change matrixTraceCLM (d := d)
      (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • C s ^ n) = _
    rw [ContinuousLinearMap.map_tsum (matrixTraceCLM (d := d)) (hfull s)]
    have htrace : Summable fun n : ℕ ↦ matrixTraceCLM (d := d)
        (((n.factorial : ℝ)⁻¹) • C s ^ n) := by
      rcases hfull s with ⟨a, ha⟩
      exact ⟨matrixTraceCLM (d := d) a,
        ha.map (matrixTraceCLM (d := d)) (matrixTraceCLM (d := d)).continuous⟩
    rw [← htrace.sum_add_tsum_nat_add 1]
    simp [g]
  have hderiv :
      (∑' n, g' n t) =
        Matrix.trace (B * NormedSpace.exp (C t)) := by
    let a : ℕ → Matrix d d ℂ := fun n ↦
      ((n.factorial : ℝ)⁻¹) • C t ^ n
    have ha : Summable a := hfull t
    have hBa : Summable fun n ↦ B * a n := ha.mul_left B
    calc
      (∑' n, g' n t) =
          ∑' n, matrixTraceCLM (d := d) (B * a n) := by
        congr 1
        funext n
        simp [g', a, Algebra.mul_smul_comm]
      _ = matrixTraceCLM (d := d) (∑' n, B * a n) :=
        (ContinuousLinearMap.map_tsum (matrixTraceCLM (d := d)) hBa).symm
      _ = matrixTraceCLM (d := d) (B * ∑' n, a n) := by
        congr 1
        exact (ha.hasSum.mul_left B).tsum_eq
      _ = Matrix.trace (B * NormedSpace.exp (C t)) := by
        rw [show NormedSpace.exp (C t) = ∑' n, a n by
          simpa [a] using congrFun (NormedSpace.exp_eq_tsum ℝ) (C t)]
        rfl
  have hsum := (hasDerivAt_const t (Matrix.trace (1 : Matrix d d ℂ))).add htailDeriv
  rw [hderiv] at hsum
  have hsum' : HasDerivAt
      ((fun _s : ℝ ↦ Matrix.trace (1 : Matrix d d ℂ)) +
        fun s ↦ ∑' n, g n s)
      (Matrix.trace (B * NormedSpace.exp (C t))) t := by
    simpa only [zero_add] using hsum
  refine hsum'.congr_of_eventuallyEq ?_
  filter_upwards with s
  simpa [C] using hfun s
end SYK
