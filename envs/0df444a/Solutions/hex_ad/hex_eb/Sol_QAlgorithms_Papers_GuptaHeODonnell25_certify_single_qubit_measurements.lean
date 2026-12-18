-- Prove2me | solution 1 for QAlgorithms.Papers.GuptaHeODonnell25.certify_single_qubit_measurements
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-17T23:28:45.078825+00:00
-- url     : https://prove2.me/submissions/1dae0467-b014-442e-b777-351e3f133600

import Mathlib
import Definitions.hex_e8.hex_f3.Def_QAlgorithms_Defs_SingleQubitCert

-- === CslibMini ===
section

/-! Minimal prelude providing the `Cslib.Quantum` API used by the ported
arXiv:2506.11355 formalization. -/

open scoped MatrixOrder ComplexOrder

theorem _root_.Matrix.PosSemidef.trace_mul_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

theorem _root_.PMF.sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i), h, ENNReal.toReal_one]

namespace Cslib.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-- The `n`-qubit state space. -/
abbrev Qubits (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- The computational basis state `|x⟩`. -/
noncomputable def ket {ι : Type*} [DecidableEq ι] (x : ι) : EuclideanSpace ℂ ι :=
  EuclideanSpace.single x 1

@[simp] theorem ket_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket]

@[simp] theorem norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : ‖ket x‖ = 1 := by
  simp [ket]

/-- A density matrix: positive semidefinite with trace one. -/
structure IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop where
  posSemidef : ρ.PosSemidef
  trace_eq_one : ρ.trace = 1

/-- The pure state `|ψ⟩⟨ψ|`, with entries `ψᵢ conj ψⱼ`. -/
noncomputable def pureState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  vecMulVec ψ.ofLp (star ψ.ofLp)

@[simp] theorem pureState_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (i j : ι) :
    pureState ψ i j = ψ.ofLp i * star (ψ.ofLp j) := by
  rfl

theorem posSemidef_pureState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem trace_pureState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [pureState, Matrix.trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem isDensityMatrix_pureState {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : IsDensityMatrix (pureState ψ) :=
  ⟨posSemidef_pureState ψ, by rw [trace_pureState, hψ]; norm_num⟩

theorem pureState_mul_self_of_norm_eq_one {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  rw [pureState, Matrix.vecMulVec_mul_vecMulVec]
  have hdot : (star ψ.ofLp ⬝ᵥ ψ.ofLp) = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [dotProduct_comm, h, hψ]
    simp
  rw [hdot, one_smul]

/-- A positive-operator-valued measurement. -/
@[ext]
structure POVM (A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] where
  effect : A → Matrix ι ι ℂ
  posSemidef : ∀ a, (effect a).PosSemidef
  sum_effect : ∑ a, effect a = 1

namespace POVM

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

noncomputable def prob (M : POVM A ι) (ψ : EuclideanSpace ℂ ι) (a : A) : ℝ :=
  (star ψ.ofLp ⬝ᵥ (M.effect a *ᵥ ψ.ofLp)).re

noncomputable def densityProb (M : POVM A ι) (ρ : Matrix ι ι ℂ) (a : A) : ℝ :=
  (M.effect a * ρ).trace.re

theorem densityProb_nonneg (M : POVM A ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (a : A) :
    0 ≤ M.densityProb ρ a := by
  rw [densityProb]
  exact (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg (M.posSemidef a) hρ)).1

theorem sum_densityProb (M : POVM A ι) (ρ : Matrix ι ι ℂ) :
    ∑ a, M.densityProb ρ a = ρ.trace.re := by
  simp only [densityProb, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    M.sum_effect, Matrix.one_mul]

theorem densityProb_smul (M : POVM A ι) (c : ℝ) (ρ : Matrix ι ι ℂ) (a : A) :
    M.densityProb (c • ρ) a = c * M.densityProb ρ a := by
  simp [densityProb, Matrix.trace_smul]

theorem densityProb_add (M : POVM A ι) (ρ σ : Matrix ι ι ℂ) (a : A) :
    M.densityProb (ρ + σ) a = M.densityProb ρ a + M.densityProb σ a := by
  simp [densityProb, Matrix.mul_add, Matrix.trace_add]

theorem densityProb_sum {B : Type*} [Fintype B] (M : POVM A ι)
    (s : Finset B) (ρ : B → Matrix ι ι ℂ) (b : A) :
    M.densityProb (∑ a ∈ s, ρ a) b = ∑ a ∈ s, M.densityProb (ρ a) b := by
  simp [densityProb, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem densityProb_pureState (M : POVM A ι) (ψ : EuclideanSpace ℂ ι) (a : A) :
    M.densityProb (pureState ψ) a = M.prob ψ a := by
  have hp : pureState ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext i j
    exact pureState_apply ψ i j
  rw [densityProb, hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

/-- Randomly select a measurement using an independent finite classical draw. -/
noncomputable def mixture {B : Type*} [Fintype B] (p : PMF B) (M : B → POVM A ι) :
    POVM A ι where
  effect a := ∑ b, (p b).toReal • (M b).effect a
  posSemidef a := posSemidef_sum Finset.univ fun b _ =>
    ((M b).posSemidef a).smul ENNReal.toReal_nonneg
  sum_effect := by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, POVM.sum_effect, ← Finset.sum_smul,
      PMF.sum_toReal, one_smul]

/-- The effect of a randomized measurement is the probability-weighted sum of effects. -/
theorem mixture_effect {B : Type*} [Fintype B] (p : PMF B) (M : B → POVM A ι) (a : A) :
    (mixture p M).effect a = ∑ b, (p b).toReal • (M b).effect a := by
  rfl

end POVM

/-- The computational-basis POVM. -/
noncomputable def basis {ι : Type*} [Fintype ι] [DecidableEq ι] : POVM ι ι where
  effect x := Matrix.single x x 1
  posSemidef x := by
    have : Matrix.single x x (1 : ℂ) =
        (Matrix.single x x 1)ᴴ * Matrix.single x x 1 := by
      rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  sum_effect := Matrix.sum_single_one

end Cslib.Quantum
end

-- === TauCetiMini ===
section


open Matrix Complex
open scoped ComplexConjugate

namespace TauCeti

/-- The **Pauli map** `x ↦ x₀ σ₁ + x₁ σ₂ + x₂ σ₃` from `ℝ³` to the `2 × 2` complex matrices. -/
def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The entries of the Pauli map. -/
theorem pauli_apply (x : Fin 3 → ℝ) :
    pauli x = !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)] :=
  (rfl)

/-- The coordinates `(Re A₁₀, Im A₁₀, Re A₀₀)` of a `2 × 2` complex matrix `A`. -/
def pauliCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A 1 0).re, (A 1 0).im, (A 0 0).re]
  map_add' A B := by
    ext i
    fin_cases i <;> simp
  map_smul' c A := by
    ext i
    fin_cases i <;> simp

/-- The entries of `TauCeti.pauliCoord`. -/
theorem pauliCoord_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoord A = ![(A 1 0).re, (A 1 0).im, (A 0 0).re] :=
  (rfl)

/-- The Pauli coordinates of `pauli x` are `x`. -/
@[simp]
theorem pauliCoord_pauli (x : Fin 3 → ℝ) : pauliCoord (pauli x) = x := by
  ext i
  fin_cases i <;> simp [pauliCoord_apply, pauli_apply]

/-- The Pauli map is injective. -/
theorem pauli_injective : Function.Injective pauli :=
  Function.LeftInverse.injective pauliCoord_pauli

/-- The Pauli map takes Hermitian values. -/
theorem isHermitian_pauli (x : Fin 3 → ℝ) : (pauli x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply, Complex.ext_iff]

/-- The Pauli map takes traceless values. -/
@[simp]
theorem trace_pauli (x : Fin 3 → ℝ) : (pauli x).trace = 0 := by
  simp [pauli_apply, trace_fin_two]

/-- A traceless Hermitian `2 × 2` matrix is the image under the Pauli map of its Pauli
coordinates. -/
theorem pauli_pauliCoord {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) : pauli (pauliCoord A) = A := by
  have h01 : A 0 1 = conj (A 1 0) := by simpa using (congrFun₂ hA 0 1).symm
  have h00 : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 0 0)
    simp only [conjTranspose_apply, star_def, conj_im] at this
    linarith
  have h11 : A 1 1 = -A 0 0 := by
    rw [trace_fin_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli_apply, pauliCoord_apply, Complex.ext_iff, h01, h11, h00]

/-- The **product formula** of the Pauli map:
`pauli x * pauli y = (x ⬝ᵥ y) • 1 + i • pauli (x ⨯₃ y)`. -/
theorem pauli_mul_pauli (x y : Fin 3 → ℝ) :
    pauli x * pauli y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      I • pauli (x ⨯₃ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The trace form of the Pauli map is twice the dot product. -/
theorem trace_pauli_mul_pauli (x y : Fin 3 → ℝ) :
    (pauli x * pauli y).trace = 2 * ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [pauli_mul_pauli, trace_add, trace_smul, trace_smul, trace_pauli, trace_one]
  simp [mul_comm]

end TauCeti
end

-- === Defs ===


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


/-!
# Core Definitions for Single-Qubit Quantum State Certification (`arXiv:2506.11355`)

Core quantum-state, single-qubit basis, decision tree (DT) basis, phase-state,
product-projector oracle (`def:access model`), and adaptive single-qubit measurement protocol
definitions used across the formalization of Meghal Gupta, William He, and Ryan O'Donnell,
*Few Single-Qubit Measurements Suffice to Certify Any Quantum State* (`arXiv:2506.11355`).

## Main definitions

* `Qubit`: the single-qubit Hilbert space `EuclideanSpace ℂ Bool`.
* `SingleQubitBasis`: an orthonormal pair of single-qubit states `{|b⟩, |b⊥⟩}`.
* `pureStateFidelity`: fidelity `⟨hyp|ρ|hyp⟩` of a density matrix `ρ` with a pure state `|hyp⟩`.
* `DTBasis`: inductive depth-`n` binary decision tree basis for `n` qubits (Section 2.1).
* `IsPhaseState`: phase-state predicate with respect to a finite orthonormal basis (Section 2.1).
* `SingleQubitProjector`, `ProductProjectorQuery`, `stateOracle`: the product-projector oracle
  access model (`def:access model`, Section 2.4).
* `SingleQubitAdaptive`, `OracleSingleQubitProtocol`: adaptive single-qubit measurement protocols
  with explicit query, measurement, and step counts, compiling to genuine `Cslib.Quantum.POVM`s.
-/

section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Single-qubit states, bases, and fidelity -/

/-- The single-qubit Hilbert space `ℂ²`, indexed by `Bool` (`false = 0`, `true = 1`). -/
abbrev Qubit : Type := EuclideanSpace ℂ Bool

/-- Computational basis state `|0⟩` for a single qubit. -/
noncomputable def ketZero : Qubit := ket false

/-- Computational basis state `|1⟩` for a single qubit. -/
noncomputable def ketOne : Qubit := ket true

/-- Plus state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : Qubit :=
  WithLp.toLp 2 (fun _ : Bool ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Minus state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦
    if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Y-eigenstate `|i⟩ = (|0⟩ + i |1⟩) / √2`. -/
noncomputable def ketI : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦
    if b then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

@[simp]
theorem ketZero_ofLp (b : Bool) : ketZero.ofLp b = if b = false then 1 else 0 := by
  simp [ketZero, ket_apply]

@[simp]
theorem ketOne_ofLp (b : Bool) : ketOne.ofLp b = if b = true then 1 else 0 := by
  simp [ketOne, ket_apply]

@[simp]
theorem ketPlus_ofLp (b : Bool) : ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem ketMinus_ofLp (b : Bool) :
    ketMinus.ofLp b =
      if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem ketI_ofLp (b : Bool) :
    ketI.ofLp b = if b then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

/-- Norm of `|0⟩` is `1`. -/
theorem norm_ketZero : ‖ketZero‖ = 1 := norm_ket false

/-- Norm of `|1⟩` is `1`. -/
theorem norm_ketOne : ‖ketOne‖ = 1 := norm_ket true

/-- Norm of `|+⟩` is `1`. -/
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketPlus_ofLp, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

/-- Norm of `|-⟩` is `1`. -/
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketMinus_ofLp, ↓reduceIte, Bool.false_eq_true, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketMinus]

/-- Norm of `|i⟩` is `1`. -/
theorem norm_ketI : ‖ketI‖ = 1 := by
  have hsq : ‖ketI‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketI_ofLp, ↓reduceIte, Bool.false_eq_true, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketI]

/-- Canonical orthogonal complement `(-conj ψ₁, conj ψ₀)` of a single-qubit vector `ψ`. -/
noncomputable def orthoQubit (ψ : Qubit) : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦ if b then star (ψ.ofLp false) else -star (ψ.ofLp true))

@[simp]
theorem orthoQubit_ofLp_false (ψ : Qubit) :
    (orthoQubit ψ).ofLp false = -star (ψ.ofLp true) := by
  rfl

@[simp]
theorem orthoQubit_ofLp_true (ψ : Qubit) :
    (orthoQubit ψ).ofLp true = star (ψ.ofLp false) := by
  rfl

/-- `orthoQubit` preserves the Euclidean norm. -/
theorem norm_orthoQubit (ψ : Qubit) : ‖orthoQubit ψ‖ = ‖ψ‖ := by
  have hsq : ‖orthoQubit ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
    simp only [orthoQubit_ofLp_false, orthoQubit_ofLp_true, norm_neg, norm_star]
    ring
  nlinarith [norm_nonneg (orthoQubit ψ), norm_nonneg ψ]

/-- `orthoQubit ψ` is orthogonal to `ψ`. -/
theorem inner_self_orthoQubit (ψ : Qubit) : inner ℂ ψ (orthoQubit ψ) = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp only [RCLike.inner_apply, orthoQubit_ofLp_false, orthoQubit_ofLp_true,
    starRingEnd_apply]
  ring

/-- A single-qubit orthonormal basis `{|b⟩, |b⊥⟩}` indexed by `Bool`. -/
@[ext]
structure SingleQubitBasis where
  /-- The two orthonormal basis vectors (`false` = `|b⟩`, `true` = `|b⊥⟩`). -/
  vec : Bool → Qubit
  /-- Orthonormality of the two basis vectors. -/
  orthonormal : Orthonormal ℂ vec

namespace SingleQubitBasis

/-- The computational basis `{|0⟩, |1⟩}`. -/
noncomputable def computational : SingleQubitBasis where
  vec := fun b ↦ ket b
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [PiLp.inner_apply, Fintype.sum_bool]
    cases a <;> cases b <;> simp [ket_apply]

@[simp]
theorem computational_vec (b : Bool) : computational.vec b = ket b := by
  rfl

/-- Complete any unit single-qubit vector `ψ` to a `SingleQubitBasis` with `vec false = ψ`. -/
noncomputable def ofUnitVec (ψ : Qubit) (hψ : ‖ψ‖ = 1) : SingleQubitBasis where
  vec := fun b ↦ if b then orthoQubit ψ else ψ
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a <;> cases b
    · simp [hψ]
    · simp [inner_self_orthoQubit]
    · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [← inner_conj_symm, inner_self_orthoQubit, map_zero]
    · simp [norm_orthoQubit, hψ]

@[simp]
theorem ofUnitVec_false (ψ : Qubit) (hψ : ‖ψ‖ = 1) : (ofUnitVec ψ hψ).vec false = ψ := by
  rfl

@[simp]
theorem ofUnitVec_true (ψ : Qubit) (hψ : ‖ψ‖ = 1) :
    (ofUnitVec ψ hψ).vec true = orthoQubit ψ := by
  rfl

/-- The Hadamard basis `{|+⟩, |-⟩}`. -/
noncomputable def hadamard : SingleQubitBasis where
  vec := fun b ↦ if b then ketMinus else ketPlus
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a <;> cases b
    · simp [norm_ketPlus]
    · rw [PiLp.inner_apply, Fintype.sum_bool]
      simp only [RCLike.inner_apply, ↓reduceIte, Bool.false_eq_true, ketPlus_ofLp, ketMinus_ofLp,
        Complex.conj_ofReal]
      ring
    · rw [PiLp.inner_apply, Fintype.sum_bool]
      simp only [RCLike.inner_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        ketPlus_ofLp, ketMinus_ofLp, map_neg, Complex.conj_ofReal]
      ring
    · simp [norm_ketMinus]

/-- Norm of each basis vector is `1`. -/
theorem norm_vec (B : SingleQubitBasis) (b : Bool) : ‖B.vec b‖ = 1 :=
  B.orthonormal.1 b

/-- Inner product between basis vectors is Kronecker delta. -/
theorem inner_vec (B : SingleQubitBasis) (a b : Bool) :
    inner ℂ (B.vec a) (B.vec b) = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp B.orthonormal a b

/-- The `OrthonormalBasis` of `Qubit` determined by `B`. -/
noncomputable def toOrthonormalBasis (B : SingleQubitBasis) : OrthonormalBasis Bool ℂ Qubit :=
  OrthonormalBasis.mkOfOrthogonalEqBot B.orthonormal (by
    rw [Submodule.orthogonal_eq_bot_iff]
    exact B.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      simp [finrank_euclideanSpace]))

@[simp]
theorem toOrthonormalBasis_apply (B : SingleQubitBasis) (b : Bool) :
    B.toOrthonormalBasis b = B.vec b := by
  simp [toOrthonormalBasis]

/-- Rank-one projector `|B_b⟩⟨B_b|` onto outcome `b`. -/
noncomputable def projector (B : SingleQubitBasis) (b : Bool) : Matrix Bool Bool ℂ :=
  pureState (B.vec b)

/-- Completeness relation `|B_0⟩⟨B_0| + |B_1⟩⟨B_1| = I`. -/
theorem sum_projector (B : SingleQubitBasis) : ∑ b : Bool, B.projector b = 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hrep := B.toOrthonormalBasis.sum_repr' (ket y)
  have hval := congr_arg (fun v : Qubit ↦ v.ofLp x) hrep
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    toOrthonormalBasis_apply, ket_apply] at hval
  have hinner : ∀ b : Bool, inner ℂ (B.vec b) (ket y) = star ((B.vec b).ofLp y) := by
    intro b
    rw [PiLp.inner_apply, Fintype.sum_bool]
    cases y <;> simp [RCLike.inner_apply, ket_apply]
  simp_rw [hinner] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [projector, pureState_apply, mul_comm]

/-- Projective 1-qubit `POVM` associated to `B`. -/
noncomputable def toPOVM (B : SingleQubitBasis) : POVM Bool Bool where
  effect := B.projector
  posSemidef := fun b ↦ posSemidef_pureState (B.vec b)
  sum_effect := B.sum_projector

@[simp]
theorem toPOVM_effect (B : SingleQubitBasis) (b : Bool) :
    B.toPOVM.effect b = pureState (B.vec b) := by
  rfl

end SingleQubitBasis

/-! ### Orthonormal-basis POVMs and pure-state fidelity -/

/-- Any orthonormal basis `b` of `EuclideanSpace ℂ κ` induces a projective `POVM`. -/
noncomputable def povmOfOrthonormalBasis {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ κ)) : POVM A κ where
  effect a := pureState (b a)
  posSemidef a := posSemidef_pureState (b a)
  sum_effect := by
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hrep := b.sum_repr' (ket y)
    have hval := congr_arg (fun v : EuclideanSpace ℂ κ ↦ v.ofLp x) hrep
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply] at hval
    have hinner : ∀ a : A, inner ℂ (b a) (ket y) = star ((b a).ofLp y) := by
      intro a
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply, ket_apply]
    simp_rw [hinner] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pureState_apply, mul_comm]

@[simp]
theorem povmOfOrthonormalBasis_effect {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ κ)) (a : A) :
    (povmOfOrthonormalBasis b).effect a = pureState (b a) := by
  rfl

/-- Measuring a pure state `ψ` in an orthonormal-basis POVM yields `‖⟪b a, ψ⟫‖²`. -/
theorem povmOfOrthonormalBasis_prob {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ κ)) (ψ : EuclideanSpace ℂ κ) (a : A) :
    (povmOfOrthonormalBasis b).prob ψ a = ‖inner ℂ (b a) ψ‖ ^ 2 := by
  have hcalc : star ψ.ofLp ⬝ᵥ (pureState (b a) *ᵥ ψ.ofLp) =
      star (inner ℂ (b a) ψ) * inner ℂ (b a) ψ := by
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul', star_star, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [POVM.prob, povmOfOrthonormalBasis_effect, hcalc, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Fidelity `⟨hyp|ρ|hyp⟩` of a (possibly mixed) state `ρ` with a pure state `|hyp⟩`. -/
noncomputable def pureStateFidelity {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (star hyp.ofLp ⬝ᵥ (ρ *ᵥ hyp.ofLp)).re

/-- Pure-state fidelity equals `Re Tr(|hyp⟩⟨hyp| ρ)`. -/
theorem pureStateFidelity_eq_trace_mul {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    pureStateFidelity hyp ρ = (pureState hyp * ρ).trace.re := by
  unfold pureStateFidelity
  congr 1
  simp only [dotProduct, mulVec, trace, diag_apply, Matrix.mul_apply, pureState_apply,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fidelity between two pure states `|hyp⟩` and `|lab⟩⟨lab|` is `‖⟪hyp, lab⟫‖²`. -/
theorem pureStateFidelity_pureState {ι : Type*} [Fintype ι]
    (hyp lab : EuclideanSpace ℂ ι) :
    pureStateFidelity hyp (pureState lab) = ‖inner ℂ hyp lab‖ ^ 2 := by
  have hcalc : star hyp.ofLp ⬝ᵥ (pureState lab *ᵥ hyp.ofLp) =
      inner ℂ hyp lab * star (inner ℂ hyp lab) := by
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul', star_star, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [pureStateFidelity, hcalc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Linearity of pure-state fidelity in convex combinations of matrices. -/
theorem pureStateFidelity_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hyp : EuclideanSpace ℂ ι) (w : κ → ℝ) (ρ : κ → Matrix ι ι ℂ) :
    pureStateFidelity hyp (∑ k, w k • ρ k) = ∑ k, w k * pureStateFidelity hyp (ρ k) := by
  simp only [pureStateFidelity, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, Complex.re_sum, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Spectral decomposition of a density matrix as a `PMF`-weighted mixture of pure states. -/
theorem exists_pmf_pureState_decomposition {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (p : PMF ι) (v : ι → EuclideanSpace ℂ ι),
      (∀ i, ‖v i‖ = 1) ∧ ρ = ∑ i, (p i).toReal • pureState (v i) := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hev_nonneg : ∀ i, 0 ≤ hH.eigenvalues i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  have hev_sum : ∑ i, hH.eigenvalues i = 1 := by
    have htr : ρ.trace = 1 := hρ.trace_eq_one
    rw [hH.trace_eq_sum_eigenvalues] at htr
    have hre := congr_arg Complex.re htr
    simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
      Complex.one_re] using hre
  let p : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (hH.eigenvalues i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hev_nonneg i), hev_sum, ENNReal.ofReal_one])
  refine ⟨p, fun i ↦ hH.eigenvectorBasis i, fun i ↦ hH.eigenvectorBasis.orthonormal.1 i, ?_⟩
  ext x y
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_apply, Matrix.smul_apply, pureState_apply, Complex.real_smul, p,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hev_nonneg i)]
    rw [hH.eigenvectorUnitary_apply, hH.eigenvectorUnitary_apply]
    ring
  · intro j _ hji
    simp [diagonal_apply_ne _ hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Pure-state fidelity is nonnegative for any density matrix. -/
theorem pureStateFidelity_nonneg {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ pureStateFidelity hyp ρ :=
  hρ.posSemidef.re_dotProduct_nonneg hyp.ofLp

/-- Pure-state fidelity is at most `1` for unit `hyp` and density matrix `ρ`. -/
theorem pureStateFidelity_le_one {ι : Type*} [Fintype ι]
    {hyp : EuclideanSpace ℂ ι} (hhyp : ‖hyp‖ = 1) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    pureStateFidelity hyp ρ ≤ 1 := by
  obtain ⟨p, v, hv, hdecomp⟩ := exists_pmf_pureState_decomposition hρ
  rw [hdecomp, pureStateFidelity_sum_smul]
  calc ∑ i, (p i).toReal * pureStateFidelity hyp (pureState (v i))
      ≤ ∑ i, (p i).toReal * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [pureStateFidelity_pureState]
        have hcs : ‖inner ℂ hyp (v i)‖ ≤ ‖hyp‖ * ‖v i‖ := norm_inner_le_norm hyp (v i)
        rw [hhyp, hv i, mul_one] at hcs
        nlinarith [norm_nonneg (inner ℂ hyp (v i))]
    _ = ∑ i, (p i).toReal := by simp
    _ = 1 := by
        have hsum := p.tsum_coe
        rw [tsum_fintype] at hsum
        have hne : ∀ i, p i ≠ ⊤ := fun i ↦ PMF.apply_ne_top p i
        rw [← ENNReal.toReal_sum (fun i _ ↦ hne i), hsum, ENNReal.toReal_one]

/-! ### Multi-qubit tensor operations, slicing, and conditioning -/

/-- Prepend a single-qubit state `φ` to an `n`-qubit state `ψ`: `|φ⟩ ⊗ |ψ⟩`. -/
noncomputable def tensorHead {n : ℕ} (φ : Qubit) (ψ : Qubits n) : Qubits (n + 1) :=
  WithLp.toLp 2 (fun x : Fin (n + 1) → Bool ↦ φ.ofLp (x 0) * ψ.ofLp (Fin.tail x))

@[simp]
theorem tensorHead_ofLp {n : ℕ} (φ : Qubit) (ψ : Qubits n) (x : Fin (n + 1) → Bool) :
    (tensorHead φ ψ).ofLp x = φ.ofLp (x 0) * ψ.ofLp (Fin.tail x) := by
  rfl

/-- Inner product of `tensorHead` vectors factors multiplicatively. -/
theorem inner_tensorHead {n : ℕ} (φ₁ φ₂ : Qubit) (ψ₁ ψ₂ : Qubits n) :
    inner ℂ (tensorHead φ₁ ψ₁) (tensorHead φ₂ ψ₂) = inner ℂ φ₁ φ₂ * inner ℂ ψ₁ ψ₂ := by
  let heq : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (by simp) }
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  simp only [heq, Equiv.coe_fn_symm_mk, tensorHead_ofLp, Fin.cons_zero, Fin.tail_cons,
    RCLike.inner_apply, starRingEnd_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Norm of `tensorHead φ ψ` is `‖φ‖ * ‖ψ‖`. -/
theorem norm_tensorHead {n : ℕ} (φ : Qubit) (ψ : Qubits n) :
    ‖tensorHead φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hsq : ‖tensorHead φ ψ‖ ^ 2 = (‖φ‖ * ‖ψ‖) ^ 2 := by
    have h := inner_tensorHead φ φ ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖tensorHead φ ψ‖ ^ 2 : ℝ) : ℂ) = (((‖φ‖ * ‖ψ‖) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa only [RCLike.ofReal_eq_complex_ofReal, mul_pow] using h
    exact_mod_cast h'
  nlinarith [norm_nonneg (tensorHead φ ψ), mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)]

/-- Reindex an `m`-qubit register along a bijection `e : Fin m ≃ Fin m'`. -/
noncomputable def reIndexQubits {m m' : ℕ} (e : Fin m ≃ Fin m') :
    Qubits m ≃ₗᵢ[ℂ] Qubits m' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

@[simp]
theorem reIndexQubits_ofLp {m m' : ℕ} (e : Fin m ≃ Fin m') (ψ : Qubits m) (x : Fin m' → Bool) :
    (reIndexQubits e ψ).ofLp x = ψ.ofLp (x ∘ e) := by
  rfl

/-- Unnormalized slice of an `(n + 1)`-qubit state on first qubit computational outcome `b`. -/
noncomputable def sliceFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) : Qubits n :=
  WithLp.toLp 2 (fun y : Fin n → Bool ↦ ψ.ofLp (Fin.cons b y))

@[simp]
theorem sliceFirstQubit_ofLp {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) (y : Fin n → Bool) :
    (sliceFirstQubit ψ b).ofLp y = ψ.ofLp (Fin.cons b y) := by
  rfl

/-- Decomposition `ψ = |0⟩ ⊗ ψ⁰ + |1⟩ ⊗ ψ¹`. -/
theorem eq_sum_tensorHead_sliceFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) :
    ψ = tensorHead (ket false) (sliceFirstQubit ψ false) +
        tensorHead (ket true) (sliceFirstQubit ψ true) := by
  ext x
  simp only [WithLp.ofLp_add, Pi.add_apply, tensorHead_ofLp, ket_apply, sliceFirstQubit_ofLp]
  cases hx : x 0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
    exact congrArg ψ.ofLp (by
      funext i
      refine Fin.cases (by simp [hx]) (fun j ↦ by simp [Fin.tail]) i)
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, zero_add]
    exact congrArg ψ.ofLp (by
      funext i
      refine Fin.cases (by simp [hx]) (fun j ↦ by simp [Fin.tail]) i)

/-- Inner product expands over the first qubit's computational basis. -/
theorem inner_eq_sum_sliceFirstQubit {n : ℕ} (ψ φ : Qubits (n + 1)) :
    inner ℂ ψ φ =
      inner ℂ (sliceFirstQubit ψ false) (sliceFirstQubit φ false) +
      inner ℂ (sliceFirstQubit ψ true) (sliceFirstQubit φ true) := by
  conv_lhs => rw [eq_sum_tensorHead_sliceFirstQubit ψ, eq_sum_tensorHead_sliceFirstQubit φ]
  simp only [inner_add_left, inner_add_right, inner_tensorHead]
  have h00 : inner ℂ (ket false : Qubit) (ket false) = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  have h11 : inner ℂ (ket true : Qubit) (ket true) = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  have h01 : inner ℂ (ket false : Qubit) (ket true) = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  have h10 : inner ℂ (ket true : Qubit) (ket false) = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ket_apply]
  rw [h00, h11, h01, h10]
  ring

/-- Norm squared decomposes as `‖ψ⁰‖² + ‖ψ¹‖²`. -/
theorem norm_sq_eq_sum_sliceFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) :
    ‖ψ‖ ^ 2 = ‖sliceFirstQubit ψ false‖ ^ 2 + ‖sliceFirstQubit ψ true‖ ^ 2 := by
  have h := inner_eq_sum_sliceFirstQubit ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖ψ‖ ^ 2 : ℝ) : ℂ) =
      (((‖sliceFirstQubit ψ false‖ ^ 2 + ‖sliceFirstQubit ψ true‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    simpa only [RCLike.ofReal_eq_complex_ofReal] using h
  exact_mod_cast h'

/-- Normalize a vector in `Qubits m`, falling back to `|0...0⟩` when the vector is zero. -/
noncomputable def normalizeOrKetZero {m : ℕ} (v : Qubits m) : Qubits m :=
  if ‖v‖ = 0 then ket (fun _ ↦ false) else ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- `normalizeOrKetZero v` always has norm `1`. -/
theorem norm_normalizeOrKetZero {m : ℕ} (v : Qubits m) : ‖normalizeOrKetZero v‖ = 1 := by
  unfold normalizeOrKetZero
  split_ifs with hv
  · exact norm_ket _
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hv]

/-- `v = ‖v‖ • normalizeOrKetZero v` unconditionally (including `v = 0`). -/
theorem smul_normalizeOrKetZero {m : ℕ} (v : Qubits m) :
    ((‖v‖ : ℝ) : ℂ) • normalizeOrKetZero v = v := by
  unfold normalizeOrKetZero
  split_ifs with hv
  · rw [hv, Complex.ofReal_zero, zero_smul, (norm_eq_zero.mp hv).symm]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv, Complex.ofReal_one, one_smul]

/-- Explicit normalized form of `normalizeOrKetZero v` when `‖v‖ ≠ 0`. -/
theorem normalizeOrKetZero_eq_smul_of_ne_zero {m : ℕ} {v : Qubits m} (hv : ‖v‖ ≠ 0) :
    normalizeOrKetZero v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  simp [normalizeOrKetZero, hv]

/-- Post-measurement normalized state after measuring the first qubit in computational basis. -/
noncomputable def condFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) : Qubits n :=
  normalizeOrKetZero (sliceFirstQubit ψ b)

/-- `condFirstQubit ψ b` always has unit norm. -/
theorem norm_condFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) :
    ‖condFirstQubit ψ b‖ = 1 :=
  norm_normalizeOrKetZero _

/-- Unconditional scaling identity `‖ψ^b‖ • |ψ^b⟩ = ψ^b`. -/
theorem smul_condFirstQubit {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool) :
    ((‖sliceFirstQubit ψ b‖ : ℝ) : ℂ) • condFirstQubit ψ b = sliceFirstQubit ψ b :=
  smul_normalizeOrKetZero _

/-- Explicit normalized form of `condFirstQubit ψ b` when `sliceFirstQubit ψ b` is nonzero. -/
theorem condFirstQubit_eq_smul_of_ne_zero {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool)
    (h : ‖sliceFirstQubit ψ b‖ ≠ 0) :
    condFirstQubit ψ b = ((‖sliceFirstQubit ψ b‖⁻¹ : ℝ) : ℂ) • sliceFirstQubit ψ b := by
  simp [condFirstQubit, normalizeOrKetZero, h]

/-- Fallback value of `condFirstQubit ψ b` when `sliceFirstQubit ψ b` has norm zero. -/
theorem condFirstQubit_eq_ketZero_of_eq_zero {n : ℕ} (ψ : Qubits (n + 1)) (b : Bool)
    (h : ‖sliceFirstQubit ψ b‖ = 0) :
    condFirstQubit ψ b = ket (fun _ ↦ false) := by
  simp [condFirstQubit, normalizeOrKetZero, h]

/-- Unnormalized prefix slice after measuring the first `k` qubits in the computational basis
and observing `x : Fin k → Bool`. -/
noncomputable def slicePrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n)
    (x : Fin k → Bool) : Qubits (n - k) :=
  WithLp.toLp 2 (fun y : Fin (n - k) → Bool ↦
    ψ.ofLp (fun i : Fin n ↦
      if h : i.val < k then x ⟨i.val, h⟩
      else y ⟨i.val - k, by omega⟩))

@[simp]
theorem slicePrefix_ofLp {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n)
    (x : Fin k → Bool) (y : Fin (n - k) → Bool) :
    (slicePrefix hk ψ x).ofLp y =
      ψ.ofLp (fun i : Fin n ↦
        if h : i.val < k then x ⟨i.val, h⟩ else y ⟨i.val - k, by omega⟩) := by
  rfl

/-- Post-measurement normalized state `|ψ^x⟩` after measuring the first `k` qubits of `ψ` in the
computational basis and observing `x : Fin k → Bool`. -/
noncomputable def condPrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n)
    (x : Fin k → Bool) : Qubits (n - k) :=
  normalizeOrKetZero (slicePrefix hk ψ x)

/-- `condPrefix hk ψ x` always has unit norm. -/
theorem norm_condPrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool) :
    ‖condPrefix hk ψ x‖ = 1 :=
  norm_normalizeOrKetZero _

/-- Unconditional scaling identity `‖slicePrefix hk ψ x‖ • condPrefix hk ψ x = slicePrefix`. -/
theorem smul_condPrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool) :
    ((‖slicePrefix hk ψ x‖ : ℝ) : ℂ) • condPrefix hk ψ x = slicePrefix hk ψ x :=
  smul_normalizeOrKetZero _

/-- Explicit normalized form of `condPrefix` when `slicePrefix` is nonzero. -/
theorem condPrefix_eq_smul_of_ne_zero {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool)
    (h : ‖slicePrefix hk ψ x‖ ≠ 0) :
    condPrefix hk ψ x = ((‖slicePrefix hk ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk ψ x := by
  simp [condPrefix, normalizeOrKetZero, h]

/-- Fallback value of `condPrefix` when `slicePrefix` has norm zero. -/
theorem condPrefix_eq_ketZero_of_eq_zero {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (x : Fin k → Bool)
    (h : ‖slicePrefix hk ψ x‖ = 0) :
    condPrefix hk ψ x = ket (fun _ ↦ false) := by
  simp [condPrefix, normalizeOrKetZero, h]

/-- At `k = 0`, `slicePrefix` is the original state `ψ`. -/
theorem slicePrefix_zero {n : ℕ} (ψ : Qubits n) (x : Fin 0 → Bool) :
    slicePrefix (Nat.zero_le n) ψ x = ψ := by
  ext y
  simp [slicePrefix_ofLp]

/-- At `k = 0`, `condPrefix` of a unit state `ψ` is `ψ`. -/
theorem condPrefix_zero {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (x : Fin 0 → Bool) :
    condPrefix (Nat.zero_le n) ψ x = ψ := by
  rw [condPrefix, slicePrefix_zero, normalizeOrKetZero, hψ]
  simp

/-- At `k = n`, every two unit vectors in `Qubits (n - n)` have fidelity `1`. -/
theorem inner_norm_sq_eq_one_of_zero_qubits {m : ℕ} (hm : m = 0) {u v : Qubits m}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖inner ℂ u v‖ ^ 2 = 1 := by
  subst hm
  have hu' : ‖u.ofLp Fin.elim0‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hsq
    nlinarith [norm_nonneg (u.ofLp Fin.elim0)]
  have hv' : ‖v.ofLp Fin.elim0‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hsq
    nlinarith [norm_nonneg (v.ofLp Fin.elim0)]
  rw [PiLp.inner_apply, Finset.sum_eq_single Fin.elim0
    (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [RCLike.inner_apply, norm_mul, starRingEnd_apply, norm_star, hu', hv']
  norm_num

/-! ### Decision Tree (DT) Bases and Phase States (Section 2.1) -/

/-- A depth-`n` binary **decision tree (DT) basis** for `(ℂ²)^{⊗ n}` (Section 2.1, Definition):
each internal node carries a single-qubit orthonormal basis `{|b⟩, |b⊥⟩}` labeling its two
outgoing edges, and each child is an `(n - 1)`-qubit DT basis. -/
inductive DTBasis : ℕ → Type
  /-- Depth-0 DT basis (single leaf). -/
  | leaf : DTBasis 0
  /-- Internal node with a single-qubit basis and two child subtrees for outcomes `false`/`true`. -/
  | node {n : ℕ} (root : SingleQubitBasis) (left right : DTBasis n) : DTBasis (n + 1)

namespace DTBasis

/-- The product state `|ℓ⟩` attached to leaf `ℓ : Fin n → Bool` of a DT basis. -/
noncomputable def leafVec : {n : ℕ} → DTBasis n → (Fin n → Bool) → Qubits n
  | 0, .leaf, _ => ket Fin.elim0
  | _ + 1, .node root left right, ℓ =>
    tensorHead (root.vec (ℓ 0)) ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ))

@[simp]
theorem leafVec_leaf (ℓ : Fin 0 → Bool) :
    DTBasis.leaf.leafVec ℓ = ket Fin.elim0 := by
  rfl

@[simp]
theorem leafVec_node {n : ℕ} (root : SingleQubitBasis) (left right : DTBasis n)
    (ℓ : Fin (n + 1) → Bool) :
    (DTBasis.node root left right).leafVec ℓ =
      tensorHead (root.vec (ℓ 0)) ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ)) := by
  rfl

/-- The leaves of any DT basis form an orthonormal family in `Qubits n`. -/
theorem orthonormal {n : ℕ} (T : DTBasis n) : Orthonormal ℂ T.leafVec := by
  induction T with
  | leaf =>
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [leafVec_leaf, inner_self_eq_norm_sq_to_K, norm_ket]
  | node root left right ihL ihR =>
    rw [orthonormal_iff_ite]
    intro a b
    rw [leafVec_node, leafVec_node, inner_tensorHead, root.inner_vec]
    by_cases h0 : a 0 = b 0
    · simp only [h0, ↓reduceIte, one_mul]
      by_cases htail : Fin.tail a = Fin.tail b
      · have hab : a = b := by
          rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, htail]
        simp only [hab, ↓reduceIte]
        cases hb : b 0
        · simpa [htail] using orthonormal_iff_ite.mp ihL (Fin.tail a) (Fin.tail b)
        · simpa [htail] using orthonormal_iff_ite.mp ihR (Fin.tail a) (Fin.tail b)
      · have hab : a ≠ b := fun h ↦ htail (congr_arg Fin.tail h)
        simp only [hab, ↓reduceIte]
        cases hb : b 0
        · simpa [htail] using orthonormal_iff_ite.mp ihL (Fin.tail a) (Fin.tail b)
        · simpa [htail] using orthonormal_iff_ite.mp ihR (Fin.tail a) (Fin.tail b)
    · have hab : a ≠ b := fun h ↦ h0 (congr_fun h 0)
      simp [h0, hab]

/-- Every leaf vector of a DT basis has unit norm. -/
theorem norm_leafVec {n : ℕ} (T : DTBasis n) (ℓ : Fin n → Bool) : ‖T.leafVec ℓ‖ = 1 :=
  T.orthonormal.1 ℓ

/-- The orthonormal basis `{|ℓ⟩ : ℓ ∈ {0,1}^n}` of `Qubits n` associated to a DT basis. -/
noncomputable def toOrthonormalBasis {n : ℕ} (T : DTBasis n) :
    OrthonormalBasis (Fin n → Bool) ℂ (Qubits n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot T.orthonormal (by
    rw [Submodule.orthogonal_eq_bot_iff]
    exact T.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      simp [finrank_euclideanSpace]))

@[simp]
theorem toOrthonormalBasis_apply {n : ℕ} (T : DTBasis n) (ℓ : Fin n → Bool) :
    T.toOrthonormalBasis ℓ = T.leafVec ℓ := by
  simp [toOrthonormalBasis]

/-- Projective `POVM` corresponding to measuring in the DT basis `T`. -/
noncomputable def toPOVM {n : ℕ} (T : DTBasis n) : POVM (Fin n → Bool) (Fin n → Bool) :=
  povmOfOrthonormalBasis T.toOrthonormalBasis

@[simp]
theorem toPOVM_effect {n : ℕ} (T : DTBasis n) (ℓ : Fin n → Bool) :
    T.toPOVM.effect ℓ = pureState (T.leafVec ℓ) := by
  simp [toPOVM]

/-- Probability of measuring leaf `ℓ` on pure state `ψ` in DT basis `T`. -/
theorem toPOVM_prob {n : ℕ} (T : DTBasis n) (ψ : Qubits n) (ℓ : Fin n → Bool) :
    T.toPOVM.prob ψ ℓ = ‖inner ℂ (T.leafVec ℓ) ψ‖ ^ 2 := by
  simp [toPOVM, povmOfOrthonormalBasis_prob]

/-- Product DT basis using the same single-qubit basis `B` at every internal node. -/
noncomputable def constant (B : SingleQubitBasis) : (n : ℕ) → DTBasis n
  | 0 => .leaf
  | n + 1 => .node B (constant B n) (constant B n)

@[simp]
theorem constant_zero (B : SingleQubitBasis) : constant B 0 = .leaf := by
  rfl

@[simp]
theorem constant_succ (B : SingleQubitBasis) (n : ℕ) :
    constant B (n + 1) = .node B (constant B n) (constant B n) := by
  rfl

end DTBasis

/-- A vector `φ` in a finite-dimensional complex inner product space is a **phase state** in an
orthonormal basis `L = {|1⟩, ..., |d⟩}` (Section 2.1, Definition) if
`φ = d^{-1/2} ∑_ℓ ω_ℓ |ℓ⟩` for unit-modulus phases `ω_ℓ` (`‖ω_ℓ‖ = 1`). -/
def IsPhaseState {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : OrthonormalBasis ι ℂ E) (φ : E) : Prop :=
  ∃ ω : ι → ℂ, (∀ ℓ, ‖ω ℓ‖ = 1) ∧
    φ = ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) • ∑ ℓ, ω ℓ • L ℓ

/-- Extract unit-modulus phases witnessing `IsPhaseState L φ`. -/
theorem IsPhaseState.exists_phases {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : OrthonormalBasis ι ℂ E} {φ : E} (h : IsPhaseState L φ) :
    ∃ ω : ι → ℂ, (∀ ℓ, ‖ω ℓ‖ = 1) ∧
      φ = ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) • ∑ ℓ, ω ℓ • L ℓ :=
  h

/-- Characterization of phase states: `φ` is a phase state in `L` iff every basis outcome has
equal probability `(Fintype.card ι)⁻¹` (Section 2.1, Definition). -/
theorem isPhaseState_iff {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : OrthonormalBasis ι ℂ E) (φ : E) :
    IsPhaseState L φ ↔ ∀ ℓ, ‖inner ℂ (L ℓ) φ‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr hd_pos
  constructor
  · rintro ⟨ω, hω, rfl⟩ ℓ
    rw [inner_smul_right, inner_sum]
    have hsum : ∑ i : ι, inner ℂ (L ℓ) (ω i • L i) = ω ℓ := by
      simp only [inner_smul_right, orthonormal_iff_ite.mp L.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, norm_mul, hω ℓ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hsqrt_pos, inv_pow, Real.sq_sqrt hd_pos.le]
  · intro hprob
    let ω : ι → ℂ := fun ℓ ↦ ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * inner ℂ (L ℓ) φ
    refine ⟨ω, ?_, ?_⟩
    · intro ℓ
      have hsq : ‖ω ℓ‖ ^ 2 = 1 := by
        simp only [ω, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
          mul_pow, Real.sq_sqrt hd_pos.le, hprob ℓ]
        exact mul_inv_cancel₀ hd_pos.ne'
      nlinarith [norm_nonneg (ω ℓ)]
    · have hrep := L.sum_repr' φ
      rw [← hrep]
      simp only [ω, smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt_pos.ne',
        Complex.ofReal_one, one_mul]

/-- Every phase state has unit norm. -/
theorem IsPhaseState.norm_eq_one {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L : OrthonormalBasis ι ℂ E} {φ : E} (hφ : IsPhaseState L φ) : ‖φ‖ = 1 := by
  have hprob := (isPhaseState_iff L φ).mp hφ
  have hsq : ‖φ‖ ^ 2 = 1 := by
    rw [← L.sum_sq_norm_inner_right φ]
    simp only [hprob, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  nlinarith [norm_nonneg φ]

/-! ### Product-projector oracle access model (`def:access model`, Section 2.4) -/

/-- A single-qubit orthogonal projector `Π_k` on `ℂ²` (Hermitian and idempotent). -/
@[ext]
structure SingleQubitProjector where
  /-- Matrix representation of the projector in the computational basis. -/
  mat : Matrix Bool Bool ℂ
  /-- Hermiticity `Πᴴ = Π`. -/
  isHermitian : mat.IsHermitian
  /-- Idempotence `Π² = Π`. -/
  idempotent : mat * mat = mat

namespace SingleQubitProjector

/-- Identity projector `Id` on a single qubit. -/
def id : SingleQubitProjector where
  mat := 1
  isHermitian := isHermitian_one
  idempotent := Matrix.one_mul 1

@[simp]
theorem id_mat : SingleQubitProjector.id.mat = 1 := by
  rfl

/-- Rank-one projector `|u⟩⟨u|` for a unit single-qubit vector `u`. -/
noncomputable def rankOne (u : Qubit) (hu : ‖u‖ = 1) : SingleQubitProjector where
  mat := pureState u
  isHermitian := (posSemidef_pureState u).isHermitian
  idempotent := pureState_mul_self_of_norm_eq_one u hu

@[simp]
theorem rankOne_mat (u : Qubit) (hu : ‖u‖ = 1) : (rankOne u hu).mat = pureState u := by
  rfl

/-- Projector onto outcome `b` of a `SingleQubitBasis`. -/
noncomputable def ofBasis (B : SingleQubitBasis) (b : Bool) : SingleQubitProjector :=
  rankOne (B.vec b) (B.norm_vec b)

@[simp]
theorem ofBasis_mat (B : SingleQubitBasis) (b : Bool) :
    (ofBasis B b).mat = pureState (B.vec b) := by
  rfl

/-- Every `SingleQubitProjector` is positive semidefinite. -/
theorem posSemidef (P : SingleQubitProjector) : P.mat.PosSemidef := by
  have h : P.mat = P.matᴴ * P.mat := by rw [P.isHermitian.eq, P.idempotent]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P.mat

end SingleQubitProjector

/-- Tensor product `⨂_{i=0}^{n-1} M_i` of `n` single-qubit matrices on `(ℂ²)^{⊗ n}`. -/
def tensorProductOp {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, M i (x i) (y i)

@[simp]
theorem tensorProductOp_apply {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensorProductOp M x y = ∏ i : Fin n, M i (x i) (y i) := by
  rfl

/-- Tensor product of identities is the identity matrix. -/
theorem tensorProductOp_one (n : ℕ) :
    tensorProductOp (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  rw [tensorProductOp_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Tensor product preserves matrix multiplication coordinatewise. -/
theorem tensorProductOp_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorProductOp A * tensorProductOp B = tensorProductOp (fun i ↦ A i * B i) := by
  ext x y
  rw [Matrix.mul_apply, tensorProductOp_apply]
  have hprod : ∏ i : Fin n, ∑ b : Bool, A i (x i) b * B i b (y i) =
      ∑ z : Fin n → Bool, ∏ i : Fin n, A i (x i) (z i) * B i (z i) (y i) :=
    Fintype.prod_sum (fun i b ↦ A i (x i) b * B i b (y i))
  calc ∑ z : Fin n → Bool, tensorProductOp A x z * tensorProductOp B z y
      = ∑ z : Fin n → Bool, ∏ i : Fin n, A i (x i) (z i) * B i (z i) (y i) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [tensorProductOp_apply, tensorProductOp_apply, Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, A i (x i) b * B i b (y i) := hprod.symm
    _ = ∏ i : Fin n, (A i * B i) (x i) (y i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_apply]

/-- Conjugate transpose of a tensor product is the tensor product of conjugate transposes. -/
theorem tensorProductOp_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProductOp A)ᴴ = tensorProductOp (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, tensorProductOp_apply, star_prod]

/-- Additivity of `tensorProductOp` in a single coordinate `i`. -/
theorem tensorProductOp_update_add {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (A B : Matrix Bool Bool ℂ) :
    tensorProductOp (Function.update M i (A + B)) =
      tensorProductOp (Function.update M i A) + tensorProductOp (Function.update M i B) := by
  ext x y
  rw [Matrix.add_apply, tensorProductOp_apply, tensorProductOp_apply, tensorProductOp_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∀ (C : Matrix Bool Bool ℂ),
      ∏ j ∈ Finset.univ.erase i, Function.update M i C j (x j) (y j) =
      ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := by
    intro C
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest (A + B), hrest A, hrest B, Function.update_self, Function.update_self,
    Function.update_self, Matrix.add_apply, add_mul]

/-- A query `Π = Π_1 ⊗ ... ⊗ Π_n` to the product-projector oracle (`def:access model`). -/
abbrev ProductProjectorQuery (n : ℕ) : Type := Fin n → SingleQubitProjector

/-- The matrix `Π_1 ⊗ ... ⊗ Π_n` of a `ProductProjectorQuery`. -/
def ProductProjectorQuery.toMatrix {n : ℕ} (q : ProductProjectorQuery n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProductOp (fun i ↦ (q i).mat)

@[simp]
theorem ProductProjectorQuery.toMatrix_apply {n : ℕ} (q : ProductProjectorQuery n)
    (x y : Fin n → Bool) :
    q.toMatrix x y = ∏ i : Fin n, (q i).mat (x i) (y i) := by
  rfl

/-- Every product-projector query matrix is positive semidefinite. -/
theorem ProductProjectorQuery.posSemidef {n : ℕ} (q : ProductProjectorQuery n) :
    q.toMatrix.PosSemidef := by
  have hH : q.toMatrix.IsHermitian := by
    change q.toMatrixᴴ = q.toMatrix
    rw [ProductProjectorQuery.toMatrix, tensorProductOp_conjTranspose]
    congr 1; funext i; exact (q i).isHermitian.eq
  have hI : q.toMatrix * q.toMatrix = q.toMatrix := by
    rw [ProductProjectorQuery.toMatrix, tensorProductOp_mul]
    congr 1; funext i; exact (q i).idempotent
  have h : q.toMatrix = q.toMatrixᴴ * q.toMatrix := by rw [hH.eq, hI]
  rw [h]
  exact posSemidef_conjTranspose_mul_self q.toMatrix

/-- The product-projector oracle of a pure state `|ψ⟩` (`def:access model`, Section 2.4):
on query `Π = Π_1 ⊗ ... ⊗ Π_n`, it returns `⟨ψ|Π|ψ⟩`. -/
noncomputable def stateOracle {n : ℕ} (ψ : Qubits n) : ProductProjectorQuery n → ℝ :=
  fun q ↦ (star ψ.ofLp ⬝ᵥ (q.toMatrix *ᵥ ψ.ofLp)).re

/-- Explicit formula for `stateOracle ψ q`. -/
theorem stateOracle_apply {n : ℕ} (ψ : Qubits n) (q : ProductProjectorQuery n) :
    stateOracle ψ q = (star ψ.ofLp ⬝ᵥ (q.toMatrix *ᵥ ψ.ofLp)).re := by
  rfl

/-- `stateOracle ψ q` is always nonnegative. -/
theorem stateOracle_nonneg {n : ℕ} (ψ : Qubits n) (q : ProductProjectorQuery n) :
    0 ≤ stateOracle ψ q :=
  q.posSemidef.re_dotProduct_nonneg ψ.ofLp

/-! ### Adaptive single-qubit measurement protocols and oracle protocols -/

/-- An adaptive single-qubit measurement protocol on `n` qubits producing an output in `α`,
indexed by the set `measured` of qubits already measured. -/
inductive SingleQubitAdaptive (n : ℕ) (α : Type) : Finset (Fin n) → Type
  /-- Halt and output `out`. -/
  | done {measured : Finset (Fin n)} (out : α) : SingleQubitAdaptive n α measured
  /-- Measure an unmeasured qubit `qubit` in single-qubit basis `basis`, branching on outcome. -/
  | measure {measured : Finset (Fin n)} (qubit : Fin n) (hfresh : qubit ∉ measured)
      (basis : SingleQubitBasis)
      (next : Bool → SingleQubitAdaptive n α (insert qubit measured)) :
      SingleQubitAdaptive n α measured

namespace SingleQubitAdaptive

/-- Worst-case number of single-qubit measurements along any branch. -/
def measDepth {n : ℕ} {α : Type} : {m : Finset (Fin n)} → SingleQubitAdaptive n α m → ℕ
  | _, .done _ => 0
  | _, .measure _ _ _ next => 1 + max (next false).measDepth (next true).measDepth

/-- Recursive POVM effect matrix accumulated along measurement branches. -/
noncomputable def effect {n : ℕ} {α : Type} [DecidableEq α] :
    {m : Finset (Fin n)} → SingleQubitAdaptive n α m →
      ProductProjectorQuery n → α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | _, .done out, acc, a => if a = out then acc.toMatrix else 0
  | _, .measure i _ B next, acc, a =>
    (next false).effect (Function.update acc i (.ofBasis B false)) a +
    (next true).effect (Function.update acc i (.ofBasis B true)) a

@[simp]
theorem effect_done {n : ℕ} {α : Type} [DecidableEq α] {m : Finset (Fin n)}
    (out : α) (acc : ProductProjectorQuery n) (a : α) :
    (SingleQubitAdaptive.done (measured := m) out).effect acc a =
      if a = out then acc.toMatrix else 0 := by
  rfl

@[simp]
theorem effect_measure {n : ℕ} {α : Type} [DecidableEq α] {m : Finset (Fin n)}
    (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → SingleQubitAdaptive n α (insert i m))
    (acc : ProductProjectorQuery n) (a : α) :
    (SingleQubitAdaptive.measure i hfresh B next).effect acc a =
      (next false).effect (Function.update acc i (.ofBasis B false)) a +
      (next true).effect (Function.update acc i (.ofBasis B true)) a := by
  rfl

/-- Every effect of a `SingleQubitAdaptive` protocol is positive semidefinite. -/
theorem effect_posSemidef {n : ℕ} {α : Type} [DecidableEq α] {m : Finset (Fin n)}
    (P : SingleQubitAdaptive n α m) (acc : ProductProjectorQuery n) (a : α) :
    (P.effect acc a).PosSemidef := by
  induction P generalizing acc with
  | done out =>
    simp only [effect]
    split_ifs
    · exact acc.posSemidef
    · exact PosSemidef.zero
  | measure i hfresh B next ih =>
    simp only [effect]
    exact (ih false _).add (ih true _)

/-- Effects over all outcomes sum to `acc.toMatrix` whenever unmeasured qubits carry `Id`. -/
theorem sum_effect {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {m : Finset (Fin n)}
    (P : SingleQubitAdaptive n α m) (acc : ProductProjectorQuery n)
    (hacc : ∀ j, j ∉ m → acc j = .id) :
    ∑ a : α, P.effect acc a = acc.toMatrix := by
  induction P generalizing acc with
  | done out =>
    simp [effect]
  | @measure m' i hfresh B next ih =>
    simp only [effect, Finset.sum_add_distrib]
    have hacc' : ∀ b j, j ∉ insert i m' → Function.update acc i (.ofBasis B b) j = .id := by
      intro b j hj
      rw [Finset.mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact hacc j hj.2
    rw [ih false _ (hacc' false), ih true _ (hacc' true)]
    change tensorProductOp (fun j ↦ (Function.update acc i (.ofBasis B false) j).mat) +
      tensorProductOp (fun j ↦ (Function.update acc i (.ofBasis B true) j).mat) =
      tensorProductOp (fun j ↦ (acc j).mat)
    have hupd : ∀ b : Bool,
        (fun j ↦ (Function.update acc i (.ofBasis B b) j).mat) =
        Function.update (fun j ↦ (acc j).mat) i (B.projector b) := by
      intro b; funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        rfl
      · simp [Function.update_of_ne hj]
    rw [hupd false, hupd true, ← tensorProductOp_update_add]
    have hsum : B.projector false + B.projector true = 1 := by
      have h := B.sum_projector
      rw [Fintype.sum_bool, add_comm] at h
      exact h
    rw [hsum]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hacc j hfresh]
      rfl
    · rw [Function.update_of_ne hj]

/-- Compile a root `SingleQubitAdaptive` protocol to a genuine `Cslib.Quantum.POVM`. -/
noncomputable def toPOVM {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : SingleQubitAdaptive n α ∅) : POVM α (Fin n → Bool) where
  effect := P.effect (fun _ ↦ .id)
  posSemidef := P.effect_posSemidef _
  sum_effect := by
    rw [P.sum_effect (fun _ ↦ .id) (fun _ _ ↦ rfl)]
    exact tensorProductOp_one n

/-- Effect of `P.toPOVM` at outcome `a`. -/
@[simp]
theorem toPOVM_effect {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : SingleQubitAdaptive n α ∅) (a : α) :
    P.toPOVM.effect a = P.effect (fun _ ↦ .id) a := by
  rfl

/-- Exact probability of outcome `a` on pure state `ψ` for a `SingleQubitAdaptive` protocol. -/
theorem toPOVM_prob {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : SingleQubitAdaptive n α ∅) (ψ : Qubits n) (a : α) :
    P.toPOVM.prob ψ a = (star ψ.ofLp ⬝ᵥ (P.effect (fun _ ↦ .id) a *ᵥ ψ.ofLp)).re := by
  rfl

end SingleQubitAdaptive

/-- An adaptive single-qubit measurement algorithm interacting with a classical state description
strictly via product-projector oracle queries (`def:access model`). -/
inductive OracleSingleQubitProtocol (n : ℕ) (α : Type) : Finset (Fin n) → Type
  /-- Halt and output `out`. -/
  | done {measured : Finset (Fin n)} (out : α) : OracleSingleQubitProtocol n α measured
  /-- Query the product-projector oracle at `q`, branching on its real response. -/
  | query {measured : Finset (Fin n)} (q : ProductProjectorQuery n)
      (next : ℝ → OracleSingleQubitProtocol n α measured) :
      OracleSingleQubitProtocol n α measured
  /-- Measure an unmeasured qubit `qubit` in single-qubit basis `basis`, branching on outcome. -/
  | measure {measured : Finset (Fin n)} (qubit : Fin n) (hfresh : qubit ∉ measured)
      (basis : SingleQubitBasis)
      (next : Bool → OracleSingleQubitProtocol n α (insert qubit measured)) :
      OracleSingleQubitProtocol n α measured

namespace OracleSingleQubitProtocol

/-- Instantiate an `OracleSingleQubitProtocol` against a concrete oracle `O`. -/
def evalOracle {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → SingleQubitAdaptive n α m
  | _, .done out => .done out
  | _, .query q next => (next (O q)).evalOracle O
  | _, .measure i hfresh B next => .measure i hfresh B (fun b ↦ (next b).evalOracle O)

@[simp]
theorem evalOracle_done {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (out : α) :
    (OracleSingleQubitProtocol.done (measured := m) out).evalOracle O = .done out := by
  rfl

@[simp]
theorem evalOracle_query {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n α m) :
    (OracleSingleQubitProtocol.query q next).evalOracle O = (next (O q)).evalOracle O := by
  rfl

@[simp]
theorem evalOracle_measure {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → OracleSingleQubitProtocol n α (insert i m)) :
    (OracleSingleQubitProtocol.measure i hfresh B next).evalOracle O =
      .measure i hfresh B (fun b ↦ (next b).evalOracle O) := by
  rfl

/-- Worst-case oracle query count when evaluated against oracle `O`. -/
def queryCount {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → ℕ
  | _, .done _ => 0
  | _, .query q next => 1 + (next (O q)).queryCount O
  | _, .measure _ _ _ next => max ((next false).queryCount O) ((next true).queryCount O)

@[simp]
theorem queryCount_done {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (out : α) :
    (OracleSingleQubitProtocol.done (measured := m) out).queryCount O = 0 := by
  rfl

@[simp]
theorem queryCount_query {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n α m) :
    (OracleSingleQubitProtocol.query q next).queryCount O = 1 + (next (O q)).queryCount O := by
  rfl

@[simp]
theorem queryCount_measure {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → OracleSingleQubitProtocol n α (insert i m)) :
    (OracleSingleQubitProtocol.measure i hfresh B next).queryCount O =
      max ((next false).queryCount O) ((next true).queryCount O) := by
  rfl

/-- Worst-case number of single-qubit measurements when evaluated against oracle `O`. -/
def measCount {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → ℕ
  | _, .done _ => 0
  | _, .query q next => (next (O q)).measCount O
  | _, .measure _ _ _ next => 1 + max ((next false).measCount O) ((next true).measCount O)

@[simp]
theorem measCount_done {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (out : α) :
    (OracleSingleQubitProtocol.done (measured := m) out).measCount O = 0 := by
  rfl

@[simp]
theorem measCount_query {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n α m) :
    (OracleSingleQubitProtocol.query q next).measCount O = (next (O q)).measCount O := by
  rfl

@[simp]
theorem measCount_measure {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m) (B : SingleQubitBasis)
    (next : Bool → OracleSingleQubitProtocol n α (insert i m)) :
    (OracleSingleQubitProtocol.measure i hfresh B next).measCount O =
      1 + max ((next false).measCount O) ((next true).measCount O) := by
  rfl

/-- Worst-case total steps (queries + single-qubit measurements) against oracle `O`. -/
def stepCount {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n α m → ℕ
  | _, .done _ => 0
  | _, .query q next => 1 + (next (O q)).stepCount O
  | _, .measure _ _ _ next => 1 + max ((next false).stepCount O) ((next true).stepCount O)

/-- `stepCount` is bounded by `queryCount + measCount`. -/
theorem stepCount_le {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ) {m : Finset (Fin n)}
    (P : OracleSingleQubitProtocol n α m) :
    P.stepCount O ≤ P.queryCount O + P.measCount O := by
  induction P with
  | done _ => simp [stepCount, queryCount, measCount]
  | query q next ih =>
    simp only [stepCount, queryCount, measCount]
    have := ih (O q)
    omega
  | measure i hfresh B next ih =>
    simp only [stepCount, queryCount, measCount]
    have h0 := ih false
    have h1 := ih true
    omega

/-- Induced `POVM` of an oracle protocol evaluated on oracle `O`. -/
noncomputable def toPOVM {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : OracleSingleQubitProtocol n α ∅) (O : ProductProjectorQuery n → ℝ) :
    POVM α (Fin n → Bool) :=
  (P.evalOracle O).toPOVM

@[simp]
theorem toPOVM_effect {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : OracleSingleQubitProtocol n α ∅) (O : ProductProjectorQuery n → ℝ) (a : α) :
    (P.toPOVM O).effect a = (P.evalOracle O).effect (fun _ ↦ .id) a := by
  rfl

end OracleSingleQubitProtocol

end Papers.arxiv_2506_11355
end

-- === Bloch ===


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


/-!
# Bloch Sphere Representation, Lemma 1 (`lem:perpy`), and Corollary 1 (`cor:perpy`)

Single-qubit Bloch-sphere geometry built directly on `TauCeti.pauli`, single-qubit state
tomography from `{|0⟩, |+⟩, |i⟩}`, and proofs of Lemma 1 (`lem:perpy`) and Corollary 1
(`cor:perpy`) from Section 2.1 of `arXiv:2506.11355`.

## Main definitions

* `blochVec`, `densityOfBloch`, `ketOfBloch`: Bloch-sphere representation of 1-qubit states.
* `orthoUnit3`: explicit unit vector in `ℝ³` orthogonal to two given vectors `r₀, r₁`.
* `balancedBasisFromBloch`: explicit balanced 1-qubit basis for two Bloch vectors.
* `reducedFirstQubit`, `projectFirstQubit`: 1-qubit partial trace and post-measurement slice.

## Main results

* `blochVec_eq_tomography`: reconstructing the Bloch vector from `{|0⟩, |+⟩, |i⟩}` probabilities.
* `exists_balanced_singleQubitBasis` (`lem:perpy`): balanced 1-qubit basis for two mixed states.
* `exists_dtBasis_both_phaseState` (`cor:perpy`): simultaneous phase-state DT basis for two
  `m`-qubit pure states.
-/

section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Equivalence between `Bool`-indexed and `Fin 2`-indexed 1-qubit matrices -/

/-- Canonical equivalence `Bool ≃ Fin 2` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Reindex a `Bool × Bool` matrix to a `Fin 2 × Fin 2` matrix. -/
def matToFin2 (M : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix boolEquivFinTwo.symm boolEquivFinTwo.symm

/-- Reindex a `Fin 2 × Fin 2` matrix to a `Bool × Bool` matrix. -/
def matOfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  M.submatrix boolEquivFinTwo boolEquivFinTwo

@[simp]
theorem matOfFin2_matToFin2 (M : Matrix Bool Bool ℂ) : matOfFin2 (matToFin2 M) = M := by
  ext a b; cases a <;> cases b <;> rfl

@[simp]
theorem matToFin2_matOfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ) : matToFin2 (matOfFin2 M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matOfFin2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matOfFin2 (A * B) = matOfFin2 A * matOfFin2 B := by
  ext a b
  simp only [matOfFin2, submatrix_apply, Matrix.mul_apply, Fintype.sum_bool, Fin.sum_univ_two]
  cases a <;> cases b <;> simp [boolEquivFinTwo, add_comm]

theorem trace_matToFin2 (M : Matrix Bool Bool ℂ) : (matToFin2 M).trace = M.trace := by
  simp only [trace, diag_apply, matToFin2, submatrix_apply, Fintype.sum_bool, Fin.sum_univ_two]
  simp [boolEquivFinTwo, add_comm]

theorem trace_matOfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ) : (matOfFin2 M).trace = M.trace := by
  rw [← trace_matToFin2, matToFin2_matOfFin2]

theorem isHermitian_matToFin2 {M : Matrix Bool Bool ℂ} (hM : M.IsHermitian) :
    (matToFin2 M).IsHermitian := by
  ext i j
  change star (M (boolEquivFinTwo.symm j) (boolEquivFinTwo.symm i)) =
    M (boolEquivFinTwo.symm i) (boolEquivFinTwo.symm j)
  exact congr_fun (congr_fun hM.eq (boolEquivFinTwo.symm i)) (boolEquivFinTwo.symm j)

/-! ### Bloch vector representation via `TauCeti.pauli` -/

/-- Bloch vector `r ∈ ℝ³` of a 1-qubit matrix `ρ`, defined via `TauCeti.pauliCoord (2ρ - I)`. -/
noncomputable def blochVec (ρ : Matrix Bool Bool ℂ) : Fin 3 → ℝ :=
  TauCeti.pauliCoord ((2 : ℂ) • matToFin2 ρ - 1)

/-- Single-qubit matrix `(I + r · σ) / 2` corresponding to Bloch vector `r ∈ ℝ³`. -/
noncomputable def densityOfBloch (r : Fin 3 → ℝ) : Matrix Bool Bool ℂ :=
  matOfFin2 ((2⁻¹ : ℂ) • (1 + TauCeti.pauli r))

/-- Recovering a trace-1 Hermitian 1-qubit matrix from its Bloch vector. -/
theorem densityOfBloch_blochVec {ρ : Matrix Bool Bool ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) : densityOfBloch (blochVec ρ) = ρ := by
  have hM_herm : ((2 : ℂ) • matToFin2 ρ - 1).IsHermitian := by
    have h1 := isHermitian_matToFin2 hH
    ext i j
    rw [conjTranspose_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_sub, star_mul',
      Matrix.one_apply, Matrix.one_apply]
    have hij : star (matToFin2 ρ j i) = matToFin2 ρ i j :=
      congr_fun (congr_fun h1.eq i) j
    rw [hij]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  have hM_tr : ((2 : ℂ) • matToFin2 ρ - 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_matToFin2, htr, trace_one]
    simp [Fintype.card_fin]
  have hp := TauCeti.pauli_pauliCoord hM_herm hM_tr
  unfold densityOfBloch blochVec
  rw [hp]
  have hlin : (2⁻¹ : ℂ) • (1 + ((2 : ℂ) • matToFin2 ρ - 1)) = matToFin2 ρ := by
    ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin, matOfFin2_matToFin2]

/-- The Bloch vector of `densityOfBloch r` is `r`. -/
theorem blochVec_densityOfBloch (r : Fin 3 → ℝ) : blochVec (densityOfBloch r) = r := by
  unfold blochVec densityOfBloch
  rw [matToFin2_matOfFin2]
  have hlin : (2 : ℂ) • ((2⁻¹ : ℂ) • (1 + TauCeti.pauli r)) - 1 = TauCeti.pauli r := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin, TauCeti.pauliCoord_pauli]

/-- Trace inner product of two Bloch-represented matrices: `Tr(ρ(r) ρ(s)) = (1 + r · s) / 2`. -/
theorem trace_densityOfBloch_mul (r s : Fin 3 → ℝ) :
    (densityOfBloch r * densityOfBloch s).trace = (((1 + r ⬝ᵥ s) / 2 : ℝ) : ℂ) := by
  unfold densityOfBloch
  rw [← matOfFin2_mul, trace_matOfFin2]
  have hmul : ((2⁻¹ : ℂ) • (1 + TauCeti.pauli r)) * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli s)) =
      (4⁻¹ : ℂ) • (1 + TauCeti.pauli r + TauCeti.pauli s + TauCeti.pauli r * TauCeti.pauli s) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    norm_num
    abel_nf
  rw [hmul, trace_smul, trace_add, trace_add, trace_add, trace_one, TauCeti.trace_pauli,
    TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]
  simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, smul_eq_mul]
  push_cast
  ring

/-- Pure-state fidelity of a 1-qubit unit vector `u` with a trace-1 Hermitian matrix `ρ` in
terms of their Bloch vectors: `⟨u|ρ|u⟩ = (1 + r_u · r_ρ) / 2`. -/
theorem pureStateFidelity_eq_bloch {u : Qubit} (hu : ‖u‖ = 1) {ρ : Matrix Bool Bool ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    pureStateFidelity u ρ = (1 + blochVec (pureState u) ⬝ᵥ blochVec ρ) / 2 := by
  have huH : (pureState u).IsHermitian := (posSemidef_pureState u).isHermitian
  have huTr : (pureState u).trace = 1 := by rw [trace_pureState, hu]; norm_num
  rw [pureStateFidelity_eq_trace_mul]
  conv_lhs => rw [← densityOfBloch_blochVec huH huTr, ← densityOfBloch_blochVec hH htr]
  rw [trace_densityOfBloch_mul, Complex.ofReal_re]

/-- Any pure 1-qubit state has unit-norm Bloch vector. -/
theorem blochVec_pureState_dot_self {u : Qubit} (hu : ‖u‖ = 1) :
    blochVec (pureState u) ⬝ᵥ blochVec (pureState u) = 1 := by
  have h1 := pureStateFidelity_eq_bloch hu (posSemidef_pureState u).isHermitian
    (by rw [trace_pureState, hu]; norm_num)
  rw [pureStateFidelity_pureState, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu] at h1
  norm_num at h1
  linarith

/-- Antipodal Bloch vector for the orthogonal complement `orthoQubit u`. -/
theorem blochVec_orthoQubit {u : Qubit} (hu : ‖u‖ = 1) :
    blochVec (pureState (orthoQubit u)) = -blochVec (pureState u) := by
  have hsum : pureState u + pureState (orthoQubit u) = 1 := by
    have h := (SingleQubitBasis.ofUnitVec u hu).toPOVM.sum_effect
    rw [Fintype.sum_bool, add_comm, SingleQubitBasis.toPOVM_effect,
      SingleQubitBasis.toPOVM_effect, SingleQubitBasis.ofUnitVec_false,
      SingleQubitBasis.ofUnitVec_true] at h
    exact h
  have h2 : (2 : ℂ) • matToFin2 (pureState (orthoQubit u)) - 1 =
      -((2 : ℂ) • matToFin2 (pureState u) - 1) := by
    ext i j
    have hij := congr_fun (congr_fun hsum (boolEquivFinTwo.symm i)) (boolEquivFinTwo.symm j)
    simp only [matToFin2, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
    have heq : (boolEquivFinTwo.symm i = boolEquivFinTwo.symm j) ↔ (i = j) :=
      boolEquivFinTwo.symm.injective.eq_iff
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte] at hij ⊢
      linear_combination 2 * hij
    · have h' : boolEquivFinTwo.symm i ≠ boolEquivFinTwo.symm j := fun hc ↦ h (heq.mp hc)
      simp only [h, h', ↓reduceIte] at hij ⊢
      linear_combination 2 * hij
  unfold blochVec
  rw [h2, map_neg]

/-- Explicit unit 1-qubit pure state `|ketOfBloch u⟩` realizing a unit Bloch vector `u ∈ S²`. -/
noncomputable def ketOfBloch (u : Fin 3 → ℝ) : Qubit :=
  if 0 ≤ u 2 then
    WithLp.toLp 2 (fun b : Bool ↦
      if b then (((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) /
        ((Real.sqrt (2 * (1 + u 2)) : ℝ) : ℂ))
      else ((Real.sqrt ((1 + u 2) / 2) : ℝ) : ℂ))
  else
    WithLp.toLp 2 (fun b : Bool ↦
      if b then ((Real.sqrt ((1 - u 2) / 2) : ℝ) : ℂ)
      else (((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) /
        ((Real.sqrt (2 * (1 - u 2)) : ℝ) : ℂ)))

/-- `ketOfBloch u` has norm `1` whenever `u ⬝ᵥ u = 1`. -/
theorem norm_ketOfBloch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) : ‖ketOfBloch u‖ = 1 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, sq] using hu
  have hsq : ‖ketOfBloch u‖ ^ 2 = 1 := by
    unfold ketOfBloch
    split_ifs with hz
    · have hpos : 0 < 1 + u 2 := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (1 + u 2) / 2),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + u 2))]
      have hnorm : ‖(u 0 : ℂ) + (u 1 : ℂ) * Complex.I‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hnorm]
      field_simp [hpos.ne']
      nlinarith
    · have hpos : 0 < 1 - u 2 := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (1 - u 2) / 2),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 - u 2))]
      have hnorm : ‖(u 0 : ℂ) - (u 1 : ℂ) * Complex.I‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hnorm]
      field_simp [hpos.ne']
      nlinarith
  nlinarith [norm_nonneg (ketOfBloch u)]

/-- `pureState (ketOfBloch u) = densityOfBloch u` for every unit vector `u ∈ S²`. -/
theorem pureState_ketOfBloch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    pureState (ketOfBloch u) = densityOfBloch u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, sq] using hu
  ext a b
  unfold ketOfBloch densityOfBloch matOfFin2
  rw [pureState_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    TauCeti.pauli_apply, smul_eq_mul]
  by_cases hz : 0 ≤ u 2
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < 1 + u 2 := by linarith
    have hratio : Real.sqrt ((1 + u 2) / 2) / Real.sqrt (2 * (1 + u 2)) = 2⁻¹ := by
      have h1 : Real.sqrt (2 * (1 + u 2)) = 2 * Real.sqrt ((1 + u 2) / 2) := by
        have hsq1 : Real.sqrt (2 * (1 + u 2)) ^ 2 = (2 * Real.sqrt ((1 + u 2) / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          ring
        nlinarith [Real.sqrt_nonneg (2 * (1 + u 2)), Real.sqrt_nonneg ((1 + u 2) / 2)]
      rw [h1]
      have hs0 : Real.sqrt ((1 + u 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs0]
    have hratioC : ((Real.sqrt ((1 + u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) =
        (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_div, hratio]
      norm_num
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        star_div₀, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        zero_ne_one, one_ne_zero]
    · rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    · calc (Real.sqrt ((1 + u 2) / 2) : ℂ) * (((u 0 : ℂ) + (u 1 : ℂ) * -Complex.I) /
              (Real.sqrt (2 * (1 + u 2)) : ℂ))
          = ((Real.sqrt ((1 + u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) *
              ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · calc (((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) *
              (Real.sqrt ((1 + u 2) / 2) : ℂ)
          = ((Real.sqrt ((1 + u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) *
              ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · have hden : ((Real.sqrt (2 * (1 + u 2)) : ℂ) * (Real.sqrt (2 * (1 + u 2)) : ℂ)) =
          ((2 * (1 + u 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      have hnum : ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) * ((u 0 : ℂ) + (u 1 : ℂ) * -Complex.I) =
          (((1 + u 2) * (1 - u 2) : ℝ) : ℂ) := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = (1 + u 2) * (1 - u 2) := by nlinarith
        push_cast [← h1]
        linear_combination -(u 1 : ℂ) ^ 2 * Complex.I_sq
      rw [div_mul_div_comm, hden, hnum]
      have hposC : (1 + (u 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hposC]
      ring
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < 1 - u 2 := by linarith
    have hratio : Real.sqrt ((1 - u 2) / 2) / Real.sqrt (2 * (1 - u 2)) = 2⁻¹ := by
      have h1 : Real.sqrt (2 * (1 - u 2)) = 2 * Real.sqrt ((1 - u 2) / 2) := by
        have hsq1 : Real.sqrt (2 * (1 - u 2)) ^ 2 = (2 * Real.sqrt ((1 - u 2) / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          ring
        nlinarith [Real.sqrt_nonneg (2 * (1 - u 2)), Real.sqrt_nonneg ((1 - u 2) / 2)]
      rw [h1]
      have hs0 : Real.sqrt ((1 - u 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs0]
    have hratioC : ((Real.sqrt ((1 - u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) =
        (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_div, hratio]
      norm_num
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        star_div₀, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
        zero_ne_one, one_ne_zero]
    · have hden : ((Real.sqrt (2 * (1 - u 2)) : ℂ) * (Real.sqrt (2 * (1 - u 2)) : ℂ)) =
          ((2 * (1 - u 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      have hnum : ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) * ((u 0 : ℂ) - (u 1 : ℂ) * -Complex.I) =
          (((1 - u 2) * (1 + u 2) : ℝ) : ℂ) := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (1 + u 2) := by nlinarith
        push_cast [← h1]
        linear_combination -(u 1 : ℂ) ^ 2 * Complex.I_sq
      rw [div_mul_div_comm, hden, hnum]
      have hposC : (1 - (u 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hposC]
    · calc (((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) *
              (Real.sqrt ((1 - u 2) / 2) : ℂ)
          = ((Real.sqrt ((1 - u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) *
              ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · calc (Real.sqrt ((1 - u 2) / 2) : ℂ) * (((u 0 : ℂ) - (u 1 : ℂ) * -Complex.I) /
              (Real.sqrt (2 * (1 - u 2)) : ℂ))
          = ((Real.sqrt ((1 - u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) *
              ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      push_cast
      ring

/-- The Bloch vector of `ketOfBloch u` is `u` for every unit vector `u ∈ S²`. -/
theorem blochVec_ketOfBloch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    blochVec (pureState (ketOfBloch u)) = u := by
  rw [pureState_ketOfBloch hu, blochVec_densityOfBloch]

/-! ### Single-qubit state tomography from `{|0⟩, |+⟩, |i⟩}` (Section 2.4) -/

private theorem dot3 (a b c : ℝ) (r : Fin 3 → ℝ) :
    ![a, b, c] ⬝ᵥ r = a * r 0 + b * r 1 + c * r 2 := by
  simp only [dotProduct, Fin.sum_univ_three]
  rfl

/-- Bloch vector of `|0⟩` is `(0, 0, 1)`. -/
theorem blochVec_ketZero : blochVec (pureState ketZero) = ![0, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [blochVec, TauCeti.pauliCoord_apply, matToFin2, boolEquivFinTwo, pureState_apply]
  norm_num

/-- Bloch vector of `|+⟩` is `(1, 0, 0)`. -/
theorem blochVec_ketPlus : blochVec (pureState ketPlus) = ![1, 0, 0] := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hEq : pureState ketPlus = densityOfBloch ![1, 0, 0] := by
    ext a b
    unfold densityOfBloch matOfFin2
    rw [pureState_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      TauCeti.pauli_apply, smul_eq_mul]
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        ketPlus_ofLp, Complex.star_def, Complex.conj_ofReal, hsq,
        of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
        zero_ne_one, one_ne_zero] <;> norm_num
  rw [hEq, blochVec_densityOfBloch]

/-- Bloch vector of `|i⟩` is `(0, 1, 0)`. -/
theorem blochVec_ketI : blochVec (pureState ketI) = ![0, 1, 0] := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hEq : pureState ketI = densityOfBloch ![0, 1, 0] := by
    ext a b
    unfold densityOfBloch matOfFin2
    rw [pureState_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      TauCeti.pauli_apply, smul_eq_mul]
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        ketI_ofLp, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
        of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
        zero_ne_one, one_ne_zero]
    · rw [hsq]; norm_num
    · calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = (2⁻¹ : ℂ) * (0 + (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)) := by
            rw [hsq]; push_cast; ring
    · rw [mul_assoc, hsq]; push_cast; ring
    · calc (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = (2⁻¹ : ℂ) * (1 + -((0 : ℝ) : ℂ)) := by rw [Complex.I_mul_I, hsq]; push_cast; ring
  rw [hEq, blochVec_densityOfBloch]

/-- Single-qubit tomography: the Bloch vector of any 1-qubit density matrix `ρ` is recovered
from the three measurement probabilities `⟨+|ρ|+⟩`, `⟨i|ρ|i⟩`, `⟨0|ρ|0⟩`. -/
theorem blochVec_eq_tomography {ρ : Matrix Bool Bool ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    blochVec ρ =
      ![2 * pureStateFidelity ketPlus ρ - 1,
        2 * pureStateFidelity ketI ρ - 1,
        2 * pureStateFidelity ketZero ρ - 1] := by
  have hp := pureStateFidelity_eq_bloch norm_ketPlus hH htr
  have hi := pureStateFidelity_eq_bloch norm_ketI hH htr
  have hz := pureStateFidelity_eq_bloch norm_ketZero hH htr
  rw [blochVec_ketPlus, dot3] at hp
  rw [blochVec_ketI, dot3] at hi
  rw [blochVec_ketZero, dot3] at hz
  ext k
  fin_cases k
  · change blochVec ρ 0 = 2 * pureStateFidelity ketPlus ρ - 1; linarith
  · change blochVec ρ 1 = 2 * pureStateFidelity ketI ρ - 1; linarith
  · change blochVec ρ 2 = 2 * pureStateFidelity ketZero ρ - 1; linarith

/-! ### Explicit orthogonal unit vector in `ℝ³` and Lemma 1 (`lem:perpy`) -/

private theorem dot3_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith

private theorem eq_zero_of_dot3_eq_zero {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 0) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at hv
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Explicit unit vector in `ℝ³` orthogonal to both `r₀` and `r₁`. -/
noncomputable def orthoUnit3 (r₀ r₁ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let c := r₀ ⨯₃ r₁
  if c ⬝ᵥ c ≠ 0 then
    (Real.sqrt (c ⬝ᵥ c))⁻¹ • c
  else
    let w := if r₀ ⬝ᵥ r₀ ≠ 0 then r₀ else r₁
    if w 0 ^ 2 + w 1 ^ 2 ≠ 0 then
      (Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ![-w 1, w 0, 0]
    else
      ![1, 0, 0]

private theorem norm_sq_perp_xy (w : Fin 3 → ℝ) (hw : w 0 ^ 2 + w 1 ^ 2 ≠ 0) :
    ((Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ![-w 1, w 0, 0]) ⬝ᵥ
      ((Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ![-w 1, w 0, 0]) = 1 := by
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hw)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, dot3]
  have hdot : -w 1 * -w 1 + w 0 * w 0 + 0 * 0 = w 0 ^ 2 + w 1 ^ 2 := by ring
  change (w 0 ^ 2 + w 1 ^ 2)⁻¹ * (-w 1 * -w 1 + w 0 * w 0 + 0 * 0) = 1
  rw [hdot, inv_mul_cancel₀ hpos.ne']

/-- `orthoUnit3 r₀ r₁` always has unit Euclidean norm. -/
theorem orthoUnit3_dot_self (r₀ r₁ : Fin 3 → ℝ) :
    orthoUnit3 r₀ r₁ ⬝ᵥ orthoUnit3 r₀ r₁ = 1 := by
  unfold orthoUnit3
  dsimp only
  split_ifs with hc hr₀ hw₀ hw₁
  · have hpos : 0 < (r₀ ⨯₃ r₁) ⬝ᵥ (r₀ ⨯₃ r₁) :=
      lt_of_le_of_ne (dot3_nonneg _) (Ne.symm hc)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · exact norm_sq_perp_xy r₀ hw₀
  · rw [dot3]; norm_num
  · exact norm_sq_perp_xy r₁ hw₁
  · rw [dot3]; norm_num

/-- `orthoUnit3 r₀ r₁` is orthogonal to `r₀`. -/
theorem orthoUnit3_dot_left (r₀ r₁ : Fin 3 → ℝ) :
    orthoUnit3 r₀ r₁ ⬝ᵥ r₀ = 0 := by
  unfold orthoUnit3
  dsimp only
  split_ifs with hc hr₀ hw₀ hw₁
  · rw [smul_dotProduct, smul_eq_mul]
    have h0 : (r₀ ⨯₃ r₁) ⬝ᵥ r₀ = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, cross_apply]
      change (r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1) * r₀ 0 + (r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2) * r₀ 1 +
        (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) * r₀ 2 = 0
      ring
    rw [h0, mul_zero]
  · rw [smul_dotProduct, smul_eq_mul, dot3]
    ring
  · push Not at hw₀
    rw [dot3]
    nlinarith
  · push Not at hr₀
    obtain ⟨h0, h1, h2⟩ := eq_zero_of_dot3_eq_zero hr₀
    simp [dotProduct, Fin.sum_univ_three, h0, h1, h2]
  · push Not at hr₀
    obtain ⟨h0, h1, h2⟩ := eq_zero_of_dot3_eq_zero hr₀
    simp [dotProduct, Fin.sum_univ_three, h0, h1, h2]

/-- `orthoUnit3 r₀ r₁` is orthogonal to `r₁`. -/
theorem orthoUnit3_dot_right (r₀ r₁ : Fin 3 → ℝ) :
    orthoUnit3 r₀ r₁ ⬝ᵥ r₁ = 0 := by
  unfold orthoUnit3
  dsimp only
  split_ifs with hc hr₀ hw₀ hw₁
  · rw [smul_dotProduct, smul_eq_mul]
    have h0 : (r₀ ⨯₃ r₁) ⬝ᵥ r₁ = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, cross_apply]
      change (r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1) * r₁ 0 + (r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2) * r₁ 1 +
        (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) * r₁ 2 = 0
      ring
    rw [h0, mul_zero]
  · push Not at hc
    obtain ⟨_, _, hc2⟩ := eq_zero_of_dot3_eq_zero hc
    change r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0 = 0 at hc2
    rw [smul_dotProduct, smul_eq_mul, dot3,
      show -r₀ 1 * r₁ 0 + r₀ 0 * r₁ 1 + 0 * r₁ 2 = 0 by linarith, mul_zero]
  · push Not at hc hw₀
    obtain ⟨_, hc1, _⟩ := eq_zero_of_dot3_eq_zero hc
    change r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2 = 0 at hc1
    have hr00 : r₀ 0 = 0 := by nlinarith
    have hr01 : r₀ 1 = 0 := by nlinarith
    have hr02 : r₀ 2 ≠ 0 := by
      intro h2
      apply hr₀
      simp [dotProduct, Fin.sum_univ_three, hr00, hr01, h2]
    have hmul : r₀ 2 * r₁ 0 = 0 := by linarith [show r₀ 0 * r₁ 2 = 0 by rw [hr00, zero_mul]]
    have hr10 : r₁ 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hr02
    rw [dot3]
    linarith
  · rw [smul_dotProduct, smul_eq_mul, dot3]
    ring
  · push Not at hw₁
    rw [dot3]
    nlinarith

/-- Explicit 1-qubit basis orthogonal to Bloch vectors `r₀, r₁`. -/
noncomputable def balancedBasisFromBloch (r₀ r₁ : Fin 3 → ℝ) : SingleQubitBasis :=
  SingleQubitBasis.ofUnitVec (ketOfBloch (orthoUnit3 r₀ r₁))
    (norm_ketOfBloch (orthoUnit3_dot_self r₀ r₁))

/-- `balancedBasisFromBloch` yields probability `1/2` on each outcome for `ρ₀`. -/
theorem balancedBasisFromBloch_densityProb_left {ρ₀ ρ₁ : Matrix Bool Bool ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (b : Bool) :
    (balancedBasisFromBloch (blochVec ρ₀) (blochVec ρ₁)).toPOVM.densityProb ρ₀ b = 2⁻¹ := by
  have hH := hρ₀.posSemidef.isHermitian
  have htr := hρ₀.trace_eq_one
  have hu := orthoUnit3_dot_self (blochVec ρ₀) (blochVec ρ₁)
  have hket := norm_ketOfBloch hu
  rw [POVM.densityProb, SingleQubitBasis.toPOVM_effect, ← pureStateFidelity_eq_trace_mul]
  cases b
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_false,
      pureStateFidelity_eq_bloch hket hH htr, blochVec_ketOfBloch hu, orthoUnit3_dot_left]
    norm_num
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_true,
      pureStateFidelity_eq_bloch (by rw [norm_orthoQubit, hket]) hH htr,
      blochVec_orthoQubit hket, blochVec_ketOfBloch hu, neg_dotProduct, orthoUnit3_dot_left]
    norm_num

/-- `balancedBasisFromBloch` yields probability `1/2` on each outcome for `ρ₁`. -/
theorem balancedBasisFromBloch_densityProb_right {ρ₀ ρ₁ : Matrix Bool Bool ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (b : Bool) :
    (balancedBasisFromBloch (blochVec ρ₀) (blochVec ρ₁)).toPOVM.densityProb ρ₁ b = 2⁻¹ := by
  have hH := hρ₁.posSemidef.isHermitian
  have htr := hρ₁.trace_eq_one
  have hu := orthoUnit3_dot_self (blochVec ρ₀) (blochVec ρ₁)
  have hket := norm_ketOfBloch hu
  rw [POVM.densityProb, SingleQubitBasis.toPOVM_effect, ← pureStateFidelity_eq_trace_mul]
  cases b
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_false,
      pureStateFidelity_eq_bloch hket hH htr, blochVec_ketOfBloch hu, orthoUnit3_dot_right]
    norm_num
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_true,
      pureStateFidelity_eq_bloch (by rw [norm_orthoQubit, hket]) hH htr,
      blochVec_orthoQubit hket, blochVec_ketOfBloch hu, neg_dotProduct, orthoUnit3_dot_right]
    norm_num

/-- **Lemma 1 (`lem:perpy`, Section 2.1)**: For any two single-qubit mixed states `ρ⁰` and `ρ¹`,
there exists a 1-qubit orthonormal basis `B = {|b⟩, |b⊥⟩}` such that measuring `ρ⁰` or `ρ¹`
in `B` yields each outcome with probability `1/2`. -/
theorem exists_balanced_singleQubitBasis {ρ₀ ρ₁ : Matrix Bool Bool ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁) :
    ∃ B : SingleQubitBasis,
      (∀ b : Bool, B.toPOVM.densityProb ρ₀ b = 2⁻¹) ∧
      (∀ b : Bool, B.toPOVM.densityProb ρ₁ b = 2⁻¹) :=
  ⟨balancedBasisFromBloch (blochVec ρ₀) (blochVec ρ₁),
    fun b ↦ balancedBasisFromBloch_densityProb_left hρ₀ b,
    fun b ↦ balancedBasisFromBloch_densityProb_right hρ₁ b⟩

/-! ### Reduced first-qubit density matrix and Corollary 1 (`cor:perpy`) -/

/-- Reduced 1-qubit density matrix `Tr_{2..m+1}(|φ⟩⟨φ|)` on the first qubit of `φ`. -/
noncomputable def reducedFirstQubit {m : ℕ} (φ : Qubits (m + 1)) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ ∑ y : Fin m → Bool, φ.ofLp (Fin.cons a y) * star (φ.ofLp (Fin.cons b y))

@[simp]
theorem reducedFirstQubit_apply {m : ℕ} (φ : Qubits (m + 1)) (a b : Bool) :
    reducedFirstQubit φ a b =
      ∑ y : Fin m → Bool, φ.ofLp (Fin.cons a y) * star (φ.ofLp (Fin.cons b y)) := by
  rfl

/-- `reducedFirstQubit φ` is a density matrix whenever `‖φ‖ = 1`. -/
theorem isDensityMatrix_reducedFirstQubit {m : ℕ} {φ : Qubits (m + 1)} (hφ : ‖φ‖ = 1) :
    IsDensityMatrix (reducedFirstQubit φ) := by
  constructor
  · have hsum : reducedFirstQubit φ =
        ∑ y : Fin m → Bool, pureState (WithLp.toLp 2 (fun a : Bool ↦ φ.ofLp (Fin.cons a y))) := by
      ext a b
      rw [reducedFirstQubit_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pureState_apply]
    rw [hsum]
    refine Finset.sum_induction _ (fun (M : Matrix Bool Bool ℂ) ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero (fun y _ ↦ posSemidef_pureState _)
  · rw [trace, Fintype.sum_bool]
    simp only [diag_apply, reducedFirstQubit_apply]
    have hsq := norm_sq_eq_sum_sliceFirstQubit φ
    rw [hφ, one_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hterm : ∀ b : Bool,
        ∑ y : Fin m → Bool, φ.ofLp (Fin.cons b y) * star (φ.ofLp (Fin.cons b y)) =
          ((∑ y : Fin m → Bool, ‖(sliceFirstQubit φ b).ofLp y‖ ^ 2 : ℝ) : ℂ) := by
      intro b
      push_cast
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sliceFirstQubit_ofLp, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hterm true, hterm false, ← Complex.ofReal_add, add_comm, ← hsq, Complex.ofReal_one]

/-- Unnormalized `m`-qubit post-measurement vector `(⟨B_b| ⊗ I) |φ⟩`. -/
noncomputable def projectFirstQubit {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (φ : Qubits (m + 1)) : Qubits m :=
  WithLp.toLp 2 (fun y : Fin m → Bool ↦
    star ((B.vec b).ofLp false) * φ.ofLp (Fin.cons false y) +
    star ((B.vec b).ofLp true) * φ.ofLp (Fin.cons true y))

@[simp]
theorem projectFirstQubit_ofLp {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (φ : Qubits (m + 1)) (y : Fin m → Bool) :
    (projectFirstQubit B b φ).ofLp y =
      star ((B.vec b).ofLp false) * φ.ofLp (Fin.cons false y) +
      star ((B.vec b).ofLp true) * φ.ofLp (Fin.cons true y) := by
  rfl

/-- Inner product with `|B_b⟩ ⊗ |ψ⟩` reduces to inner product with `projectFirstQubit B b φ`. -/
theorem inner_tensorHead_eq_projectFirstQubit {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (ψ : Qubits m) (φ : Qubits (m + 1)) :
    inner ℂ (tensorHead (B.vec b) ψ) φ = inner ℂ ψ (projectFirstQubit B b φ) := by
  let heq : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨c, t⟩ ↦ Prod.ext (by simp) (by simp) }
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp heq.symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [heq, Equiv.coe_fn_symm_mk, tensorHead_ofLp, Fin.cons_zero, Fin.tail_cons,
    RCLike.inner_apply, starRingEnd_apply, star_mul', projectFirstQubit_ofLp]
  ring

/-- The squared norm of `projectFirstQubit B b φ` equals the Born probability on the first qubit. -/
theorem norm_sq_projectFirstQubit {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (φ : Qubits (m + 1)) :
    ‖projectFirstQubit B b φ‖ ^ 2 = B.toPOVM.densityProb (reducedFirstQubit φ) b := by
  rw [POVM.densityProb, SingleQubitBasis.toPOVM_effect, EuclideanSpace.norm_sq_eq]
  have hC : ((∑ y : Fin m → Bool, ‖(projectFirstQubit B b φ).ofLp y‖ ^ 2 : ℝ) : ℂ) =
      (pureState (B.vec b) * reducedFirstQubit φ).trace := by
    push_cast
    have hterm : ∀ y : Fin m → Bool,
        ((‖(projectFirstQubit B b φ).ofLp y‖ ^ 2 : ℝ) : ℂ) =
          (projectFirstQubit B b φ).ofLp y * star ((projectFirstQubit B b φ).ofLp y) := by
      intro y
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [← Complex.ofReal_pow, hterm]
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_bool, pureState_apply,
      reducedFirstQubit_apply, projectFirstQubit_ofLp, star_add, star_mul', star_star,
      Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [← hC, Complex.ofReal_re]

/-- **Corollary 1 (`cor:perpy`, Section 2.1)**: For any two `m`-qubit pure states `|φ⁰⟩` and `|φ¹⟩`,
there exists a depth-`m` decision tree basis `T` in which both `|φ⁰⟩` and `|φ¹⟩` are phase
states. -/
theorem exists_dtBasis_both_phaseState (m : ℕ) {φ₀ φ₁ : Qubits m}
    (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    ∃ T : DTBasis m,
      IsPhaseState T.toOrthonormalBasis φ₀ ∧ IsPhaseState T.toOrthonormalBasis φ₁ := by
  induction m with
  | zero =>
    refine ⟨DTBasis.leaf, ?_, ?_⟩
    · rw [isPhaseState_iff]
      intro ℓ
      simp only [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₀
    · rw [isPhaseState_iff]
      intro ℓ
      simp only [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₁
  | succ m ih =>
    obtain ⟨B, hB₀, hB₁⟩ := exists_balanced_singleQubitBasis
      (isDensityMatrix_reducedFirstQubit hφ₀) (isDensityMatrix_reducedFirstQubit hφ₁)
    have hnorm : ∀ (b : Bool) (φ : Qubits (m + 1)),
        B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ = 1 := by
      intro b φ hprob
      have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_projectFirstQubit, hprob]
        norm_num
      nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ)]
    obtain ⟨left, hL₀, hL₁⟩ := ih (hnorm false φ₀ (hB₀ false)) (hnorm false φ₁ (hB₁ false))
    obtain ⟨right, hR₀, hR₁⟩ := ih (hnorm true φ₀ (hB₀ true)) (hnorm true φ₁ (hB₁ true))
    refine ⟨DTBasis.node B left right, ?_, ?_⟩
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₀)‖ ^ 2 =
          ((2 ^ m : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff left.toOrthonormalBasis _).mp hL₀ (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff right.toOrthonormalBasis _).mp hR₀ (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ m : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ m : ℕ) : ℝ) * 2)⁻¹ by ring]
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₁)‖ ^ 2 =
          ((2 ^ m : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff left.toOrthonormalBasis _).mp hL₁ (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff right.toOrthonormalBasis _).mp hR₁ (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ m : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ m : ℕ) : ℝ) * 2)⁻¹ by ring]

end Papers.arxiv_2506_11355
end

-- === Subtest ===


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


/-!
# Analysis of the Subtest and Fidelity Gap (Sections 2.2–2.3 of `arXiv:2506.11355`)

Formalizes the subtest `SubTest_L(|V⟩ : |U⟩)` (Section 2.2), the fidelity gap `Δ(|V⟩ : |U⟩)`
(Section 2.2), Remark 2 (`rem:nonneg`), Proposition 2 (`prop:subtest`), Proposition 3 (Section 2.3),
and Theorem 4 (`thm:subtest`), together with a concrete 2-qubit counterexample for the literal
typesetting typo `\ket{\lab^{x1}}` in the statement of `thm:subtest`.

## Main definitions

* `sliceTail`, `condTail`: 1-qubit state on qubit 0 conditioned on measuring the last `d` qubits
  in an orthonormal basis `L` and observing `ℓ`.
* `subtestAcceptProb`, `subtestRejectProb`: acceptance and rejection probabilities of the subtest.
* `fidelityGap`: the fidelity gap `Δ(|V⟩ : |U⟩) = 𝔼_b[|⟨U^b|V^b⟩|²] - |⟨U|V⟩|²`.

## Main results

* `subtestAcceptProb_eq_norm_sq`, `subtestRejectProb_eq_norm_sq` (`prop:subtest`): exact
  norm-squared formulas for subtest acceptance and rejection probabilities.
* `fidelityGap_eq_norm_sq` (Proposition in Section 2.3): exact formula
  `Δ(|V⟩ : |U⟩) = |a¹ ⟨U⁰|v⁰⟩ - a⁰ ⟨U¹|v¹⟩|²`.
* `fidelityGap_nonneg` (`rem:nonneg`): nonnegativity of the fidelity gap.
* `subtest_accept_ge`, `subtest_reject_ge` (`thm:subtest`): `Pr[accept] ≥ |⟨U|V⟩|²` and
  `Pr[reject] ≥ Δ(|V⟩ : |U⟩)`.
* `subtest_literal_lab_counterexample`: 2-qubit witness showing that requiring `|U⁰⟩` and `|V¹⟩`
  (instead of `|U⁰⟩` and `|U¹⟩`) to be phase states does not imply `Pr[reject] ≥ Δ(|V⟩ : |U⟩)`.
-/

section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators

/-! ### SubTest probabilities and fidelity gap -/

/-- Unnormalized 1-qubit vector on qubit `0` of `W : Qubits (d + 1)` conditioned on observing
basis vector `L ℓ` on the last `d` qubits. -/
noncomputable def sliceTail {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (W : Qubits (d + 1)) : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦ inner ℂ (L ℓ) (sliceFirstQubit W b))

@[simp]
theorem sliceTail_ofLp {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (W : Qubits (d + 1)) (b : Bool) :
    (sliceTail L ℓ W).ofLp b = inner ℂ (L ℓ) (sliceFirstQubit W b) := by
  rfl

/-- Normalized 1-qubit target state on qubit `0` conditioned on observing `L ℓ` on the last `d`
qubits (falling back to `|0⟩` if the conditional amplitude vanishes). -/
noncomputable def condTail {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (U : Qubits (d + 1)) : Qubit :=
  if ‖sliceTail L ℓ U‖ = 0 then ketZero
  else ((‖sliceTail L ℓ U‖⁻¹ : ℝ) : ℂ) • sliceTail L ℓ U

/-- `condTail L ℓ U` always has unit norm. -/
theorem norm_condTail {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (U : Qubits (d + 1)) :
    ‖condTail L ℓ U‖ = 1 := by
  unfold condTail
  split_ifs with h
  · exact norm_ketZero
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h]

/-- Explicit normalized form of `condTail L ℓ U` when `sliceTail L ℓ U` is nonzero. -/
theorem condTail_eq_smul_of_ne_zero {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (U : Qubits (d + 1)) (h : ‖sliceTail L ℓ U‖ ≠ 0) :
    condTail L ℓ U = ((‖sliceTail L ℓ U‖⁻¹ : ℝ) : ℂ) • sliceTail L ℓ U := by
  simp [condTail, h]

/-- Acceptance probability of `SubTest_L(|V⟩ : |U⟩)` (Section 2.2, Definition & Section 2.3):
measure the last `d` qubits of `|V⟩` in `L` to obtain `ℓ`, then measure qubit `0` in a basis
containing `|U_ℓ⟩ = condTail L ℓ U`, accepting iff the outcome is `|U_ℓ⟩`. -/
noncomputable def subtestAcceptProb {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (U V : Qubits (d + 1)) : ℝ :=
  ∑ ℓ : Fin d → Bool, ‖inner ℂ (condTail L ℓ U) (sliceTail L ℓ V)‖ ^ 2

/-- Sum formula for `subtestAcceptProb`. -/
theorem subtestAcceptProb_eq {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d)) (U V : Qubits (d + 1)) :
    subtestAcceptProb L U V =
      ∑ ℓ : Fin d → Bool, ‖inner ℂ (condTail L ℓ U) (sliceTail L ℓ V)‖ ^ 2 := by
  rfl

/-- Rejection probability of `SubTest_L(|V⟩ : |U⟩)`: outcome `|U_ℓ⊥⟩` on qubit `0`. -/
noncomputable def subtestRejectProb {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (U V : Qubits (d + 1)) : ℝ :=
  ∑ ℓ : Fin d → Bool, ‖inner ℂ (orthoQubit (condTail L ℓ U)) (sliceTail L ℓ V)‖ ^ 2

/-- Sum formula for `subtestRejectProb`. -/
theorem subtestRejectProb_eq {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d)) (U V : Qubits (d + 1)) :
    subtestRejectProb L U V =
      ∑ ℓ : Fin d → Bool, ‖inner ℂ (orthoQubit (condTail L ℓ U)) (sliceTail L ℓ V)‖ ^ 2 := by
  rfl

/-- Parseval identity across the subtest: `Pr[accept] + Pr[reject] = ‖V‖²`. -/
theorem subtestAcceptProb_add_rejectProb {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (U V : Qubits (d + 1)) :
    subtestAcceptProb L U V + subtestRejectProb L U V = ‖V‖ ^ 2 := by
  unfold subtestAcceptProb subtestRejectProb
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ ℓ : Fin d → Bool,
      ‖inner ℂ (condTail L ℓ U) (sliceTail L ℓ V)‖ ^ 2 +
      ‖inner ℂ (orthoQubit (condTail L ℓ U)) (sliceTail L ℓ V)‖ ^ 2 =
      ‖sliceTail L ℓ V‖ ^ 2 := by
    intro ℓ
    let B := SingleQubitBasis.ofUnitVec (condTail L ℓ U) (norm_condTail L ℓ U)
    have hparse := B.toOrthonormalBasis.sum_sq_norm_inner_right (sliceTail L ℓ V)
    rw [Fintype.sum_bool, add_comm] at hparse
    simpa [B] using hparse
  simp_rw [hterm, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, sliceTail_ofLp,
    Finset.sum_add_distrib, L.sum_sq_norm_inner_right, add_comm, ← norm_sq_eq_sum_sliceFirstQubit,
    ← EuclideanSpace.norm_sq_eq]

/-- The **fidelity gap** `Δ(|V⟩ : |U⟩) = 𝔼_b[|⟨U^b|V^b⟩|²] - |⟨U|V⟩|²` (Section 2.2, Definition),
where `b ∈ {0, 1}` is drawn by measuring the first qubit of `|V⟩` in the computational basis. -/
noncomputable def fidelityGap {d : ℕ} (V U : Qubits (d + 1)) : ℝ :=
  (‖sliceFirstQubit V false‖ ^ 2 *
      ‖inner ℂ (condFirstQubit U false) (condFirstQubit V false)‖ ^ 2 +
    ‖sliceFirstQubit V true‖ ^ 2 *
      ‖inner ℂ (condFirstQubit U true) (condFirstQubit V true)‖ ^ 2) -
  ‖inner ℂ U V‖ ^ 2

/-- Expansion formula for `fidelityGap`. -/
theorem fidelityGap_eq {d : ℕ} (V U : Qubits (d + 1)) :
    fidelityGap V U =
      (‖sliceFirstQubit V false‖ ^ 2 *
          ‖inner ℂ (condFirstQubit U false) (condFirstQubit V false)‖ ^ 2 +
        ‖sliceFirstQubit V true‖ ^ 2 *
          ‖inner ℂ (condFirstQubit U true) (condFirstQubit V true)‖ ^ 2) -
      ‖inner ℂ U V‖ ^ 2 := by
  rfl

/-! ### Phase-state diagonal unitary construction and Proposition `prop:subtest` -/

/-- Norm-squared expansion identity for `‖a⁰ v⁰ + a¹ ṽ¹‖² + ‖a¹ v⁰ - a⁰ ṽ¹‖²` (Section 2.3). -/
theorem norm_sq_rot_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a₀ a₁ : ℝ) (x y : E) :
    ‖(a₀ : ℂ) • x + (a₁ : ℂ) • y‖ ^ 2 + ‖(a₁ : ℂ) • x - (a₀ : ℂ) • y‖ ^ 2 =
      (a₀ ^ 2 + a₁ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖(a₀ : ℂ) • x + (a₁ : ℂ) • y‖ ^ 2 =
      a₀ ^ 2 * ‖x‖ ^ 2 + 2 * a₀ * a₁ * (inner ℂ x y).re + a₁ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have h2 : ‖(a₁ : ℂ) • x - (a₀ : ℂ) • y‖ ^ 2 =
      a₁ ^ 2 * ‖x‖ ^ 2 - 2 * a₀ * a₁ * (inner ℂ x y).re + a₀ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  linarith

/-- Given unit states `U, V` and an orthonormal basis `L` in which `U⁰, U¹` are both phase states,
construct the diagonal-rotated vector `ṽ¹ = D† v¹` and establish **Proposition 2 (`prop:subtest`,
Section 2.3)**:
* `subtestAcceptProb L U V = ‖a⁰ v⁰ + a¹ ṽ¹‖²`,
* `subtestRejectProb L U V = ‖a¹ v⁰ - a⁰ ṽ¹‖²`,
* `‖ṽ¹‖ = ‖v¹‖`, and `⟨U⁰|ṽ¹⟩ = ⟨U¹|v¹⟩`. -/
theorem exists_rotated_subtest_eq {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hU₀ : IsPhaseState L (condFirstQubit U false))
    (hU₁ : IsPhaseState L (condFirstQubit U true)) :
    ∃ vTilde₁ : Qubits d,
      ‖vTilde₁‖ = ‖sliceFirstQubit V true‖ ∧
      inner ℂ (condFirstQubit U false) vTilde₁ =
        inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) ∧
      subtestAcceptProb L U V =
        ‖((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
         ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁‖ ^ 2 ∧
      subtestRejectProb L U V =
        ‖((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
         ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁‖ ^ 2 := by
  obtain ⟨ω₀, hω₀, hU₀_eq⟩ := hU₀.exists_phases
  obtain ⟨ω₁, hω₁, hU₁_eq⟩ := hU₁.exists_phases
  let a₀ : ℝ := ‖sliceFirstQubit U false‖
  let a₁ : ℝ := ‖sliceFirstQubit U true‖
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    have h := norm_sq_eq_sum_sliceFirstQubit U
    rw [hU, one_pow] at h
    exact h.symm
  let ζ : (Fin d → Bool) → ℂ := fun ℓ ↦ ω₁ ℓ * star (ω₀ ℓ)
  have hζ_norm : ∀ ℓ, ‖ζ ℓ‖ = 1 := by
    intro ℓ
    simp [ζ, hω₀ ℓ, hω₁ ℓ]
  have hζ_mul : ∀ ℓ, ζ ℓ * ω₀ ℓ = ω₁ ℓ := by
    intro ℓ
    have h0 : star (ω₀ ℓ) * ω₀ ℓ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hω₀ ℓ]; norm_num
    calc ζ ℓ * ω₀ ℓ = ω₁ ℓ * (star (ω₀ ℓ) * ω₀ ℓ) := by ring
      _ = ω₁ ℓ := by rw [h0, mul_one]
  let vTilde₁ : Qubits d :=
    ∑ ℓ : Fin d → Bool, (star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true)) • L ℓ
  have hvTilde_coord : ∀ ℓ : Fin d → Bool,
      inner ℂ (L ℓ) vTilde₁ = star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true) := by
    intro ℓ
    simp only [vTilde₁, inner_sum, inner_smul_right, orthonormal_iff_ite.mp L.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hvTilde_norm : ‖vTilde₁‖ = ‖sliceFirstQubit V true‖ := by
    have hsq : ‖vTilde₁‖ ^ 2 = ‖sliceFirstQubit V true‖ ^ 2 := by
      rw [← L.sum_sq_norm_inner_right vTilde₁, ← L.sum_sq_norm_inner_right (sliceFirstQubit V true)]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hvTilde_coord ℓ, norm_mul, norm_star, hζ_norm ℓ, one_mul]
    nlinarith [norm_nonneg vTilde₁, norm_nonneg (sliceFirstQubit V true)]
  have hU₀_coord : ∀ ℓ : Fin d → Bool,
      inner ℂ (L ℓ) (condFirstQubit U false) =
        (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₀ ℓ := by
    intro ℓ
    rw [hU₀_eq, inner_smul_right, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp L.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hU₁_coord : ∀ ℓ : Fin d → Bool,
      inner ℂ (L ℓ) (condFirstQubit U true) =
        (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₁ ℓ := by
    intro ℓ
    rw [hU₁_eq, inner_smul_right, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp L.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hvTilde_inner :
      inner ℂ (condFirstQubit U false) vTilde₁ =
        inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) := by
    rw [← L.sum_inner_mul_inner (condFirstQubit U false) vTilde₁,
        ← L.sum_inner_mul_inner (condFirstQubit U true) (sliceFirstQubit V true)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← inner_conj_symm (condFirstQubit U false) (L ℓ),
        ← inner_conj_symm (condFirstQubit U true) (L ℓ),
        hU₀_coord ℓ, hU₁_coord ℓ, hvTilde_coord ℓ, map_mul, map_mul,
        Complex.conj_ofReal]
    have hconj : star (ω₀ ℓ) * star (ζ ℓ) = star (ω₁ ℓ) := by
      rw [← star_mul', mul_comm (ω₀ ℓ), hζ_mul ℓ]
    simp only [starRingEnd_apply]
    calc (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * star (ω₀ ℓ) *
            (star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true))
        = (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) *
            (star (ω₀ ℓ) * star (ζ ℓ)) * inner ℂ (L ℓ) (sliceFirstQubit V true) := by ring
      _ = (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * star (ω₁ ℓ) *
            inner ℂ (L ℓ) (sliceFirstQubit V true) := by rw [hconj]
  have hacc : subtestAcceptProb L U V =
      ‖(a₀ : ℂ) • sliceFirstQubit V false + (a₁ : ℂ) • vTilde₁‖ ^ 2 := by
    unfold subtestAcceptProb
    rw [← L.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hd_pos : (0 : ℝ) < (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card (Fin d → Bool)) := Real.sqrt_pos.mpr hd_pos
    have hsl0 : (sliceTail L ℓ U).ofLp false =
        (a₀ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₀ ℓ := by
      rw [sliceTail_ofLp, ← smul_condFirstQubit U false, inner_smul_right, hU₀_coord ℓ]
      ring
    have hsl1 : (sliceTail L ℓ U).ofLp true =
        (a₁ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₁ ℓ := by
      rw [sliceTail_ofLp, ← smul_condFirstQubit U true, inner_smul_right, hU₁_coord ℓ]
      ring
    have hnorm_sl : ‖sliceTail L ℓ U‖ = (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ := by
      have hsq : ‖sliceTail L ℓ U‖ ^ 2 = ((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, hsl0, hsl1]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos hsqrt_pos, hω₀ ℓ, hω₁ ℓ, mul_one, mul_pow, sq_abs]
        have : a₁ ^ 2 * (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ ^ 2 +
            a₀ ^ 2 * (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ ^ 2 =
            (a₀ ^ 2 + a₁ ^ 2) * (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ ^ 2 := by ring
        rw [this, ha_sq, one_mul]
      nlinarith [norm_nonneg (sliceTail L ℓ U), inv_pos.mpr hsqrt_pos]
    have hcond : condTail L ℓ U =
        ((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) • sliceTail L ℓ U := by
      unfold condTail
      have hne : ‖sliceTail L ℓ U‖ ≠ 0 := by rw [hnorm_sl]; exact (inv_pos.mpr hsqrt_pos).ne'
      simp only [hne, ↓reduceIte]
      rw [hnorm_sl, inv_inv]
    have hinner_eq : inner ℂ (condTail L ℓ U) (sliceTail L ℓ V) =
        star (ω₀ ℓ) *
          inner ℂ (L ℓ) ((a₀ : ℂ) • sliceFirstQubit V false + (a₁ : ℂ) • vTilde₁) := by
      rw [hcond, inner_smul_left, PiLp.inner_apply, Fintype.sum_bool, hsl0, hsl1,
        sliceTail_ofLp, sliceTail_ofLp, inner_add_right, inner_smul_right, inner_smul_right,
        hvTilde_coord ℓ, Complex.conj_ofReal]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_mul']
      have hsc : ((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one]
      have hconj : star (ω₀ ℓ) * star (ζ ℓ) = star (ω₁ ℓ) := by
        rw [← star_mul', mul_comm (ω₀ ℓ), hζ_mul ℓ]
      have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp_rw [hstar_real]
      calc ((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) *
            (inner ℂ (L ℓ) (sliceFirstQubit V true) *
              (((a₁ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ)) *
                star (ω₁ ℓ)) +
            inner ℂ (L ℓ) (sliceFirstQubit V false) *
              (((a₀ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ)) *
                star (ω₀ ℓ)))
          = (((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ)) *
            ((a₀ : ℂ) * star (ω₀ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V false) +
             (a₁ : ℂ) * star (ω₁ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true)) := by ring
        _ = (a₀ : ℂ) * star (ω₀ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V false) +
            (a₁ : ℂ) * (star (ω₀ ℓ) * star (ζ ℓ)) * inner ℂ (L ℓ) (sliceFirstQubit V true) := by
            rw [hsc, one_mul, hconj]
        _ = star (ω₀ ℓ) * ((a₀ : ℂ) * inner ℂ (L ℓ) (sliceFirstQubit V false) +
            (a₁ : ℂ) * (star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true))) := by ring
    rw [hinner_eq, norm_mul, norm_star, hω₀ ℓ, one_mul]
  have hrej : subtestRejectProb L U V =
      ‖(a₁ : ℂ) • sliceFirstQubit V false - (a₀ : ℂ) • vTilde₁‖ ^ 2 := by
    have hsum := subtestAcceptProb_add_rejectProb L U V
    rw [hV, one_pow, hacc] at hsum
    have hrot := norm_sq_rot_add_sq a₀ a₁ (sliceFirstQubit V false) vTilde₁
    have hv_sq : ‖sliceFirstQubit V false‖ ^ 2 + ‖vTilde₁‖ ^ 2 = 1 := by
      rw [hvTilde_norm, ← norm_sq_eq_sum_sliceFirstQubit, hV, one_pow]
    rw [ha_sq, hv_sq, mul_one] at hrot
    linarith
  exact ⟨vTilde₁, hvTilde_norm, hvTilde_inner, hacc, hrej⟩

/-! ### Exact formula for `fidelityGap` (Proposition in Section 2.3) and `thm:subtest` -/

/-- **Proposition (Section 2.3)**: For any unit states `U, V : Qubits (d + 1)`,
`Δ(|V⟩ : |U⟩) = |a¹ ⟨U⁰|v⁰⟩ - a⁰ ⟨U¹|v¹⟩|²`. -/
theorem fidelityGap_eq_norm_sq {d : ℕ} {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) :
    fidelityGap V U =
      ‖((‖sliceFirstQubit U true‖ : ℝ) : ℂ) *
          inner ℂ (condFirstQubit U false) (sliceFirstQubit V false) -
        ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) *
          inner ℂ (condFirstQubit U true) (sliceFirstQubit V true)‖ ^ 2 := by
  let a₀ : ℝ := ‖sliceFirstQubit U false‖
  let a₁ : ℝ := ‖sliceFirstQubit U true‖
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    have h := norm_sq_eq_sum_sliceFirstQubit U
    rw [hU, one_pow] at h
    exact h.symm
  let z₀ : ℂ := inner ℂ (condFirstQubit U false) (sliceFirstQubit V false)
  let z₁ : ℂ := inner ℂ (condFirstQubit U true) (sliceFirstQubit V true)
  have hterm : ∀ b : Bool,
      ‖sliceFirstQubit V b‖ ^ 2 * ‖inner ℂ (condFirstQubit U b) (condFirstQubit V b)‖ ^ 2 =
        ‖inner ℂ (condFirstQubit U b) (sliceFirstQubit V b)‖ ^ 2 := by
    intro b
    conv_rhs => rw [← smul_condFirstQubit V b]
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mul_pow]
  have huv : inner ℂ U V = (a₀ : ℂ) * z₀ + (a₁ : ℂ) * z₁ := by
    rw [inner_eq_sum_sliceFirstQubit]
    conv_lhs =>
      rw [← smul_condFirstQubit U false, ← smul_condFirstQubit U true]
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  unfold fidelityGap
  rw [hterm false, hterm true, huv]
  have hrot := norm_sq_rot_add_sq (E := ℂ) a₀ a₁ z₀ z₁
  simp only [smul_eq_mul] at hrot
  rw [ha_sq, one_mul] at hrot
  change ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 - ‖(a₀ : ℂ) * z₀ + (a₁ : ℂ) * z₁‖ ^ 2 =
    ‖(a₁ : ℂ) * z₀ - (a₀ : ℂ) * z₁‖ ^ 2
  linarith

/-- **Remark 2 (`rem:nonneg`, Section 2.2)**: The fidelity gap `Δ(|V⟩ : |U⟩)` is always
nonnegative. -/
theorem fidelityGap_nonneg {d : ℕ} {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) :
    0 ≤ fidelityGap V U := by
  rw [fidelityGap_eq_norm_sq hU]
  positivity

/-- **Theorem 4 (`thm:subtest`, Acceptance bound, Section 2.2)**: If `|U⁰⟩` and `|U¹⟩` are both
phase states in an orthonormal basis `L`, then `Pr[SubTest_L(|V⟩ : |U⟩) accepts] ≥ |⟨U|V⟩|²`. -/
theorem subtest_accept_ge {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hU₀ : IsPhaseState L (condFirstQubit U false))
    (hU₁ : IsPhaseState L (condFirstQubit U true)) :
    ‖inner ℂ U V‖ ^ 2 ≤ subtestAcceptProb L U V := by
  obtain ⟨vTilde₁, _, hvInner, hacc, _⟩ := exists_rotated_subtest_eq L hU hV hU₀ hU₁
  rw [hacc]
  have huv : inner ℂ U V =
      inner ℂ (condFirstQubit U false)
        (((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
         ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁) := by
    rw [inner_eq_sum_sliceFirstQubit, inner_add_right, inner_smul_right, inner_smul_right,
      hvInner]
    conv_lhs =>
      rw [← smul_condFirstQubit U false, ← smul_condFirstQubit U true]
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [huv]
  have hcs : ‖inner ℂ (condFirstQubit U false)
      (((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
       ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁)‖ ≤
      ‖condFirstQubit U false‖ *
        ‖((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
         ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁‖ :=
    norm_inner_le_norm _ _
  rw [norm_condFirstQubit, one_mul] at hcs
  nlinarith [norm_nonneg (inner ℂ (condFirstQubit U false)
    (((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
     ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁))]

/-- **Theorem 4 (`thm:subtest`, Rejection bound, Section 2.2)**: If `|U⁰⟩` and `|U¹⟩` are both
phase states in an orthonormal basis `L`, then `Pr[SubTest_L(|V⟩ : |U⟩) rejects] ≥ Δ(|V⟩ : |U⟩)`. -/
theorem subtest_reject_ge {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hU₀ : IsPhaseState L (condFirstQubit U false))
    (hU₁ : IsPhaseState L (condFirstQubit U true)) :
    fidelityGap V U ≤ subtestRejectProb L U V := by
  obtain ⟨vTilde₁, _, hvInner, _, hrej⟩ := exists_rotated_subtest_eq L hU hV hU₀ hU₁
  rw [hrej, fidelityGap_eq_norm_sq hU]
  have hdiff : ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) *
        inner ℂ (condFirstQubit U false) (sliceFirstQubit V false) -
      ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) *
        inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) =
      inner ℂ (condFirstQubit U false)
        (((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
         ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hvInner]
  rw [hdiff]
  have hcs : ‖inner ℂ (condFirstQubit U false)
      (((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
       ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁)‖ ≤
      ‖condFirstQubit U false‖ *
        ‖((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
         ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁‖ :=
    norm_inner_le_norm _ _
  rw [norm_condFirstQubit, one_mul] at hcs
  nlinarith [norm_nonneg (inner ℂ (condFirstQubit U false)
    (((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
     ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁))]

/-! ### Counterexample for the literal typesetting typo `\ket{\lab^{x1}}` in `thm:subtest` -/

/-- Counterexample showing that if `L` makes `|U⁰⟩` and `|V¹⟩` (rather than `|U⁰⟩` and `|U¹⟩`)
phase states, the rejection bound `Pr[SubTest rejects] ≥ Δ(|V⟩ : |U⟩)` fails:
take `|U⟩ = (|0+⟩ + |10⟩)/√2`, `|V⟩ = (|01⟩ - |1+⟩)/√2`, and computational basis `L = {|0⟩, |1⟩}`,
for which `Pr[reject] = 1/3 < 1/2 = Δ(|V⟩ : |U⟩)`. -/
theorem subtest_literal_lab_counterexample :
    ∃ (U V : Qubits 2) (T : DTBasis 1),
      ‖U‖ = 1 ∧ ‖V‖ = 1 ∧
      IsPhaseState T.toOrthonormalBasis (condFirstQubit U false) ∧
      IsPhaseState T.toOrthonormalBasis (condFirstQubit V true) ∧
      subtestRejectProb T.toOrthonormalBasis U V < fidelityGap V U := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let U : Qubits 2 := WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    match x 0, x 1 with
    | false, false => (2⁻¹ : ℂ)
    | false, true => (2⁻¹ : ℂ)
    | true, false => s2
    | true, true => 0)
  let V : Qubits 2 := WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    match x 0, x 1 with
    | false, false => 0
    | false, true => s2
    | true, false => -(2⁻¹ : ℂ)
    | true, true => -(2⁻¹ : ℂ))
  let T : DTBasis 1 := DTBasis.constant SingleQubitBasis.computational 1
  have hs2_norm : ‖s2‖ ^ 2 = 2⁻¹ := by
    simp only [s2, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℝ,
      ∑ x : Fin 2 → Bool, f x =
        f (Fin.cons false (fun _ ↦ false)) + f (Fin.cons false (fun _ ↦ true)) +
        f (Fin.cons true (fun _ ↦ false)) + f (Fin.cons true (fun _ ↦ true)) := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p ↦ Fin.cons p.1 (fun _ ↦ p.2)
        left_inv := fun x ↦ by
          funext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp [e]; ring
  have hU : ‖U‖ = 1 := by
    have hsq : ‖U‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, hsum2]
      simp [U, hs2_norm]
      norm_num
    nlinarith [norm_nonneg U]
  have hV : ‖V‖ = 1 := by
    have hsq : ‖V‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, hsum2]
      simp [V, hs2_norm]
      norm_num
    nlinarith [norm_nonneg V]
  have hsum1R : ∀ (f : (Fin 1 → Bool) → ℝ),
      ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun x ↦ x 0
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ by funext i; fin_cases i; rfl
        right_inv := fun b ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, add_comm]
    rfl
  have hsum1C : ∀ (f : (Fin 1 → Bool) → ℂ),
      ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun x ↦ x 0
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ by funext i; fin_cases i; rfl
        right_inv := fun b ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, add_comm]
    rfl
  have hTleaf : ∀ (ℓ x : Fin 1 → Bool),
      (T.leafVec ℓ).ofLp x = if x = ℓ then 1 else 0 := by
    intro ℓ x
    simp only [T, DTBasis.constant_succ, DTBasis.constant_zero, DTBasis.leafVec_node,
      DTBasis.leafVec_leaf, tensorHead_ofLp, SingleQubitBasis.computational_vec, ket_apply,
      ite_self]
    have htail : Fin.tail x = Fin.elim0 := Subsingleton.elim _ _
    simp only [htail, ↓reduceIte, mul_one]
    have hiff : x 0 = ℓ 0 ↔ x = ℓ := by
      constructor
      · intro h; funext i; fin_cases i; exact h
      · intro h; rw [h]
    by_cases h : x 0 = ℓ 0
    · simp [hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hinnerT : ∀ (ℓ : Fin 1 → Bool) (w : Qubits 1),
      inner ℂ (T.leafVec ℓ) w = w.ofLp ℓ := by
    intro ℓ w
    rw [PiLp.inner_apply, Finset.sum_eq_single ℓ]
    · simp [RCLike.inner_apply, hTleaf ℓ ℓ]
    · intro x _ hx
      simp [RCLike.inner_apply, hTleaf ℓ x, hx]
    · intro h; exact (h (Finset.mem_univ ℓ)).elim
  have hnorm_u0 : ‖sliceFirstQubit U false‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖sliceFirstQubit U false‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum1R]
      simp [U, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (sliceFirstQubit U false),
      inv_nonneg.mpr (Real.sqrt_nonneg 2)]
  have hnorm_v1 : ‖sliceFirstQubit V true‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖sliceFirstQubit V true‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum1R]
      simp [V, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (sliceFirstQubit V true),
      inv_nonneg.mpr (Real.sqrt_nonneg 2)]
  have hU0_phase : IsPhaseState T.toOrthonormalBasis (condFirstQubit U false) := by
    rw [isPhaseState_iff]
    intro ℓ
    rw [DTBasis.toOrthonormalBasis_apply, hinnerT,
      condFirstQubit_eq_smul_of_ne_zero U false (by rw [hnorm_u0]; positivity), hnorm_u0, inv_inv]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sliceFirstQubit_ofLp,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
    cases h0 : ℓ 0 <;>
      simp [U, h0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have hV1_phase : IsPhaseState T.toOrthonormalBasis (condFirstQubit V true) := by
    rw [isPhaseState_iff]
    intro ℓ
    rw [DTBasis.toOrthonormalBasis_apply, hinnerT,
      condFirstQubit_eq_smul_of_ne_zero V true (by rw [hnorm_v1]; positivity), hnorm_v1, inv_inv]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sliceFirstQubit_ofLp,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
    cases h0 : ℓ 0 <;>
      simp [V, h0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  refine ⟨U, V, T, hU, hV, hU0_phase, hV1_phase, ?_⟩
  have hgap : fidelityGap V U = 2⁻¹ := by
    rw [fidelityGap_eq_norm_sq hU]
    have hnorm_u1 : ‖sliceFirstQubit U true‖ = (Real.sqrt 2)⁻¹ := by
      have hsq : ‖sliceFirstQubit U true‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hsum1R]
        simp [U, hs2_norm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (sliceFirstQubit U true),
        inv_nonneg.mpr (Real.sqrt_nonneg 2)]
    have hinner0 : inner ℂ (condFirstQubit U false) (sliceFirstQubit V false) = (2⁻¹ : ℂ) := by
      rw [condFirstQubit_eq_smul_of_ne_zero U false (by rw [hnorm_u0]; positivity),
        hnorm_u0, inv_inv, inner_smul_left, PiLp.inner_apply, hsum1C]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, sliceFirstQubit_ofLp, U, V,
        Fin.cons_zero, Fin.cons_one, s2, map_inv₀, map_ofNat, zero_mul, zero_add]
      have hsr : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          Complex.ofReal_one]
      calc ((Real.sqrt 2 : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2⁻¹ : ℂ))
          = (((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (2⁻¹ : ℂ) := by ring
        _ = (2⁻¹ : ℂ) := by rw [hsr, one_mul]
    have hinner1 : inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) = -(2⁻¹ : ℂ) := by
      rw [condFirstQubit_eq_smul_of_ne_zero U true (by rw [hnorm_u1]; positivity),
        hnorm_u1, inv_inv, inner_smul_left, PiLp.inner_apply, hsum1C]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, sliceFirstQubit_ofLp, U, V,
        Fin.cons_zero, Fin.cons_one, s2, map_zero, mul_zero, add_zero]
      have hsr : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          Complex.ofReal_one]
      calc ((Real.sqrt 2 : ℝ) : ℂ) * (-(2⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -((((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (2⁻¹ : ℂ)) := by ring
        _ = -(2⁻¹ : ℂ) := by rw [hsr, one_mul]
    rw [hnorm_u0, hnorm_u1, hinner0, hinner1]
    have hcomb : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2⁻¹ : ℂ) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -(2⁻¹ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
    rw [hcomb]
    exact hs2_norm
  have hrej : subtestRejectProb T.toOrthonormalBasis U V = 3⁻¹ := by
    have hacc_rej := subtestAcceptProb_add_rejectProb T.toOrthonormalBasis U V
    rw [hV, one_pow] at hacc_rej
    have hacc : subtestAcceptProb T.toOrthonormalBasis U V = 2 / 3 := by
      unfold subtestAcceptProb
      rw [hsum1R]
      -- Branch ℓ = 0: sliceTail U = (1/2, 1/√2), ‖·‖² = 3/4; sliceTail V = (0, -1/2)
      -- |⟪condTail U, sliceTail V⟫|² = (1/4 * 1/2) / (3/4) = 1/6.
      have h0 : ‖inner ℂ (condTail T.toOrthonormalBasis (fun _ ↦ false) U)
          (sliceTail T.toOrthonormalBasis (fun _ ↦ false) V)‖ ^ 2 = 6⁻¹ := by
        have hsl_norm_sq : ‖sliceTail T.toOrthonormalBasis (fun _ ↦ false) U‖ ^ 2 = 3 / 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp only [sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply, hinnerT,
            sliceFirstQubit_ofLp, U, Fin.cons_zero, Fin.cons_one, hs2_norm]
          norm_num
        have hsl_pos : 0 < ‖sliceTail T.toOrthonormalBasis (fun _ ↦ false) U‖ := by
          nlinarith [norm_nonneg (sliceTail T.toOrthonormalBasis (fun _ ↦ false) U)]
        rw [condTail]
        simp only [hsl_pos.ne', ↓reduceIte, inner_smul_left, Complex.conj_ofReal, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hsl_pos, mul_pow, inv_pow,
          hsl_norm_sq]
        have hdot : ‖inner ℂ (sliceTail T.toOrthonormalBasis (fun _ ↦ false) U)
            (sliceTail T.toOrthonormalBasis (fun _ ↦ false) V)‖ ^ 2 = 8⁻¹ := by
          rw [PiLp.inner_apply, Fintype.sum_bool]
          simp only [RCLike.inner_apply, sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply,
            hinnerT, sliceFirstQubit_ofLp, U, V, Fin.cons_zero, Fin.cons_one, zero_mul, add_zero,
            norm_mul, norm_neg, starRingEnd_apply, norm_star, mul_pow, hs2_norm]
          norm_num
        rw [hdot]; norm_num
      -- Branch ℓ = 1: sliceTail U = (1/2, 0), ‖·‖² = 1/4; sliceTail V = (1/√2, -1/2)
      -- |⟪condTail U, sliceTail V⟫|² = (1/4 * 1/2) / (1/4) = 1/2.
      have h1 : ‖inner ℂ (condTail T.toOrthonormalBasis (fun _ ↦ true) U)
          (sliceTail T.toOrthonormalBasis (fun _ ↦ true) V)‖ ^ 2 = 2⁻¹ := by
        have hsl_norm_sq : ‖sliceTail T.toOrthonormalBasis (fun _ ↦ true) U‖ ^ 2 = 4⁻¹ := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp only [sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply, hinnerT,
            sliceFirstQubit_ofLp, U, Fin.cons_zero, Fin.cons_one]
          norm_num
        have hsl_pos : 0 < ‖sliceTail T.toOrthonormalBasis (fun _ ↦ true) U‖ := by
          nlinarith [norm_nonneg (sliceTail T.toOrthonormalBasis (fun _ ↦ true) U)]
        rw [condTail]
        simp only [hsl_pos.ne', ↓reduceIte, inner_smul_left, Complex.conj_ofReal, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hsl_pos, mul_pow, inv_pow,
          hsl_norm_sq]
        have hdot : ‖inner ℂ (sliceTail T.toOrthonormalBasis (fun _ ↦ true) U)
            (sliceTail T.toOrthonormalBasis (fun _ ↦ true) V)‖ ^ 2 = 8⁻¹ := by
          rw [PiLp.inner_apply, Fintype.sum_bool]
          simp only [RCLike.inner_apply, sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply,
            hinnerT, sliceFirstQubit_ofLp, U, V, Fin.cons_zero, Fin.cons_one, map_zero, mul_zero,
            zero_add, norm_mul, starRingEnd_apply, norm_star, mul_pow, hs2_norm]
          norm_num
        rw [hdot]; norm_num
      rw [h0, h1]; norm_num
    linarith
  rw [hrej, hgap]
  norm_num

end Papers.arxiv_2506_11355
end

-- === OracleDT ===


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


/-!
# Online Oracle DT-Basis Construction and Lemma 2 (`lem:computational efficiency`)

Implements the online product-projector oracle algorithm of Section 2.4 (`arXiv:2506.11355`) for
measuring in a simultaneous phase-state decision tree basis using `O(n)` oracle queries and `n`
single-qubit measurements.

## Main definitions

* `TwoOracleSingleQubitProtocol`: adaptive single-qubit measurement protocol querying two
  product-projector oracles `O₀, O₁`.
* `onlineDTProtocolTwo`: explicit `TwoOracleSingleQubitProtocol` implementing `lem:computational
  efficiency` with `6m` queries and `m` single-qubit measurements.
* `onlineDTLoop`, `onlineDTBasis`: single-oracle suffix DT-basis subroutine used by Algorithm 1.

## Main results

* `computational_efficiency_dtBasis` (`lem:computational efficiency`, Section 2.4): given
  product-projector oracle access to `|ψ⁰⟩` and `|ψ¹⟩`, `onlineDTProtocolTwo` uses `6m` oracle
  queries and `m` single-qubit measurements (`7m` total steps) and implements measurement in a
  DT basis `T` in which both `|ψ⁰⟩` and `|ψ¹⟩` are phase states.
* `onlineDTLoop_queryCount_le`, `onlineDTLoop_measCount_eq`, `onlineDTBasis_isPhaseState`:
  query/measurement bounds and phase-state correctness for the single-oracle subroutine.
-/

section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Helper operations on queries and unit Bloch normalization -/

/-- Normalize an arbitrary `r : Fin 3 → ℝ` to a unit vector (defaulting to `(0, 0, 1)` if zero).
For any unit vector `r` (`r ⬝ᵥ r = 1`), `normalizeBloch r = r`. -/
noncomputable def normalizeBloch (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if r ⬝ᵥ r = 0 then ![0, 0, 1] else (Real.sqrt (r ⬝ᵥ r))⁻¹ • r

/-- `normalizeBloch r` always has unit Euclidean norm. -/
theorem normalizeBloch_dot_self (r : Fin 3 → ℝ) :
    normalizeBloch r ⬝ᵥ normalizeBloch r = 1 := by
  unfold normalizeBloch
  split_ifs with h
  · simp [dotProduct, Fin.sum_univ_three]
  · have hnn : 0 ≤ r ⬝ᵥ r := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith
    have hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne hnn (Ne.symm h)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- `normalizeBloch` is the identity on unit vectors. -/
theorem normalizeBloch_of_dot_eq_one {r : Fin 3 → ℝ} (hr : r ⬝ᵥ r = 1) :
    normalizeBloch r = r := by
  unfold normalizeBloch
  rw [hr]
  simp

/-- Reconstruct a Bloch vector from three scaled oracle probabilities `pPlus, pI, pZero` with
scale `s` (defaulting to `(0, 0, 1)` when `s = 0`). -/
noncomputable def blochFromScaledQueries (s pPlus pI pZero : ℝ) : Fin 3 → ℝ :=
  if s = 0 then ![0, 0, 1]
  else ![2 * (pPlus / s) - 1, 2 * (pI / s) - 1, 2 * (pZero / s) - 1]

/-- Evaluation of `blochFromScaledQueries` for nonzero scale `s`. -/
theorem blochFromScaledQueries_of_ne_zero {s : ℝ} (hs : s ≠ 0) (pPlus pI pZero : ℝ) :
    blochFromScaledQueries s pPlus pI pZero =
      ![2 * (pPlus / s) - 1, 2 * (pI / s) - 1, 2 * (pZero / s) - 1] := by
  simp [blochFromScaledQueries, hs]

/-- Override a `ProductProjectorQuery n` on qubits `[off, off + d)` with `t : Fin d → ...`. -/
def overrideRange {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (t : ProductProjectorQuery d) : ProductProjectorQuery n :=
  fun i ↦
    if h : off ≤ i.val ∧ i.val < off + d then t ⟨i.val - off, by omega⟩ else q i

/-- Value of `overrideRange` at an index inside `[off, off + d)`. -/
theorem overrideRange_of_mem {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (t : ProductProjectorQuery d) {i : Fin n} (hi : off ≤ i.val ∧ i.val < off + d) :
    overrideRange q off d t i = t ⟨i.val - off, by omega⟩ := by
  unfold overrideRange
  simp [hi]

/-- Value of `overrideRange` at an index outside `[off, off + d)`. -/
theorem overrideRange_of_not_mem {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (t : ProductProjectorQuery d) {i : Fin n} (hi : ¬(off ≤ i.val ∧ i.val < off + d)) :
    overrideRange q off d t i = q i := by
  unfold overrideRange
  simp [hi]

/-- Overriding an empty range leaves `q` unchanged. -/
theorem overrideRange_zero {n : ℕ} (q : ProductProjectorQuery n) (off : ℕ)
    (t : ProductProjectorQuery 0) :
    overrideRange q off 0 t = q := by
  funext i
  exact overrideRange_of_not_mem q off 0 t (by omega)

/-- Updating index `off` of `overrideRange q (off + 1) d` equals `overrideRange q off (d + 1)`. -/
theorem overrideRange_cons {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (hoff : off < n) (P : SingleQubitProjector) (t : ProductProjectorQuery d) :
    overrideRange (Function.update q ⟨off, hoff⟩ P) (off + 1) d t =
      overrideRange q off (d + 1) (Fin.cons P t) := by
  funext i
  unfold overrideRange
  split_ifs with h1 h2 h2
  · have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
        Fin.succ ⟨i.val - (off + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, Fin.cons_succ]
  · omega
  · have hi : i = ⟨off, hoff⟩ := by ext; dsimp; omega
    have hupd : Function.update q ⟨off, hoff⟩ P i = P := by rw [hi, Function.update_self]
    rw [hupd]
    have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; dsimp; omega
    rw [hidx, Fin.cons_zero]
  · have hne : i ≠ ⟨off, hoff⟩ := fun h ↦ h2 (by subst h; dsimp; omega)
    rw [Function.update_of_ne hne]

/-- Updating `q` at coordinate `off` with `P` equals `overrideRange q off (d + 1)` with
`P` at head and `Id` on the tail, provided `q` already has `Id` on `[off, off + d + 1)`. -/
theorem update_eq_overrideRange_head {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (hoff : off + (d + 1) ≤ n)
    (hq : ∀ j : Fin (d + 1), q ⟨off + j.val, by omega⟩ = .id)
    (P : SingleQubitProjector) :
    Function.update q ⟨off, by omega⟩ P =
      overrideRange q off (d + 1) (Fin.cons P (fun _ ↦ .id)) := by
  funext i
  unfold overrideRange
  by_cases h0 : i = ⟨off, by omega⟩
  · subst h0
    rw [Function.update_self]
    split_ifs with h1
    · have hidx : (⟨off - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; simp
      rw [hidx, Fin.cons_zero]
    · dsimp at h1; omega
  · rw [Function.update_of_ne h0]
    split_ifs with h1
    · have hne : i.val ≠ off := fun h ↦ h0 (by ext; exact h)
      have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
          Fin.succ ⟨i.val - off - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, Fin.cons_succ]
      have hj := hq ⟨i.val - off, by omega⟩
      have heq : (⟨off + (i.val - off), by omega⟩ : Fin n) = i := by ext; dsimp; omega
      rw [heq] at hj
      exact hj
    · rfl

/-- Oracle probability of `|u⟩⟨u| ⊗ Id^{⊗ d}` on a `(d + 1)`-qubit pure state `φ` equals
`pureStateFidelity u (reducedFirstQubit φ)`. -/
theorem stateOracle_head_rankOne {d : ℕ} (φ : Qubits (d + 1)) (u : Qubit) (hu : ‖u‖ = 1) :
    stateOracle φ (Fin.cons (.rankOne u hu) (fun _ ↦ .id)) =
      pureStateFidelity u (reducedFirstQubit φ) := by
  rw [stateOracle_apply, pureStateFidelity_eq_trace_mul]
  congr 1
  let heq : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨a, t⟩ ↦ Prod.ext (by simp) (by simp) }
  have hmat : ∀ (a b : Bool) (y z : Fin d → Bool),
      ProductProjectorQuery.toMatrix
        (Fin.cons (SingleQubitProjector.rankOne u hu) (fun _ ↦ .id))
        (Fin.cons a y) (Fin.cons b z) =
      if y = z then pureState u a b else 0 := by
    intro a b y z
    rw [ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.rankOne_mat,
      SingleQubitProjector.id_mat, Matrix.one_apply]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp only [hyz, ↓reduceIte]
      have hex : ∃ j : Fin d, y j ≠ z j := by
        by_contra hall
        push Not at hall
        exact hyz (funext hall)
      obtain ⟨j, hj⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  have hinner : ∀ p : Bool × (Fin d → Bool),
      ∑ x : Fin (d + 1) → Bool,
        star (φ.ofLp (heq.symm p)) *
          (ProductProjectorQuery.toMatrix
            (Fin.cons (SingleQubitProjector.rankOne u hu) (fun _ ↦ .id))
            (heq.symm p) x * φ.ofLp x) =
      ∑ b : Bool, star (φ.ofLp (Fin.cons p.1 p.2)) *
        (pureState u p.1 b * φ.ofLp (Fin.cons b p.2)) := by
    intro ⟨a, y⟩
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [heq, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single y]
    · rw [hmat]; simp
    · intro z _ hzy
      rw [hmat]; simp [Ne.symm hzy]
    · intro h; exact (h (Finset.mem_univ y)).elim
  simp_rw [hinner]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, pureState_apply, reducedFirstQubit_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Oracle probability of `|B_b⟩⟨B_b| ⊗ t` on `φ : Qubits (d + 1)` equals the oracle probability
of `t` on the unnormalized post-measurement vector `projectFirstQubit B b φ`. -/
theorem stateOracle_cons_ofBasis {d : ℕ} (φ : Qubits (d + 1)) (B : SingleQubitBasis) (b : Bool)
    (t : ProductProjectorQuery d) :
    stateOracle φ (Fin.cons (.ofBasis B b) t) = stateOracle (projectFirstQubit B b φ) t := by
  rw [stateOracle_apply, stateOracle_apply]
  congr 1
  let heq : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨a, r⟩ ↦ Prod.ext (by simp) (by simp) }
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  have hrhs : ∀ y : Fin d → Bool,
      ∑ z : Fin d → Bool,
        star ((projectFirstQubit B b φ).ofLp y) *
          (t.toMatrix y z * (projectFirstQubit B b φ).ofLp z) =
      ∑ a : Bool, ∑ c : Bool, ∑ z : Fin d → Bool,
        star (φ.ofLp (Fin.cons a y)) *
          ((pureState (B.vec b) a c * t.toMatrix y z) * φ.ofLp (Fin.cons c z)) := by
    intro y
    simp only [projectFirstQubit_ofLp, Fintype.sum_bool, pureState_apply, star_add, star_mul',
      star_star, Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hrhs y]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [heq, Equiv.coe_fn_symm_mk, ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.ofBasis_mat]

/-- Scaling `stateOracle` by a nonnegative real scalar `c`: `stateOracle (c • φ) q = c² * ...`. -/
theorem stateOracle_real_smul {d : ℕ} (c : ℝ) (φ : Qubits d) (q : ProductProjectorQuery d) :
    stateOracle ((c : ℂ) • φ) q = c ^ 2 * stateOracle φ q := by
  rw [stateOracle_apply, stateOracle_apply]
  have h : star ((c : ℂ) • φ).ofLp ⬝ᵥ (q.toMatrix *ᵥ ((c : ℂ) • φ).ofLp) =
      ((c ^ 2 : ℝ) : ℂ) * (star φ.ofLp ⬝ᵥ (q.toMatrix *ᵥ φ.ofLp)) := by
    simp only [WithLp.ofLp_smul, dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### Two-oracle protocol and Lemma 2 (`lem:computational efficiency`) -/

/-- An adaptive single-qubit measurement protocol on `m` qubits interacting with two
product-projector oracles `O₀, O₁` (`false` queries `O₀`, `true` queries `O₁`). -/
inductive TwoOracleSingleQubitProtocol (m : ℕ) (α : Type) : Finset (Fin m) → Type
  /-- Halt and output `out`. -/
  | done {measured : Finset (Fin m)} (out : α) : TwoOracleSingleQubitProtocol m α measured
  /-- Query oracle `which` (`false` = `O₀`, `true` = `O₁`) at `q`. -/
  | query {measured : Finset (Fin m)} (which : Bool) (q : ProductProjectorQuery m)
      (next : ℝ → TwoOracleSingleQubitProtocol m α measured) :
      TwoOracleSingleQubitProtocol m α measured
  /-- Measure an unmeasured qubit `qubit` in basis `basis`. -/
  | measure {measured : Finset (Fin m)} (qubit : Fin m) (hfresh : qubit ∉ measured)
      (basis : SingleQubitBasis)
      (next : Bool → TwoOracleSingleQubitProtocol m α (insert qubit measured)) :
      TwoOracleSingleQubitProtocol m α measured

namespace TwoOracleSingleQubitProtocol

/-- Evaluate a two-oracle protocol against concrete oracles `O₀, O₁`. -/
def evalOracles {m : ℕ} {α : Type} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    {s : Finset (Fin m)} → TwoOracleSingleQubitProtocol m α s → SingleQubitAdaptive m α s
  | _, .done out => .done out
  | _, .query which q next => (next (if which then O₁ q else O₀ q)).evalOracles O₀ O₁
  | _, .measure i hfresh B next => .measure i hfresh B (fun b ↦ (next b).evalOracles O₀ O₁)

/-- Worst-case oracle query count against `O₀, O₁`. -/
def queryCount {m : ℕ} {α : Type} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    {s : Finset (Fin m)} → TwoOracleSingleQubitProtocol m α s → ℕ
  | _, .done _ => 0
  | _, .query which q next => 1 + (next (if which then O₁ q else O₀ q)).queryCount O₀ O₁
  | _, .measure _ _ _ next =>
    max ((next false).queryCount O₀ O₁) ((next true).queryCount O₀ O₁)

/-- Worst-case number of single-qubit measurements against `O₀, O₁`. -/
def measCount {m : ℕ} {α : Type} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    {s : Finset (Fin m)} → TwoOracleSingleQubitProtocol m α s → ℕ
  | _, .done _ => 0
  | _, .query which q next => (next (if which then O₁ q else O₀ q)).measCount O₀ O₁
  | _, .measure _ _ _ next =>
    1 + max ((next false).measCount O₀ O₁) ((next true).measCount O₀ O₁)

/-- Induced `POVM` of a two-oracle protocol evaluated on `O₀, O₁`. -/
noncomputable def toPOVM {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : TwoOracleSingleQubitProtocol m α ∅) (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    POVM α (Fin m → Bool) :=
  (P.evalOracles O₀ O₁).toPOVM

/-- Effect of `(P.toPOVM O₀ O₁)` at outcome `a`. -/
@[simp]
theorem toPOVM_effect {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : TwoOracleSingleQubitProtocol m α ∅) (O₀ O₁ : ProductProjectorQuery m → ℝ) (a : α) :
    (P.toPOVM O₀ O₁).effect a = (P.evalOracles O₀ O₁).effect (fun _ ↦ .id) a := by
  simp [toPOVM]

end TwoOracleSingleQubitProtocol

/-- Online two-oracle DT-basis protocol on `d` suffix qubits `[off, off + d)` (Lemma 2). -/
noncomputable def onlineDTProtocolTwoAux {m : ℕ} :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ m) →
    {measured : Finset (Fin m)} →
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured) →
    (acc : ProductProjectorQuery m) → (scale : ℝ) →
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m') →
    TwoOracleSingleQubitProtocol m (Fin m → Bool) measured
  | 0, _, _, _, _, _, _, cont => cont Fin.elim0
  | d + 1, off, hoff, _, hfresh, acc, scale, cont =>
    let idx : Fin m := ⟨off, by omega⟩
    .query false (Function.update acc idx (.rankOne ketPlus norm_ketPlus)) fun p0Plus ↦
    .query false (Function.update acc idx (.rankOne ketI norm_ketI)) fun p0I ↦
    .query false (Function.update acc idx (.rankOne ketZero norm_ketZero)) fun p0Zero ↦
    .query true (Function.update acc idx (.rankOne ketPlus norm_ketPlus)) fun p1Plus ↦
    .query true (Function.update acc idx (.rankOne ketI norm_ketI)) fun p1I ↦
    .query true (Function.update acc idx (.rankOne ketZero norm_ketZero)) fun p1Zero ↦
    let r₀ := blochFromScaledQueries scale p0Plus p0I p0Zero
    let r₁ := blochFromScaledQueries scale p1Plus p1I p1Zero
    let B := balancedBasisFromBloch r₀ r₁
    .measure idx (hfresh ⟨0, Nat.zero_lt_succ d⟩) B fun b ↦
      onlineDTProtocolTwoAux d (off + 1) (by omega)
        (fun j ↦ by
          rw [Finset.mem_insert, not_or]
          refine ⟨by intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega, ?_⟩
          have hf := hfresh ⟨j.val + 1, by omega⟩
          have heq : (⟨off + (j.val + 1), by omega⟩ : Fin m) = ⟨off + 1 + j.val, by omega⟩ := by
            ext; dsimp; omega
          rwa [heq] at hf)
        (Function.update acc idx (.ofBasis B b)) (scale / 2)
        (fun tail ↦ cont (Fin.cons b tail))

/-- Top-level two-oracle DT-basis protocol on `m` qubits (`lem:computational efficiency`). -/
noncomputable def onlineDTProtocolTwo (m : ℕ) :
    TwoOracleSingleQubitProtocol m (Fin m → Bool) ∅ :=
  onlineDTProtocolTwoAux m 0 (by omega) (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ .id) 1
    (fun ℓ ↦ .done ℓ)

/-- Deterministic DT basis traced out by `onlineDTProtocolTwoAux` on concrete oracles `O₀, O₁`. -/
noncomputable def onlineDTBasisTwoAux {m : ℕ} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ m) →
    ProductProjectorQuery m → ℝ → DTBasis d
  | 0, _, _, _, _ => .leaf
  | d + 1, off, hoff, acc, scale =>
    let idx : Fin m := ⟨off, by omega⟩
    let r₀ := blochFromScaledQueries scale
      (O₀ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₀ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₀ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let r₁ := blochFromScaledQueries scale
      (O₁ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₁ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₁ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let B := balancedBasisFromBloch r₀ r₁
    .node B
      (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
        (Function.update acc idx (.ofBasis B false)) (scale / 2))
      (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
        (Function.update acc idx (.ofBasis B true)) (scale / 2))

private theorem onlineDTProtocolTwoAux_queryCount {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m) {measured : Finset (Fin m)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery m) (scale : ℝ)
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m')
    (hcont : ∀ ℓ {m'}, (cont ℓ (m' := m')).queryCount O₀ O₁ = 0) :
    (onlineDTProtocolTwoAux d off hoff hfresh acc scale cont).queryCount O₀ O₁ = 6 * d := by
  induction d generalizing off measured acc scale with
  | zero =>
    simp only [onlineDTProtocolTwoAux, Nat.mul_zero]
    exact hcont Fin.elim0
  | succ d ih =>
    simp only [onlineDTProtocolTwoAux, TwoOracleSingleQubitProtocol.queryCount]
    rw [ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _),
        ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _), max_self]
    omega

private theorem onlineDTProtocolTwoAux_measCount {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m) {measured : Finset (Fin m)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery m) (scale : ℝ)
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m')
    (hcont : ∀ ℓ {m'}, (cont ℓ (m' := m')).measCount O₀ O₁ = 0) :
    (onlineDTProtocolTwoAux d off hoff hfresh acc scale cont).measCount O₀ O₁ = d := by
  induction d generalizing off measured acc scale with
  | zero =>
    simp only [onlineDTProtocolTwoAux]
    exact hcont Fin.elim0
  | succ d ih =>
    simp only [onlineDTProtocolTwoAux, TwoOracleSingleQubitProtocol.measCount]
    rw [ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _),
        ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _), max_self]
    omega

/-- Path projector along leaf `ℓ` of a `DTBasis d`. -/
noncomputable def DTBasis.dtLeafQuery :
    {d : ℕ} → DTBasis d → (Fin d → Bool) → ProductProjectorQuery d
  | 0, .leaf, _ => fun i ↦ Fin.elim0 i
  | _ + 1, .node root left right, ℓ =>
    Fin.cons (.ofBasis root (ℓ 0)) ((if ℓ 0 then right else left).dtLeafQuery (Fin.tail ℓ))

/-- Matrix of `T.dtLeafQuery ℓ` equals the rank-one projector `pureState (T.leafVec ℓ)`. -/
theorem dtLeafQuery_toMatrix {d : ℕ} (T : DTBasis d) (ℓ : Fin d → Bool) :
    (T.dtLeafQuery ℓ).toMatrix = pureState (T.leafVec ℓ) := by
  induction T with
  | leaf =>
    ext x y
    have hx : x = Fin.elim0 := Subsingleton.elim x _
    have hy : y = Fin.elim0 := Subsingleton.elim y _
    subst hx; subst hy
    simp [ProductProjectorQuery.toMatrix_apply, pureState_apply, DTBasis.leafVec_leaf, ket_apply]
  | node root left right ihL ihR =>
    ext x y
    rw [ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ, pureState_apply,
      DTBasis.leafVec_node, tensorHead_ofLp, tensorHead_ofLp]
    simp only [DTBasis.dtLeafQuery, Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.ofBasis_mat,
      pureState_apply, star_mul']
    have htail : ∏ i : Fin _,
        ((if ℓ 0 = true then right else left).dtLeafQuery (Fin.tail ℓ) i).mat
          (x i.succ) (y i.succ) =
        ((if ℓ 0 = true then right else left).leafVec (Fin.tail ℓ)).ofLp (Fin.tail x) *
          star (((if ℓ 0 = true then right else left).leafVec (Fin.tail ℓ)).ofLp
            (Fin.tail y)) := by
      cases h0 : ℓ 0
      · simpa [ProductProjectorQuery.toMatrix_apply, pureState_apply, Fin.tail] using
          congr_fun (congr_fun (ihL (Fin.tail ℓ)) (Fin.tail x)) (Fin.tail y)
      · simpa [ProductProjectorQuery.toMatrix_apply, pureState_apply, Fin.tail] using
          congr_fun (congr_fun (ihR (Fin.tail ℓ)) (Fin.tail x)) (Fin.tail y)
    rw [htail]
    ring

private theorem onlineDTProtocolTwoAux_effect {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m) {measured : Finset (Fin m)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery m)
    (hacc : ∀ j : Fin d, acc ⟨off + j.val, by omega⟩ = .id)
    (scale : ℝ) (pref : Fin m → Bool)
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m')
    (hcont : ∀ ℓ {m'} (q : ProductProjectorQuery m) (a : Fin m → Bool),
      ((cont ℓ (m' := m')).evalOracles O₀ O₁).effect q a =
        if (∀ i : Fin m, ∀ hi : off ≤ i.val ∧ i.val < off + d, a i = ℓ ⟨i.val - off, by omega⟩) ∧
           (∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off + d) → a i = pref i)
        then q.toMatrix else 0)
    (a : Fin m → Bool) :
    ((onlineDTProtocolTwoAux d off hoff hfresh acc scale cont).evalOracles O₀ O₁).effect acc a =
      if ∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off + d) → a i = pref i then
        (overrideRange acc off d
          ((onlineDTBasisTwoAux O₀ O₁ d off hoff acc scale).dtLeafQuery
            (fun j : Fin d ↦ a ⟨off + j.val, by omega⟩))).toMatrix
      else 0 := by
  induction d generalizing off measured acc scale pref with
  | zero =>
    simp only [onlineDTProtocolTwoAux]
    rw [hcont Fin.elim0]
    simp only [Nat.add_zero]
    have htriv : ∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off) := fun i h ↦ by omega
    have hiff :
        ((∀ i : Fin m, ∀ hi : off ≤ i.val ∧ i.val < off, a i = Fin.elim0 ⟨i.val - off, by omega⟩) ∧
          (∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off) → a i = pref i)) ↔
        (∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off) → a i = pref i) :=
      ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ (htriv i hi).elim, h⟩⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · congr 1
      funext i
      unfold overrideRange
      split_ifs with h1
      · omega
      · rfl
    · rfl
  | succ d ih =>
    simp only [onlineDTProtocolTwoAux, TwoOracleSingleQubitProtocol.evalOracles,
      SingleQubitAdaptive.effect_measure, Bool.false_eq_true, ↓reduceIte]
    let idx : Fin m := ⟨off, by omega⟩
    let r₀ := blochFromScaledQueries scale
      (O₀ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₀ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₀ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let r₁ := blochFromScaledQueries scale
      (O₁ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₁ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₁ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let B := balancedBasisFromBloch r₀ r₁
    have hacc' : ∀ (b : Bool) (j : Fin d),
        Function.update acc idx (.ofBasis B b) ⟨off + 1 + j.val, by omega⟩ = .id := by
      intro b j
      have hne : (⟨off + 1 + j.val, by omega⟩ : Fin m) ≠ idx := by
        intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
      rw [Function.update_of_ne hne]
      have h1 := hacc ⟨j.val + 1, by omega⟩
      have heq : (⟨off + (j.val + 1), by omega⟩ : Fin m) = ⟨off + 1 + j.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [← heq]
    have hcont' : ∀ (b : Bool) (tail : Fin d → Bool) {m'} (q : ProductProjectorQuery m)
        (a' : Fin m → Bool),
        ((cont (Fin.cons b tail) (m' := m')).evalOracles O₀ O₁).effect q a' =
          if (∀ i : Fin m, ∀ hi : off + 1 ≤ i.val ∧ i.val < off + 1 + d,
                a' i = tail ⟨i.val - (off + 1), by omega⟩) ∧
             (∀ i : Fin m, ¬(off + 1 ≤ i.val ∧ i.val < off + 1 + d) →
                a' i = Function.update pref idx b i)
          then q.toMatrix else 0 := by
      intro b tail m' q a'
      rw [hcont (Fin.cons b tail)]
      congr 1
      refine propext ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · have h1i := h1 i (by omega)
        have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
            Fin.succ ⟨i.val - (off + 1), by omega⟩ := by ext; dsimp; omega
        rwa [hidx, Fin.cons_succ] at h1i
      · by_cases heq : i = idx
        · subst heq
          rw [Function.update_self]
          have h1i := h1 idx (by dsimp [idx]; omega)
          have hidx : (⟨off - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; simp
          simpa [idx, hidx] using h1i
        · rw [Function.update_of_ne heq]
          have hne : i.val ≠ off := fun hv ↦ heq (by ext; exact hv)
          exact h2 i (fun h ↦ hi ⟨by omega, by omega⟩)
      · by_cases heq : i = idx
        · subst heq
          have h2i := h2 idx (by dsimp [idx]; omega)
          rw [Function.update_self] at h2i
          have hidx : (⟨off - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; simp
          simpa [idx, hidx] using h2i
        · have hne : i.val ≠ off := fun hv ↦ heq (by ext; exact hv)
          have h1i := h1 i (by omega)
          have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
              Fin.succ ⟨i.val - (off + 1), by omega⟩ := by ext; dsimp; omega
          rwa [hidx, Fin.cons_succ]
      · have hne : i ≠ idx := fun h ↦ hi (by subst h; dsimp [idx]; omega)
        have h2i := h2 i (by omega)
        rwa [Function.update_of_ne hne] at h2i
    rw [ih (off + 1) (by omega) _ (Function.update acc idx (.ofBasis B false)) (hacc' false)
          (scale / 2) (Function.update pref idx false) _ (hcont' false),
        ih (off + 1) (by omega) _ (Function.update acc idx (.ofBasis B true)) (hacc' true)
          (scale / 2) (Function.update pref idx true) _ (hcont' true)]
    by_cases houter : ∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off + (d + 1)) → a i = pref i
    · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh houter).elim)]
      have hcond_eq : ∀ b : Bool,
          (∀ i : Fin m, ¬(off + 1 ≤ i.val ∧ i.val < off + 1 + d) →
            a i = Function.update pref idx b i) ↔ a idx = b := by
        intro b
        constructor
        · intro h
          simpa [idx] using h idx (by dsimp [idx]; omega)
        · intro hab i hi
          by_cases heq : i = idx
          · subst heq; simp [hab]
          · rw [Function.update_of_ne heq]
            have hne : i.val ≠ off := fun hv ↦ heq (by ext; exact hv)
            exact houter i (by omega)
      rw [if_congr (hcond_eq false) rfl rfl, if_congr (hcond_eq true) rfl rfl]
      cases ha : a idx
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1
        rw [onlineDTBasisTwoAux]
        simp only [DTBasis.dtLeafQuery]
        have ha0 : (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) 0 = false := by
          simpa [idx] using ha
        simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        rw [overrideRange_cons]
        congr 1
        funext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · rfl
        · simp only [Fin.cons_succ]
          have heq : (fun j : Fin d ↦ a ⟨off + 1 + j.val, by omega⟩) =
              Fin.tail (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) := by
            funext r; congr 1; ext; dsimp; omega
          rw [heq]
      · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
        congr 1
        rw [onlineDTBasisTwoAux]
        simp only [DTBasis.dtLeafQuery]
        have ha0 : (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) 0 = true := by
          simpa [idx] using ha
        simp only [ha0, ↓reduceIte]
        rw [overrideRange_cons]
        congr 1
        funext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · rfl
        · simp only [Fin.cons_succ]
          have heq : (fun j : Fin d ↦ a ⟨off + 1 + j.val, by omega⟩) =
              Fin.tail (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) := by
            funext r; congr 1; ext; dsimp; omega
          rw [heq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (houter h).elim)]
      have hfalse : ∀ b : Bool,
          ¬(∀ i : Fin m, ¬(off + 1 ≤ i.val ∧ i.val < off + 1 + d) →
            a i = Function.update pref idx b i) := by
        intro b h
        apply houter
        intro i hi
        have hne : i ≠ idx := fun heq ↦ hi (by subst heq; dsimp [idx]; omega)
        have h1 := h i (by omega)
        rwa [Function.update_of_ne hne] at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ (hfalse false h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hfalse true h).elim), add_zero]

/-- Phase-state correctness of `onlineDTBasisTwoAux` when the oracles match two unit states. -/
theorem onlineDTBasisTwoAux_isPhaseState {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m)
    (acc : ProductProjectorQuery m)
    (hacc : ∀ j : Fin d, acc ⟨off + j.val, by omega⟩ = .id)
    (scale : ℝ) (hscale : 0 < scale)
    {φ₀ φ₁ : Qubits d} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (hO₀ : ∀ t : ProductProjectorQuery d,
      O₀ (overrideRange acc off d t) = scale * stateOracle φ₀ t)
    (hO₁ : ∀ t : ProductProjectorQuery d,
      O₁ (overrideRange acc off d t) = scale * stateOracle φ₁ t) :
    IsPhaseState (onlineDTBasisTwoAux O₀ O₁ d off hoff acc scale).toOrthonormalBasis φ₀ ∧
    IsPhaseState (onlineDTBasisTwoAux O₀ O₁ d off hoff acc scale).toOrthonormalBasis φ₁ := by
  induction d generalizing off acc scale with
  | zero =>
    constructor <;> rw [isPhaseState_iff] <;> intro ℓ
    · simp only [onlineDTBasisTwoAux, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₀
    · simp only [onlineDTBasisTwoAux, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₁
  | succ d ih =>
    let idx : Fin m := ⟨off, by omega⟩
    have hq_rec : ∀ (O : ProductProjectorQuery m → ℝ) (φ : Qubits (d + 1)),
        ‖φ‖ = 1 →
        (∀ t : ProductProjectorQuery (d + 1),
          O (overrideRange acc off (d + 1) t) = scale * stateOracle φ t) →
        blochFromScaledQueries scale
          (O (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
          (O (Function.update acc idx (.rankOne ketI norm_ketI)))
          (O (Function.update acc idx (.rankOne ketZero norm_ketZero))) =
        blochVec (reducedFirstQubit φ) := by
      intro O φ hφ hO
      have hstep : ∀ (u : Qubit) (hu : ‖u‖ = 1),
          O (Function.update acc idx (.rankOne u hu)) / scale =
            pureStateFidelity u (reducedFirstQubit φ) := by
        intro u hu
        rw [update_eq_overrideRange_head acc off d hoff hacc, hO, stateOracle_head_rankOne,
          mul_div_cancel_left₀ _ hscale.ne']
      unfold blochFromScaledQueries
      simp only [hscale.ne', ↓reduceIte, hstep]
      have hd := isDensityMatrix_reducedFirstQubit hφ
      exact (blochVec_eq_tomography hd.posSemidef.isHermitian hd.trace_eq_one).symm
    have hr₀ := hq_rec O₀ φ₀ hφ₀ hO₀
    have hr₁ := hq_rec O₁ φ₁ hφ₁ hO₁
    let B := balancedBasisFromBloch (blochVec (reducedFirstQubit φ₀))
      (blochVec (reducedFirstQubit φ₁))
    have hB₀ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₀) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_left (isDensityMatrix_reducedFirstQubit hφ₀) b
    have hB₁ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₁) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_right (isDensityMatrix_reducedFirstQubit hφ₁) b
    have hnorm : ∀ (b : Bool) (φ : Qubits (d + 1)),
        B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ = 1 := by
      intro b φ hp
      have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_projectFirstQubit, hp]
        norm_num
      nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ)]
    have hO_child : ∀ (O : ProductProjectorQuery m → ℝ) (φ : Qubits (d + 1)),
        (∀ t : ProductProjectorQuery (d + 1),
          O (overrideRange acc off (d + 1) t) = scale * stateOracle φ t) →
        ∀ (b : Bool) (t : ProductProjectorQuery d),
          O (overrideRange (Function.update acc idx (.ofBasis B b)) (off + 1) d t) =
            (scale / 2) * stateOracle (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ) t := by
      intro O φ hO b t
      rw [overrideRange_cons, hO, stateOracle_cons_ofBasis, stateOracle_real_smul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hacc' : ∀ (b : Bool) (j : Fin d),
        Function.update acc idx (.ofBasis B b) ⟨off + 1 + j.val, by omega⟩ = .id := by
      intro b j
      have hne : (⟨off + 1 + j.val, by omega⟩ : Fin m) ≠ idx := by
        intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
      rw [Function.update_of_ne hne]
      have h1 := hacc ⟨j.val + 1, by omega⟩
      have heq : (⟨off + (j.val + 1), by omega⟩ : Fin m) = ⟨off + 1 + j.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [← heq]
    have hL := ih (off + 1) (by omega) (Function.update acc idx (.ofBasis B false)) (hacc' false)
      (scale / 2) (by positivity) (hnorm false φ₀ (hB₀ false)) (hnorm false φ₁ (hB₁ false))
      (hO_child O₀ φ₀ hO₀ false) (hO_child O₁ φ₁ hO₁ false)
    have hR := ih (off + 1) (by omega) (Function.update acc idx (.ofBasis B true)) (hacc' true)
      (scale / 2) (by positivity) (hnorm true φ₀ (hB₀ true)) (hnorm true φ₁ (hB₁ true))
      (hO_child O₀ φ₀ hO₀ true) (hO_child O₁ φ₁ hO₁ true)
    have hnode : onlineDTBasisTwoAux O₀ O₁ (d + 1) off hoff acc scale =
        DTBasis.node B
          (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
            (Function.update acc idx (.ofBasis B false)) (scale / 2))
          (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
            (Function.update acc idx (.ofBasis B true)) (scale / 2)) := by
      simp only [onlineDTBasisTwoAux, idx, hr₀, hr₁, B]
    rw [hnode]
    constructor
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B true)) (scale / 2)
            else
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B false)) (scale / 2)).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₀)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.1 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.1 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B true)) (scale / 2)
            else
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B false)) (scale / 2)).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₁)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.2 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.2 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]

/-- **Lemma 2 (`lem:computational efficiency`, Section 2.4)**: Given product-projector oracle
access (`def:access model`) to two `m`-qubit pure states `|ψ⁰⟩` and `|ψ¹⟩`, the explicit online
protocol `onlineDTProtocolTwo m` uses `6 * m` oracle queries and `m` single-qubit measurements
and implements measurement in a DT basis `T` in which both `|ψ⁰⟩` and `|ψ¹⟩` are phase states. -/
theorem computational_efficiency_dtBasis (m : ℕ) {ψ₀ ψ₁ : Qubits m}
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) :
    (onlineDTProtocolTwo m).queryCount (stateOracle ψ₀) (stateOracle ψ₁) = 6 * m ∧
    (onlineDTProtocolTwo m).measCount (stateOracle ψ₀) (stateOracle ψ₁) = m ∧
    ∃ T : DTBasis m,
      IsPhaseState T.toOrthonormalBasis ψ₀ ∧
      IsPhaseState T.toOrthonormalBasis ψ₁ ∧
      (onlineDTProtocolTwo m).toPOVM (stateOracle ψ₀) (stateOracle ψ₁) = T.toPOVM := by
  refine ⟨onlineDTProtocolTwoAux_queryCount _ _ m 0 (by omega) _ _ _ _ (fun _ ↦ rfl),
    onlineDTProtocolTwoAux_measCount _ _ m 0 (by omega) _ _ _ _ (fun _ ↦ rfl), ?_⟩
  let T := onlineDTBasisTwoAux (stateOracle ψ₀) (stateOracle ψ₁) m 0 (by omega) (fun _ ↦ .id) 1
  have hId : ∀ t : ProductProjectorQuery m,
      overrideRange (fun _ ↦ .id) 0 m t = t := by
    intro t; funext i; simp [overrideRange]
  have hphase := onlineDTBasisTwoAux_isPhaseState (stateOracle ψ₀) (stateOracle ψ₁) m 0 (by omega)
    (fun _ ↦ .id) (fun _ ↦ rfl) 1 one_pos hψ₀ hψ₁
    (fun t ↦ by rw [hId, one_mul]) (fun t ↦ by rw [hId, one_mul])
  refine ⟨T, hphase.1, hphase.2, ?_⟩
  ext ℓ
  rw [TwoOracleSingleQubitProtocol.toPOVM_effect, DTBasis.toPOVM_effect]
  have heff := onlineDTProtocolTwoAux_effect (stateOracle ψ₀) (stateOracle ψ₁) m 0 (by omega)
    (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ .id) (fun _ ↦ rfl) 1 (fun _ ↦ false)
    (fun a ↦ .done a) (fun a {_} q a' ↦ by
      simp only [TwoOracleSingleQubitProtocol.evalOracles, SingleQubitAdaptive.effect_done]
      congr 1
      refine propext ⟨fun h ↦ ⟨fun i _ ↦ by simp [h],
          fun i hi ↦ (hi ⟨Nat.zero_le _, by omega⟩).elim⟩,
        fun ⟨h1, _⟩ ↦ funext fun i ↦ by simpa using h1 i ⟨Nat.zero_le _, by omega⟩⟩) ℓ
  rw [onlineDTProtocolTwo, heff]
  have hcond : ∀ i : Fin m, ¬(0 ≤ i.val ∧ i.val < 0 + m) → ℓ i = false := fun i hi ↦
    (hi ⟨Nat.zero_le _, by omega⟩).elim
  rw [ite_eq_left_iff.mpr (fun nh ↦ (nh hcond).elim)]
  have hℓ : (fun j : Fin m ↦ ℓ ⟨0 + j.val, by omega⟩) = ℓ := by
    funext j; congr 1; ext; simp
  rw [hℓ, hId, dtLeafQuery_toMatrix]

/-! ### Single-oracle suffix DT-basis subroutine for Algorithm 1 (`alg:main`) -/

theorem mem_range_succ_iff {n off d : ℕ} (hoff : off + (d + 1) ≤ n)
    {measured m' : Finset (Fin n)}
    (hm' : ∀ i : Fin n, i ∈ m' ↔
      i ∈ insert (⟨off, by omega⟩ : Fin n) measured ∨ (off + 1 ≤ i.val ∧ i.val < off + 1 + d))
    (i : Fin n) :
    i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + (d + 1)) := by
  rw [hm' i, Finset.mem_insert]
  constructor
  · rintro ((rfl | hm) | hr)
    · dsimp; exact Or.inr ⟨le_rfl, by omega⟩
    · exact Or.inl hm
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (hm | hr)
    · exact Or.inl (Or.inr hm)
    · by_cases h0 : i.val = off
      · exact Or.inl (Or.inl (by ext; exact h0))
      · exact Or.inr ⟨by omega, by omega⟩

theorem fresh_tail_step {n off d : ℕ} (hoff : off + (d + 1) ≤ n)
    {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin (d + 1), ⟨off + j.val, by omega⟩ ∉ measured) (j : Fin d) :
    (⟨off + 1 + j.val, by omega⟩ : Fin n) ∉ insert (⟨off, by omega⟩ : Fin n) measured := by
  rw [Finset.mem_insert, not_or]
  refine ⟨by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
  have hf := hfresh ⟨j.val + 1, by omega⟩
  have heq : (⟨off + (j.val + 1), by omega⟩ : Fin n) = ⟨off + 1 + j.val, by omega⟩ := by
    ext; dsimp; omega
  rwa [heq] at hf

/-- Single-oracle online DT-basis loop on `d` suffix qubits `[off, off + d)`, handling zero-scale
branches via the canonical `|0...0⟩` fallback Bloch vector `(0, 0, 1)`. -/
noncomputable def onlineDTLoop {n : ℕ} {α : Type} :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ n) →
    {measured : Finset (Fin n)} →
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured) →
    (q₀ q₁ acc : ProductProjectorQuery n) → (s₀ s₁ : ℝ) →
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m') →
    OracleSingleQubitProtocol n α measured
  | 0, off, _, _, _, _, _, acc, _, _, cont =>
    cont Fin.elim0 acc (fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨h1, h2⟩ ↦ by omega)⟩)
  | d + 1, off, hoff, measured, hfresh, q₀, q₁, acc, s₀, s₁, cont =>
    let idx : Fin n := ⟨off, by omega⟩
    let stepWith (r₀ r₁ : Fin 3 → ℝ) : OracleSingleQubitProtocol n α measured :=
      let B := balancedBasisFromBloch r₀ r₁
      .measure idx (hfresh ⟨0, Nat.zero_lt_succ d⟩) B fun b ↦
        onlineDTLoop d (off + 1) (by omega)
          (fresh_tail_step hoff hfresh)
          (Function.update q₀ idx (.ofBasis B b))
          (Function.update q₁ idx (.ofBasis B b))
          (Function.update acc idx (.ofBasis B b))
          (s₀ / 2) (s₁ / 2)
          (fun tail acc' {m'} hm' ↦
            cont (Fin.cons b tail) acc' (m' := m') (mem_range_succ_iff hoff hm'))
    let withR0 (r₀ : Fin 3 → ℝ) : OracleSingleQubitProtocol n α measured :=
      if s₁ = 0 then
        stepWith r₀ ![0, 0, 1]
      else
        .query (Function.update q₁ idx (.rankOne ketPlus norm_ketPlus)) fun p1Plus ↦
        .query (Function.update q₁ idx (.rankOne ketI norm_ketI)) fun p1I ↦
        .query (Function.update q₁ idx (.rankOne ketZero norm_ketZero)) fun p1Zero ↦
        stepWith r₀ (blochFromScaledQueries s₁ p1Plus p1I p1Zero)
    if s₀ = 0 then
      withR0 ![0, 0, 1]
    else
      .query (Function.update q₀ idx (.rankOne ketPlus norm_ketPlus)) fun p0Plus ↦
      .query (Function.update q₀ idx (.rankOne ketI norm_ketI)) fun p0I ↦
      .query (Function.update q₀ idx (.rankOne ketZero norm_ketZero)) fun p0Zero ↦
      withR0 (blochFromScaledQueries s₀ p0Plus p0I p0Zero)

/-- Deterministic DT basis traced by `onlineDTLoop` against a concrete single oracle `O`. -/
noncomputable def onlineDTBasis {n : ℕ} (O : ProductProjectorQuery n → ℝ) :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ n) →
    ProductProjectorQuery n → ProductProjectorQuery n → ℝ → ℝ → DTBasis d
  | 0, _, _, _, _, _, _ => .leaf
  | d + 1, off, hoff, q₀, q₁, s₀, s₁ =>
    let idx : Fin n := ⟨off, by omega⟩
    let r₀ := if s₀ = 0 then ![0, 0, 1] else blochFromScaledQueries s₀
      (O (Function.update q₀ idx (.rankOne ketPlus norm_ketPlus)))
      (O (Function.update q₀ idx (.rankOne ketI norm_ketI)))
      (O (Function.update q₀ idx (.rankOne ketZero norm_ketZero)))
    let r₁ := if s₁ = 0 then ![0, 0, 1] else blochFromScaledQueries s₁
      (O (Function.update q₁ idx (.rankOne ketPlus norm_ketPlus)))
      (O (Function.update q₁ idx (.rankOne ketI norm_ketI)))
      (O (Function.update q₁ idx (.rankOne ketZero norm_ketZero)))
    let B := balancedBasisFromBloch r₀ r₁
    .node B
      (onlineDTBasis O d (off + 1) (by omega)
        (Function.update q₀ idx (.ofBasis B false))
        (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2))
      (onlineDTBasis O d (off + 1) (by omega)
        (Function.update q₀ idx (.ofBasis B true))
        (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2))

/-- Single-step Bloch vector queried by `onlineDTLoop` at coordinate `idx`. -/
private noncomputable def onlineDTStepBloch {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (q : ProductProjectorQuery n) (idx : Fin n) (s : ℝ) : Fin 3 → ℝ :=
  if s = 0 then ![0, 0, 1]
  else blochFromScaledQueries s
    (O (Function.update q idx (.rankOne ketPlus norm_ketPlus)))
    (O (Function.update q idx (.rankOne ketI norm_ketI)))
    (O (Function.update q idx (.rankOne ketZero norm_ketZero)))

/-- Single-step balanced single-qubit basis chosen by `onlineDTLoop` at coordinate `idx`. -/
private noncomputable def onlineDTStepBasis {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (q₀ q₁ : ProductProjectorQuery n) (idx : Fin n) (s₀ s₁ : ℝ) : SingleQubitBasis :=
  balancedBasisFromBloch (onlineDTStepBloch O q₀ idx s₀) (onlineDTStepBloch O q₁ idx s₁)

/-- Tail continuation used by `onlineDTLoop` after observing bit `b` at coordinate `off`. -/
private abbrev onlineDTStepCont {n d off : ℕ} {α : Type} {measured : Finset (Fin n)}
    (hoff : off + (d + 1) ≤ n)
    (cont : (Fin (d + 1) → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + (d + 1))) →
      OracleSingleQubitProtocol n α m')
    (b : Bool) :
    (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔
        i ∈ insert ⟨off, by omega⟩ measured ∨ (off + 1 ≤ i.val ∧ i.val < off + 1 + d)) →
      OracleSingleQubitProtocol n α m' :=
  fun tail acc' {_} hm' ↦ cont (Fin.cons b tail) acc' (mem_range_succ_iff hoff hm')

/-- Query-count bound for `onlineDTLoop`: at most `6 * d + Q`. -/
theorem onlineDTLoop_queryCount_le {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m')
    {Q : ℕ}
    (hcont : ∀ ℓ acc' {m'} hm', (cont ℓ acc' (m' := m') hm').queryCount O ≤ Q) :
    (onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont).queryCount O ≤ 6 * d + Q := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simpa only [onlineDTLoop, Nat.mul_zero, zero_add] using hcont Fin.elim0 acc _
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    let B := onlineDTStepBasis O q₀ q₁ idx s₀ s₁
    have hbranch (b : Bool) := ih (off + 1) (by omega) (fresh_tail_step hoff hfresh)
      (Function.update q₀ idx (.ofBasis B b)) (Function.update q₁ idx (.ofBasis B b))
      (Function.update acc idx (.ofBasis B b)) (s₀ / 2) (s₁ / 2)
      (onlineDTStepCont hoff cont b) (fun _ _ {_} _ ↦ hcont _ _ _)
    have hL := hbranch false
    have hR := hbranch true
    unfold onlineDTStepCont at hL hR
    unfold onlineDTLoop
    dsimp only
    by_cases h0 : s₀ = 0 <;> by_cases h1 : s₁ = 0 <;>
      simp only [h0, h1, ↓reduceIte, OracleSingleQubitProtocol.queryCount_query,
        OracleSingleQubitProtocol.queryCount_measure] <;>
      simp only [h0, h1, ↓reduceIte, B, onlineDTStepBasis, onlineDTStepBloch, idx] at hL hR <;>
      omega

/-- Measurement-count equality for `onlineDTLoop`: exactly `d + M`. -/
theorem onlineDTLoop_measCount_eq {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m')
    {M : ℕ}
    (hcont : ∀ ℓ acc' {m'} hm', (cont ℓ acc' (m' := m') hm').measCount O = M) :
    (onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont).measCount O = d + M := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simpa only [onlineDTLoop, zero_add] using hcont Fin.elim0 acc _
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    let B := onlineDTStepBasis O q₀ q₁ idx s₀ s₁
    have hL := ih (off + 1) (by omega) (fresh_tail_step hoff hfresh)
      (Function.update q₀ idx (.ofBasis B false)) (Function.update q₁ idx (.ofBasis B false))
      (Function.update acc idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2)
      (onlineDTStepCont hoff cont false) (fun _ _ {_} _ ↦ hcont _ _ _)
    have hR := ih (off + 1) (by omega) (fresh_tail_step hoff hfresh)
      (Function.update q₀ idx (.ofBasis B true)) (Function.update q₁ idx (.ofBasis B true))
      (Function.update acc idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)
      (onlineDTStepCont hoff cont true) (fun _ _ {_} _ ↦ hcont _ _ _)
    unfold onlineDTStepCont at hL hR
    unfold onlineDTLoop
    dsimp only
    by_cases h0 : s₀ = 0 <;> by_cases h1 : s₁ = 0 <;>
      simp only [h0, h1, ↓reduceIte, OracleSingleQubitProtocol.measCount_query,
        OracleSingleQubitProtocol.measCount_measure] <;>
      simp only [h0, h1, ↓reduceIte, B, onlineDTStepBasis, onlineDTStepBloch, idx] at hL hR <;>
      omega

/-- Effect-sum expansion of `onlineDTLoop` over all leaves `ℓ : Fin d → Bool` of
`onlineDTBasis O d off hoff q₀ q₁ s₀ s₁`. -/
theorem onlineDTLoop_effect {n : ℕ} {α : Type} [DecidableEq α]
    (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m')
    (f : (Fin d → Bool) → ProductProjectorQuery n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : α)
    (hcont : ∀ ℓ acc' {m'} hm',
      ((cont ℓ acc' (m' := m') hm').evalOracle O).effect acc' a = f ℓ acc') :
    ((onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont).evalOracle O).effect acc a =
      ∑ ℓ : Fin d → Bool,
        f ℓ (overrideRange acc off d
          ((onlineDTBasis O d off hoff q₀ q₁ s₀ s₁).dtLeafQuery ℓ)) := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simp only [onlineDTLoop]
    rw [hcont Fin.elim0 acc _, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    congr 1
    funext i
    simp [overrideRange]
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    let B := onlineDTStepBasis O q₀ q₁ idx s₀ s₁
    have heval :
        ((onlineDTLoop (d + 1) off hoff hfresh q₀ q₁ acc s₀ s₁ cont).evalOracle O).effect acc a =
        ((onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
            (Function.update q₀ idx (.ofBasis B false))
            (Function.update q₁ idx (.ofBasis B false))
            (Function.update acc idx (.ofBasis B false))
            (s₀ / 2) (s₁ / 2)
            (onlineDTStepCont hoff cont false)).evalOracle O).effect
            (Function.update acc idx (.ofBasis B false)) a +
        ((onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
            (Function.update q₀ idx (.ofBasis B true))
            (Function.update q₁ idx (.ofBasis B true))
            (Function.update acc idx (.ofBasis B true))
            (s₀ / 2) (s₁ / 2)
            (onlineDTStepCont hoff cont true)).evalOracle O).effect
            (Function.update acc idx (.ofBasis B true)) a := by
      conv_lhs => unfold onlineDTLoop
      dsimp only
      by_cases h0 : s₀ = 0 <;> by_cases h1 : s₁ = 0 <;>
        simp only [h0, h1, ↓reduceIte, B, onlineDTStepBasis, onlineDTStepBloch, idx,
          OracleSingleQubitProtocol.evalOracle_query,
          OracleSingleQubitProtocol.evalOracle_measure, SingleQubitAdaptive.effect_measure]
    rw [heval]
    rw [ih (off + 1) (by omega) (fresh_tail_step hoff hfresh) _ _ _ (s₀ / 2) (s₁ / 2) _
          (fun tail q ↦ f (Fin.cons false tail) q) (fun _ _ {_} _ ↦ hcont _ _ _),
        ih (off + 1) (by omega) (fresh_tail_step hoff hfresh) _ _ _ (s₀ / 2) (s₁ / 2) _
          (fun tail q ↦ f (Fin.cons true tail) q) (fun _ _ {_} _ ↦ hcont _ _ _)]
    let heq : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun ℓ ↦ (ℓ 0, Fin.tail ℓ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun ℓ ↦ Fin.cons_self_tail ℓ
        right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun tail _ ↦ ?_
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk, onlineDTBasis, DTBasis.dtLeafQuery, Fin.cons_zero,
        Fin.tail_cons, B, onlineDTStepBasis, onlineDTStepBloch, idx]
      rfl
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk, onlineDTBasis, DTBasis.dtLeafQuery, Fin.cons_zero,
        Fin.tail_cons, B, onlineDTStepBasis, onlineDTStepBloch, idx]
      rfl

/-- Invariant relating a branch `(q, s)` of `onlineDTLoop` to a normalized `d`-qubit state `φ`:
either `s = 0` and `φ` is `|0...0⟩` up to global phase, or `0 < s` and `O` on `overrideRange q`
equals `s * stateOracle φ`. -/
def BranchMatchesState {n d : ℕ} (O : ProductProjectorQuery n → ℝ)
    (off : ℕ) (q : ProductProjectorQuery n) (s : ℝ) (φ : Qubits d) : Prop :=
  (s = 0 ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧ φ = ω • ket (fun _ ↦ false)) ∨
  (0 < s ∧ ∀ t : ProductProjectorQuery d, O (overrideRange q off d t) = s * stateOracle φ t)

/-- Construct `BranchMatchesState` on a zero-probability fallback branch. -/
theorem BranchMatchesState.of_zero {n d : ℕ} {O : ProductProjectorQuery n → ℝ}
    {off : ℕ} {q : ProductProjectorQuery n} {φ : Qubits d}
    (hφ : φ = ket (fun _ ↦ false)) :
    BranchMatchesState O off q 0 φ :=
  Or.inl ⟨rfl, 1, by simp, by rw [one_smul, hφ]⟩

/-- Construct `BranchMatchesState` on a positive-probability branch. -/
theorem BranchMatchesState.of_pos {n d : ℕ} {O : ProductProjectorQuery n → ℝ}
    {off : ℕ} {q : ProductProjectorQuery n} {s : ℝ} {φ : Qubits d}
    (hs : 0 < s)
    (hO : ∀ t : ProductProjectorQuery d, O (overrideRange q off d t) = s * stateOracle φ t) :
    BranchMatchesState O off q s φ :=
  Or.inr ⟨hs, hO⟩

/-- Phase-state correctness of `onlineDTBasis` (handling both positive-scale and zero-scale
fallback branches uniformly). -/
theorem onlineDTBasis_isPhaseState {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n)
    (q₀ q₁ : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (hq₀ : ∀ j : Fin d, q₀ ⟨off + j.val, by omega⟩ = .id)
    (hq₁ : ∀ j : Fin d, q₁ ⟨off + j.val, by omega⟩ = .id)
    {φ₀ φ₁ : Qubits d} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (hM₀ : BranchMatchesState O off q₀ s₀ φ₀)
    (hM₁ : BranchMatchesState O off q₁ s₁ φ₁) :
    IsPhaseState (onlineDTBasis O d off hoff q₀ q₁ s₀ s₁).toOrthonormalBasis φ₀ ∧
    IsPhaseState (onlineDTBasis O d off hoff q₀ q₁ s₀ s₁).toOrthonormalBasis φ₁ := by
  induction d generalizing off q₀ q₁ s₀ s₁ with
  | zero =>
    constructor <;> rw [isPhaseState_iff] <;> intro ℓ
    · simp only [onlineDTBasis, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₀
    · simp only [onlineDTBasis, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₁
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    have hketZero_red : ∀ (ω : ℂ), ‖ω‖ = 1 →
        reducedFirstQubit (ω • (ket (fun _ : Fin (d + 1) ↦ false) : Qubits (d + 1))) =
          pureState ketZero := by
      intro ω hω
      ext a b
      rw [reducedFirstQubit_apply, pureState_apply, Finset.sum_eq_single (fun _ ↦ false)]
      · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, ketZero_ofLp]
        have hcon : Fin.cons false (fun _ : Fin d ↦ false) = fun _ : Fin (d + 1) ↦ false := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        have hne1 : Fin.cons true (fun _ : Fin d ↦ false) ≠ fun _ : Fin (d + 1) ↦ false := by
          intro h; exact Bool.noConfusion (congr_fun h 0)
        cases a <;> cases b <;>
          simp only [hcon, hne1, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_mul, star_zero]
        simp only [mul_one, star_one, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
      · intro y _ hy
        have hne : ∀ c : Bool, Fin.cons c y ≠ fun _ : Fin (d + 1) ↦ false := by
          intro c h; apply hy; funext j
          simpa using congr_fun h j.succ
        simp [ket_apply, hne a, hne b]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hbloch : ∀ (q : ProductProjectorQuery n) (s : ℝ) (φ : Qubits (d + 1)),
        (∀ j : Fin (d + 1), q ⟨off + j.val, by omega⟩ = .id) →
        ‖φ‖ = 1 →
        BranchMatchesState O off q s φ →
        (if s = 0 then ![0, 0, 1] else blochFromScaledQueries s
          (O (Function.update q idx (.rankOne ketPlus norm_ketPlus)))
          (O (Function.update q idx (.rankOne ketI norm_ketI)))
          (O (Function.update q idx (.rankOne ketZero norm_ketZero)))) =
        blochVec (reducedFirstQubit φ) := by
      intro q s φ hq hφ hM
      rcases hM with ⟨rfl, ω, hω, rfl⟩ | ⟨hs, hO⟩
      · simp only [↓reduceIte, hketZero_red ω hω, blochVec_ketZero]
      · simp only [hs.ne', ↓reduceIte]
        have hstep : ∀ (u : Qubit) (hu : ‖u‖ = 1),
            O (Function.update q idx (.rankOne u hu)) / s =
              pureStateFidelity u (reducedFirstQubit φ) := by
          intro u hu
          rw [update_eq_overrideRange_head q off d hoff hq, hO, stateOracle_head_rankOne,
            mul_div_cancel_left₀ _ hs.ne']
        unfold blochFromScaledQueries
        simp only [hs.ne', ↓reduceIte, hstep]
        have hd := isDensityMatrix_reducedFirstQubit hφ
        exact (blochVec_eq_tomography hd.posSemidef.isHermitian hd.trace_eq_one).symm
    have hr₀ := hbloch q₀ s₀ φ₀ hq₀ hφ₀ hM₀
    have hr₁ := hbloch q₁ s₁ φ₁ hq₁ hφ₁ hM₁
    let B := balancedBasisFromBloch (blochVec (reducedFirstQubit φ₀))
      (blochVec (reducedFirstQubit φ₁))
    have hB₀ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₀) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_left (isDensityMatrix_reducedFirstQubit hφ₀) b
    have hB₁ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₁) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_right (isDensityMatrix_reducedFirstQubit hφ₁) b
    have hnorm : ∀ (b : Bool) (φ : Qubits (d + 1)),
        B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ = 1 := by
      intro b φ hp
      have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_projectFirstQubit, hp]
        norm_num
      nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ)]
    have hM_child : ∀ (q : ProductProjectorQuery n) (s : ℝ) (φ : Qubits (d + 1)),
        BranchMatchesState O off q s φ →
        ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        BranchMatchesState O (off + 1)
          (Function.update q idx (.ofBasis B b)) (s / 2)
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ) := by
      intro q s φ hM b hp
      rcases hM with ⟨rfl, ω, hω, rfl⟩ | ⟨hs, hO⟩
      · left
        refine ⟨by norm_num, ((Real.sqrt 2 : ℝ) : ℂ) * star ((B.vec b).ofLp false) * ω, ?_, ?_⟩
        · have hprob : ‖(B.vec b).ofLp false‖ ^ 2 = 2⁻¹ := by
            rw [hketZero_red ω hω, POVM.densityProb, SingleQubitBasis.toPOVM_effect,
              ← pureStateFidelity_eq_trace_mul, pureStateFidelity_pureState,
              PiLp.inner_apply, Fintype.sum_bool] at hp
            simpa [RCLike.inner_apply, ketZero_ofLp] using hp
          have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) * star ((B.vec b).ofLp false) * ω‖ ^ 2 = 1 := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _), norm_star, hω, mul_one, mul_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hprob]
            norm_num
          nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) * star ((B.vec b).ofLp false) * ω)]
        · ext y
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, projectFirstQubit_ofLp,
            ket_apply]
          have hne1 : Fin.cons true y ≠ fun _ : Fin (d + 1) ↦ false := by
            intro h; exact Bool.noConfusion (congr_fun h 0)
          have hiff : (Fin.cons false y = fun _ : Fin (d + 1) ↦ false) ↔
              (y = fun _ : Fin d ↦ false) := by
            constructor
            · intro h; funext j; simpa using congr_fun h j.succ
            · intro h; subst h; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          simp only [hne1, ↓reduceIte, mul_zero, add_zero]
          split_ifs with h1 h2 h2
          · ring
          · exact (h2 (hiff.mp h1)).elim
          · exact (h1 (hiff.mpr h2)).elim
          · ring
      · right
        refine ⟨by positivity, fun t ↦ ?_⟩
        rw [overrideRange_cons, hO, stateOracle_cons_ofBasis, stateOracle_real_smul,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    have hq_child : ∀ (q : ProductProjectorQuery n),
        (∀ j : Fin (d + 1), q ⟨off + j.val, by omega⟩ = .id) →
        ∀ (b : Bool) (j : Fin d),
          Function.update q idx (.ofBasis B b) ⟨off + 1 + j.val, by omega⟩ = .id := by
      intro q hq b j
      have hne : (⟨off + 1 + j.val, by omega⟩ : Fin n) ≠ idx := by
        intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
      rw [Function.update_of_ne hne]
      have h1 := hq ⟨j.val + 1, by omega⟩
      have heq : (⟨off + (j.val + 1), by omega⟩ : Fin n) = ⟨off + 1 + j.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [← heq]
    have hL := ih (off + 1) (by omega)
      (Function.update q₀ idx (.ofBasis B false)) (Function.update q₁ idx (.ofBasis B false))
      (s₀ / 2) (s₁ / 2) (hq_child q₀ hq₀ false) (hq_child q₁ hq₁ false)
      (hnorm false φ₀ (hB₀ false)) (hnorm false φ₁ (hB₁ false))
      (hM_child q₀ s₀ φ₀ hM₀ false (hB₀ false)) (hM_child q₁ s₁ φ₁ hM₁ false (hB₁ false))
    have hR := ih (off + 1) (by omega)
      (Function.update q₀ idx (.ofBasis B true)) (Function.update q₁ idx (.ofBasis B true))
      (s₀ / 2) (s₁ / 2) (hq_child q₀ hq₀ true) (hq_child q₁ hq₁ true)
      (hnorm true φ₀ (hB₀ true)) (hnorm true φ₁ (hB₁ true))
      (hM_child q₀ s₀ φ₀ hM₀ true (hB₀ true)) (hM_child q₁ s₁ φ₁ hM₁ true (hB₁ true))
    have hnode : onlineDTBasis O (d + 1) off hoff q₀ q₁ s₀ s₁ =
        DTBasis.node B
          (onlineDTBasis O d (off + 1) (by omega)
            (Function.update q₀ idx (.ofBasis B false))
            (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2))
          (onlineDTBasis O d (off + 1) (by omega)
            (Function.update q₀ idx (.ofBasis B true))
            (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)) := by
      simp only [onlineDTBasis, idx, hr₀, hr₁, B]
    rw [hnode]
    constructor
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B true))
                (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)
            else
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B false))
                (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2)).leafVec
            (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₀)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.1 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.1 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B true))
                (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)
            else
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B false))
                (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2)).leafVec
            (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₁)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.2 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.2 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]

end Papers.arxiv_2506_11355
end

-- === Certify ===


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


/-!
# Certification Algorithm, Proposition 1, Theorem 2, and Theorem 1 (`arXiv:2506.11355`)

Formalizes Section 2.2 (Proposition 1 telescoping identity and Algorithm 1 `alg:main`) together
with the single-copy certification guarantee **Theorem 2 (`thm:main`)** and the repeated
high-probability certification guarantee **Theorem 1 (`thm:main with repetitions`)**.

## Main definitions

* `fidelityPotential`: potential `Φ^k = 𝔼_{x ∈ {0,1}^k}[|⟨hyp^x | lab^x⟩|²]`.
* `certifyBranch`: single-branch oracle single-qubit protocol implementing Algorithm 1 for a fixed
  pivot index `k : Fin n` using `n` single-qubit measurements and at most `6n` oracle queries.
* `certifySingleCopyPOVM`: uniform mixture over `k : Fin n` of `certifyBranch n k`.
* `certifyCopies`, `certifyMultiCopy`: i.i.d. multi-copy repetition wrapper thresholding the
  empirical rejection count at `(3 / 4) * T * (ε / n)`.

## Main results

* `expected_fidelityGap_eq` (Proposition 1, Section 2.2):
  `𝔼_{k, x}[Δ(|lab^x⟩ : |hyp^x⟩)] = (1 - |⟨hyp|lab⟩|²) / n`.
* `certifyBranch_measCount`, `certifyBranch_queryCount_le`, `certifyBranch_stepCount_le`:
  exact `n` single-qubit measurements, at most `6n` oracle queries, and at most `7n` total steps.
* `certify_single_copy` (`thm:main`): single-copy certification for every pure `|hyp⟩` and every
  mixed state `ρ` with `Pr[Accept] ≥ ⟨hyp|ρ|hyp⟩` and `Pr[Reject] ≥ (1 - ⟨hyp|ρ|hyp⟩) / n`.
* `certify_with_repetitions` (`thm:main with repetitions`): `T ≤ 35 n ε⁻¹ ln(1/δ)` copies,
  `O(n)` steps per copy, accepting `≥ 1 - δ` if `⟨hyp|ρ|hyp⟩ ≥ 1 - ε/(2n)` and rejecting
  `≥ 1 - δ` if `⟨hyp|ρ|hyp⟩ ≤ 1 - ε`.
-/

section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Prefix-slice algebra and Proposition 1 (Section 2.2) -/

/-- Canonical index cast `Fin (n - k) ≃ Fin ((n - (k + 1)) + 1)` for `k < n`. -/
abbrev tailEquiv {n k : ℕ} (hk : k < n) : Fin (n - k) ≃ Fin ((n - (k + 1)) + 1) :=
  finCongr (by omega)

/-- Equivalence splitting `Fin n → Bool` into a `k`-bit prefix and an `(n - k)`-bit suffix. -/
private def splitPrefixEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) where
  toFun z := (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨k + j.val, by omega⟩)
  invFun p := fun i ↦ if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
  left_inv z := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [i.isLt]
    · have hj : ¬(k + j.val < k) := by omega
      dsimp only
      simp only [hj, ↓reduceDIte]
      exact congrArg p.2 (by ext; dsimp; omega)

/-- Sum of squared norms of all `k`-qubit computational-basis prefix slices equals `‖ψ‖²`. -/
theorem sum_norm_sq_slicePrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) :
    ∑ x : Fin k → Bool, ‖slicePrefix hk ψ x‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, slicePrefix_ofLp]
  have h := Equiv.sum_comp (splitPrefixEquiv hk).symm (fun z ↦ ‖ψ.ofLp z‖ ^ 2)
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Slicing the first qubit of `slicePrefix hk ψ x` yields `slicePrefix` on `Fin.snoc x b`. -/
theorem sliceFirstQubit_reIndex_slicePrefix {n k : ℕ} (hk : k < n) (ψ : Qubits n)
    (x : Fin k → Bool) (b : Bool) :
    sliceFirstQubit (reIndexQubits (tailEquiv hk) (slicePrefix hk.le ψ x)) b =
      slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) := by
  ext y
  rw [sliceFirstQubit_ofLp, reIndexQubits_ofLp, slicePrefix_ofLp, slicePrefix_ofLp]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  by_cases h1 : i.val < k
  · have h2 : i.val < k + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hcast : (⟨i.val, h2⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.val, h1⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h0 : i.val = k
    · have h2 : i.val < k + 1 := by omega
      simp only [h1, h2, ↓reduceDIte, Function.comp_apply, tailEquiv, finCongr_apply]
      have hidx : (Fin.cast (by omega : n - k = (n - (k + 1)) + 1) ⟨i.val - k, by omega⟩) = 0 := by
        ext; dsimp; omega
      rw [hidx, Fin.cons_zero]
      have hlast : (⟨i.val, h2⟩ : Fin (k + 1)) = Fin.last k := by ext; dsimp; exact h0
      rw [hlast, Fin.snoc_last]
    · have h2 : ¬(i.val < k + 1) := by omega
      simp only [h1, h2, ↓reduceDIte, Function.comp_apply, tailEquiv, finCongr_apply]
      have hidx : (Fin.cast (by omega : n - k = (n - (k + 1)) + 1) ⟨i.val - k, by omega⟩) =
          Fin.succ ⟨i.val - (k + 1), by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, Fin.cons_succ]

/-- Conditioning the first qubit of `condPrefix hk ψ x` agrees unconditionally with
`condPrefix (k + 1) ψ (Fin.snoc x b)`, including on zero-probability branches. -/
theorem condFirstQubit_reIndex_condPrefix {n k : ℕ} (hk : k < n) (ψ : Qubits n)
    (x : Fin k → Bool) (b : Bool) :
    condFirstQubit (reIndexQubits (tailEquiv hk) (condPrefix hk.le ψ x)) b =
      condPrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) := by
  have hreKet : reIndexQubits (tailEquiv hk) (ket (fun _ : Fin (n - k) ↦ false)) =
      ket (fun _ ↦ false) := by
    ext y
    rw [reIndexQubits_ofLp, ket_apply, ket_apply]
    have hiff : (y ∘ tailEquiv hk = fun _ ↦ false) ↔ (y = fun _ ↦ false) := by
      constructor
      · intro h; funext j
        have := congr_fun h ((tailEquiv hk).symm j)
        simpa using this
      · intro h; subst h; rfl
    rw [if_congr hiff rfl rfl]
  by_cases hx : ‖slicePrefix hk.le ψ x‖ = 0
  · have hzero : slicePrefix hk.le ψ x = 0 := norm_eq_zero.mp hx
    have hsnoc : slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) = 0 := by
      rw [← sliceFirstQubit_reIndex_slicePrefix hk ψ x b, hzero, map_zero]
      ext y; simp [sliceFirstQubit_ofLp]
    rw [condPrefix_eq_ketZero_of_eq_zero hk.le ψ x hx, hreKet,
      condPrefix_eq_ketZero_of_eq_zero _ ψ _ (by rw [hsnoc, norm_zero])]
    cases b
    · have hsl : sliceFirstQubit (ket (fun _ : Fin ((n - (k + 1)) + 1) ↦ false)) false =
          ket (fun _ ↦ false) := by
        ext y
        rw [sliceFirstQubit_ofLp, ket_apply, ket_apply]
        have hiff : (Fin.cons false y = fun _ : Fin ((n - (k + 1)) + 1) ↦ false) ↔
            (y = fun _ ↦ false) := by
          constructor
          · intro h; funext j; simpa using congr_fun h j.succ
          · intro h; subst h; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [if_congr hiff rfl rfl]
      rw [condFirstQubit_eq_smul_of_ne_zero _ false (by rw [hsl, norm_ket]; norm_num),
        hsl, norm_ket]
      simp
    · have hsl : sliceFirstQubit (ket (fun _ : Fin ((n - (k + 1)) + 1) ↦ false)) true = 0 := by
        ext y
        rw [sliceFirstQubit_ofLp, ket_apply]
        have hne : Fin.cons true y ≠ fun _ : Fin ((n - (k + 1)) + 1) ↦ false := by
          intro h; exact Bool.noConfusion (congr_fun h 0)
        simp [hne]
      exact condFirstQubit_eq_ketZero_of_eq_zero _ true (by rw [hsl, norm_zero])
  · rw [condPrefix_eq_smul_of_ne_zero hk.le ψ x hx]
    have hsc : sliceFirstQubit
        (reIndexQubits (tailEquiv hk)
          (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b =
        ((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) •
          slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) := by
      rw [map_smul, ← sliceFirstQubit_reIndex_slicePrefix hk ψ x b]
      ext y; simp [sliceFirstQubit_ofLp]
    by_cases hb : ‖slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b)‖ = 0
    · have hnorm0 : ‖sliceFirstQubit
          (reIndexQubits (tailEquiv hk)
            (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b‖ = 0 := by
        rw [hsc, norm_smul, hb, mul_zero]
      rw [condPrefix_eq_ketZero_of_eq_zero _ ψ _ hb]
      exact condFirstQubit_eq_ketZero_of_eq_zero _ b hnorm0
    · have hpos : 0 < ‖slicePrefix hk.le ψ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      have hnorm : ‖sliceFirstQubit
          (reIndexQubits (tailEquiv hk)
            (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b‖ =
          ‖slicePrefix hk.le ψ x‖⁻¹ * ‖slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b)‖ := by
        rw [hsc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hne : ‖sliceFirstQubit
          (reIndexQubits (tailEquiv hk)
            (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b‖ ≠ 0 := by
        rw [hnorm]; positivity
      rw [condFirstQubit_eq_smul_of_ne_zero _ b hne, condPrefix_eq_smul_of_ne_zero _ ψ _ hb,
        hnorm, hsc, smul_smul, ← Complex.ofReal_mul]
      congr 2
      field_simp [hx, hb]

/-- Expected conditional fidelity potential `Φ^k = 𝔼_{x ∈ {0,1}^k}[|⟨hyp^x | lab^x⟩|²]`
(Proposition 1 proof, Section 2.2). -/
noncomputable def fidelityPotential {n : ℕ} (hyp lab : Qubits n) (k : ℕ) (hk : k ≤ n) : ℝ :=
  ∑ x : Fin k → Bool,
    ‖slicePrefix hk lab x‖ ^ 2 * ‖inner ℂ (condPrefix hk hyp x) (condPrefix hk lab x)‖ ^ 2

/-- Base value `Φ^0 = |⟨hyp | lab⟩|²`. -/
theorem fidelityPotential_zero {n : ℕ} {hyp lab : Qubits n} (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) :
    fidelityPotential hyp lab 0 (Nat.zero_le n) = ‖inner ℂ hyp lab‖ ^ 2 := by
  unfold fidelityPotential
  rw [Finset.sum_eq_single Fin.elim0
    (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [slicePrefix_zero, condPrefix_zero hhyp, condPrefix_zero hlab, hlab, one_pow, one_mul]

/-- Terminal value `Φ^n = 1` for every normalized `lab`. -/
theorem fidelityPotential_self {n : ℕ} (hyp : Qubits n) {lab : Qubits n} (hlab : ‖lab‖ = 1) :
    fidelityPotential hyp lab n le_rfl = 1 := by
  unfold fidelityPotential
  have h1 : ∀ x : Fin n → Bool,
      ‖inner ℂ (condPrefix le_rfl hyp x) (condPrefix le_rfl lab x)‖ ^ 2 = 1 :=
    fun x ↦ inner_norm_sq_eq_one_of_zero_qubits (Nat.sub_self n)
      (norm_condPrefix _ _ _) (norm_condPrefix _ _ _)
  simp_rw [h1, mul_one]
  rw [sum_norm_sq_slicePrefix le_rfl lab, hlab, one_pow]

/-- One-step potential increment `Φ^{k + 1} - Φ^k` equals the `k`-prefix expected fidelity gap. -/
theorem fidelityPotential_succ_sub {n k : ℕ} (hk : k < n) (hyp lab : Qubits n) :
    fidelityPotential hyp lab (k + 1) (by omega) - fidelityPotential hyp lab k hk.le =
      ∑ x : Fin k → Bool,
        ‖slicePrefix hk.le lab x‖ ^ 2 *
          fidelityGap
            (reIndexQubits (tailEquiv hk) (condPrefix hk.le lab x))
            (reIndexQubits (tailEquiv hk) (condPrefix hk.le hyp x)) := by
  let heq : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
    { toFun := fun z ↦ (Fin.init z, z (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun z ↦ Fin.snoc_init_self z
      right_inv := fun ⟨x, b⟩ ↦ Prod.ext (by simp) (by simp) }
  have hsucc : fidelityPotential hyp lab (k + 1) (by omega) =
      ∑ x : Fin k → Bool,
        (‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x false)‖ ^ 2 *
            ‖inner ℂ (condPrefix (by omega : k + 1 ≤ n) hyp (Fin.snoc x false))
              (condPrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x false))‖ ^ 2 +
         ‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x true)‖ ^ 2 *
            ‖inner ℂ (condPrefix (by omega : k + 1 ≤ n) hyp (Fin.snoc x true))
              (condPrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x true))‖ ^ 2) := by
    unfold fidelityPotential
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  rw [hsucc, fidelityPotential, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fidelityGap_eq]
  rw [condFirstQubit_reIndex_condPrefix hk hyp x false,
    condFirstQubit_reIndex_condPrefix hk hyp x true,
    condFirstQubit_reIndex_condPrefix hk lab x false,
    condFirstQubit_reIndex_condPrefix hk lab x true,
    (reIndexQubits (tailEquiv hk)).inner_map_map]
  by_cases hx : ‖slicePrefix hk.le lab x‖ = 0
  · have hzero : slicePrefix hk.le lab x = 0 := norm_eq_zero.mp hx
    have hsnoc : ∀ b : Bool, ‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x b)‖ = 0 := by
      intro b
      rw [← sliceFirstQubit_reIndex_slicePrefix hk lab x b, hzero, map_zero]
      have hz : sliceFirstQubit (0 : Qubits ((n - (k + 1)) + 1)) b = 0 := by
        ext y; simp [sliceFirstQubit_ofLp]
      rw [hz, norm_zero]
    simp [hx, hsnoc false, hsnoc true]
  · have hmul : ∀ b : Bool,
        ‖slicePrefix hk.le lab x‖ ^ 2 *
          ‖sliceFirstQubit (reIndexQubits (tailEquiv hk) (condPrefix hk.le lab x)) b‖ ^ 2 =
        ‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x b)‖ ^ 2 := by
      intro b
      have hsc : ((‖slicePrefix hk.le lab x‖ : ℝ) : ℂ) •
          sliceFirstQubit (reIndexQubits (tailEquiv hk) (condPrefix hk.le lab x)) b =
          slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x b) := by
        rw [← sliceFirstQubit_reIndex_slicePrefix hk lab x b]
        conv_rhs => rw [← smul_condPrefix hk.le lab x]
        rw [map_smul]
        ext y; simp [sliceFirstQubit_ofLp]
      have hnorm := congr_arg (fun v : Qubits (n - (k + 1)) ↦ ‖v‖ ^ 2) hsc
      simpa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        mul_pow] using hnorm
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, hmul false, hmul true]

/-- Monotonicity of `fidelityPotential` (`Φ^k ≥ |⟨hyp|lab⟩|²`) via Remark 2 (`rem:nonneg`). -/
theorem fidelityPotential_ge_fidelity {n : ℕ} {hyp lab : Qubits n}
    (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) (k : ℕ) (hk : k ≤ n) :
    ‖inner ℂ hyp lab‖ ^ 2 ≤ fidelityPotential hyp lab k hk := by
  induction k with
  | zero => rw [fidelityPotential_zero hhyp hlab]
  | succ k ih =>
    have hk' : k < n := by omega
    have hstep := fidelityPotential_succ_sub hk' hyp lab
    have hnn : 0 ≤ ∑ x : Fin k → Bool,
        ‖slicePrefix hk'.le lab x‖ ^ 2 *
          fidelityGap
            (reIndexQubits (tailEquiv hk') (condPrefix hk'.le lab x))
            (reIndexQubits (tailEquiv hk') (condPrefix hk'.le hyp x)) := by
      refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) ?_
      exact fidelityGap_nonneg
        (by rw [(reIndexQubits (tailEquiv hk')).norm_map, norm_condPrefix])
    have hprev := ih hk'.le
    linarith

/-- **Proposition 1 (Section 2.2)**: Averaging the fidelity gap over a uniformly random pivot
`k ∈ [n]` and computational-basis prefix outcome `x ∈ {0, 1}^{k - 1}` gives
`(1 - |⟨hyp|lab⟩|²) / n`. -/
theorem expected_fidelityGap_eq {n : ℕ} {hyp lab : Qubits n}
    (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, ∑ x : Fin k.val → Bool,
      ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
        fidelityGap
          (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x))
          (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) =
      (1 - ‖inner ℂ hyp lab‖ ^ 2) / (n : ℝ) := by
  have hsum : ∀ m : ℕ, (hm : m ≤ n) →
      ∑ k : Fin m, ∑ x : Fin k.val → Bool,
        ‖slicePrefix (by omega : k.val ≤ n) lab x‖ ^ 2 *
          fidelityGap
            (reIndexQubits (tailEquiv (by omega : k.val < n))
              (condPrefix (by omega : k.val ≤ n) lab x))
            (reIndexQubits (tailEquiv (by omega : k.val < n))
              (condPrefix (by omega : k.val ≤ n) hyp x)) =
      fidelityPotential hyp lab m hm - fidelityPotential hyp lab 0 (Nat.zero_le n) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      linarith [fidelityPotential_succ_sub (by omega : m < n) hyp lab]
  have hn_sum := hsum n le_rfl
  rw [fidelityPotential_self hyp hlab, fidelityPotential_zero hhyp hlab] at hn_sum
  rw [div_eq_inv_mul, hn_sum]

/-- Average over `k : Fin n` of the expected prefix fidelity is at least `|⟨hyp|lab⟩|²`. -/
theorem expected_prefix_fidelity_ge {n : ℕ} [NeZero n] {hyp lab : Qubits n}
    (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) :
    ‖inner ℂ hyp lab‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, fidelityPotential hyp lab k.val k.isLt.le := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  calc ‖inner ℂ hyp lab‖ ^ 2
      = (n : ℝ)⁻¹ * ∑ _k : Fin n, ‖inner ℂ hyp lab‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, fidelityPotential hyp lab k.val k.isLt.le := by
        gcongr with k
        exact fidelityPotential_ge_fidelity hhyp hlab k.val k.isLt.le

/-! ### Oracle identities on prefix + pivot + DT-leaf product queries -/

/-- Product-projector query projecting qubits `[0, k)` onto computational basis string `x` and
leaving qubits `[k, n)` as `Id`. -/
noncomputable def prefixQuery {n k : ℕ} (x : Fin k → Bool) : ProductProjectorQuery n :=
  overrideRange (fun _ ↦ .id) 0 k (fun j ↦ .ofBasis .computational (x j))

private theorem prefixQuery_lt {n k : ℕ} (x : Fin k → Bool) {i : Fin n} (hi : i.val < k) :
    prefixQuery (n := n) x i = .ofBasis .computational (x ⟨i.val, hi⟩) := by
  unfold prefixQuery
  rw [overrideRange_of_mem _ 0 k _ ⟨Nat.zero_le _, by omega⟩]
  congr 1

private theorem prefixQuery_ge {n k : ℕ} (x : Fin k → Bool) {i : Fin n} (hi : k ≤ i.val) :
    prefixQuery (n := n) x i = .id := by
  unfold prefixQuery
  exact overrideRange_of_not_mem _ 0 k _ (by omega)

/-- Updating qubit `k` of `prefixQuery x` with `|b⟩⟨b|` gives `prefixQuery (Fin.snoc x b)`. -/
theorem update_prefixQuery_eq_snoc {n k : ℕ} (hk : k < n) (x : Fin k → Bool) (b : Bool) :
    Function.update (prefixQuery (n := n) x) ⟨k, hk⟩ (.ofBasis .computational b) =
      prefixQuery (n := n) (Fin.snoc x b) := by
  funext i
  by_cases hi : i.val < k
  · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne, prefixQuery_lt x hi, prefixQuery_lt (Fin.snoc x b) (by omega)]
    congr 1
    have hcast : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.val, hi⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h0 : i.val = k
    · have heq : i = ⟨k, hk⟩ := by ext; exact h0
      subst heq
      rw [Function.update_self, prefixQuery_lt (Fin.snoc x b) (by dsimp; omega)]
      congr 1
      have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; rfl
      rw [hlast, Fin.snoc_last]
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ h0 (congr_arg Fin.val h)
      rw [Function.update_of_ne hne, prefixQuery_ge x (by omega),
        prefixQuery_ge (Fin.snoc x b) (by omega)]

/-- Oracle probability of `overrideRange (prefixQuery x) k (n - k) t` factors as
`‖slicePrefix hk φ x‖² * stateOracle (condPrefix hk φ x) t`. -/
theorem stateOracle_overrideRange_prefixQuery {n k : ℕ} (hk : k ≤ n) (φ : Qubits n)
    (x : Fin k → Bool) (t : ProductProjectorQuery (n - k)) :
    stateOracle φ (overrideRange (prefixQuery (n := n) x) k (n - k) t) =
      ‖slicePrefix hk φ x‖ ^ 2 * stateOracle (condPrefix hk φ x) t := by
  have hraw : stateOracle φ (overrideRange (prefixQuery (n := n) x) k (n - k) t) =
      stateOracle (slicePrefix hk φ x) t := by
    rw [stateOracle_apply, stateOracle_apply]
    congr 1
    have hmat : ∀ (p₁ p₂ : (Fin k → Bool) × (Fin (n - k) → Bool)),
        (overrideRange (prefixQuery (n := n) x) k (n - k) t).toMatrix
          ((splitPrefixEquiv hk).symm p₁) ((splitPrefixEquiv hk).symm p₂) =
        if p₁.1 = x ∧ p₂.1 = x then t.toMatrix p₁.2 p₂.2 else 0 := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      rw [ProductProjectorQuery.toMatrix_apply, ProductProjectorQuery.toMatrix_apply]
      have hsplit : ∀ f : Fin n → ℂ,
          ∏ i : Fin n, f i =
            (∏ i : Fin k, f ⟨i.val, by omega⟩) *
            (∏ j : Fin (n - k), f ⟨k + j.val, by omega⟩) := by
        intro f
        let he : Fin n ≃ Fin k ⊕ Fin (n - k) :=
          { toFun := fun i ↦ if h : i.val < k then Sum.inl ⟨i.val, h⟩
              else Sum.inr ⟨i.val - k, by omega⟩
            invFun := fun s ↦ match s with
              | Sum.inl i => ⟨i.val, by omega⟩
              | Sum.inr j => ⟨k + j.val, by omega⟩
            left_inv := fun i ↦ by
              dsimp only; split_ifs with h
              · rfl
              · ext; dsimp; omega
            right_inv := fun s ↦ by
              cases s with
              | inl i => simp [i.isLt]
              | inr j =>
                have hj : ¬(k + j.val < k) := by omega
                dsimp only; simp only [hj, ↓reduceDIte]
                congr 1; ext; dsimp; omega }
        rw [← Equiv.prod_comp he.symm, Fintype.prod_sum_type]
        rfl
      rw [hsplit]
      have hpref : ∏ i : Fin k,
          (overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨i.val, by omega⟩).mat
            ((splitPrefixEquiv hk).symm (x₁, y₁) ⟨i.val, by omega⟩)
            ((splitPrefixEquiv hk).symm (x₂, y₂) ⟨i.val, by omega⟩) =
          if x₁ = x ∧ x₂ = x then 1 else 0 := by
        have hterm : ∀ i : Fin k,
            (overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨i.val, by omega⟩).mat
              ((splitPrefixEquiv hk).symm (x₁, y₁) ⟨i.val, by omega⟩)
              ((splitPrefixEquiv hk).symm (x₂, y₂) ⟨i.val, by omega⟩) =
            if x₁ i = x i ∧ x₂ i = x i then 1 else 0 := by
          intro i
          have hov : overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨i.val, by omega⟩ =
              .ofBasis .computational (x i) := by
            rw [overrideRange_of_not_mem _ k (n - k) _ (by dsimp; omega)]
            exact prefixQuery_lt (n := n) x (i := ⟨i.val, by omega⟩) i.isLt
          rw [hov, SingleQubitProjector.ofBasis_mat, pureState_apply,
            SingleQubitBasis.computational_vec]
          have hs1 : (splitPrefixEquiv hk).symm (x₁, y₁) ⟨i.val, by omega⟩ = x₁ i := by
            simp [splitPrefixEquiv, i.isLt]
          have hs2 : (splitPrefixEquiv hk).symm (x₂, y₂) ⟨i.val, by omega⟩ = x₂ i := by
            simp [splitPrefixEquiv, i.isLt]
          rw [hs1, hs2]
          cases x i <;> cases x₁ i <;> cases x₂ i <;> simp [ket_apply]
        simp_rw [hterm]
        by_cases hxx : x₁ = x ∧ x₂ = x
        · rcases hxx with ⟨rfl, rfl⟩
          simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hxx h).elim)]
          have hex : ∃ i : Fin k, ¬(x₁ i = x i ∧ x₂ i = x i) := by
            by_contra hall
            push Not at hall
            exact hxx ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      have hsuff : ∏ j : Fin (n - k),
          (overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨k + j.val, by omega⟩).mat
            ((splitPrefixEquiv hk).symm (x₁, y₁) ⟨k + j.val, by omega⟩)
            ((splitPrefixEquiv hk).symm (x₂, y₂) ⟨k + j.val, by omega⟩) =
          ∏ j : Fin (n - k), (t j).mat (y₁ j) (y₂ j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hov : overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨k + j.val, by omega⟩ =
            t j := by
          rw [overrideRange_of_mem _ k (n - k) _ (by dsimp; omega)]
          congr 1; ext; dsimp; omega
        have hs1 : (splitPrefixEquiv hk).symm (x₁, y₁) ⟨k + j.val, by omega⟩ = y₁ j := by
          simp only [splitPrefixEquiv, Equiv.coe_fn_symm_mk]
          have hnot : ¬(k + j.val < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        have hs2 : (splitPrefixEquiv hk).symm (x₂, y₂) ⟨k + j.val, by omega⟩ = y₂ j := by
          simp only [splitPrefixEquiv, Equiv.coe_fn_symm_mk]
          have hnot : ¬(k + j.val < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        rw [hov, hs1, hs2]
      rw [hpref, hsuff]
      split_ifs <;> simp
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp (splitPrefixEquiv hk).symm, Fintype.sum_prod_type]
    have hinner : ∀ p₁ : (Fin k → Bool) × (Fin (n - k) → Bool),
        ∑ z : Fin n → Bool,
          star (φ.ofLp ((splitPrefixEquiv hk).symm p₁)) *
            ((overrideRange (prefixQuery (n := n) x) k (n - k) t).toMatrix
              ((splitPrefixEquiv hk).symm p₁) z * φ.ofLp z) =
        if p₁.1 = x then
          ∑ y₂ : Fin (n - k) → Bool,
            star ((slicePrefix hk φ x).ofLp p₁.2) *
              (t.toMatrix p₁.2 y₂ * (slicePrefix hk φ x).ofLp y₂)
        else 0 := by
      intro ⟨x₁, y₁⟩
      rw [← Equiv.sum_comp (splitPrefixEquiv hk).symm, Fintype.sum_prod_type]
      simp_rw [hmat]
      by_cases hx1 : x₁ = x
      · subst hx1
        simp only [↓reduceIte, true_and]
        rw [Finset.sum_eq_single x₁]
        · refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          simp only [↓reduceIte, slicePrefix_ofLp, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
        · intro x₂ _ hx2
          simp [hx2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hx1]
    simp_rw [hinner]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x₁ _ hx1; simp [hx1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hraw]
  conv_lhs => rw [← smul_condPrefix hk φ x]
  rw [stateOracle_real_smul]

/-- Oracle probability of `prefixQuery x` is `‖slicePrefix hk φ x‖²`. -/
theorem stateOracle_prefixQuery {n k : ℕ} (hk : k ≤ n) (φ : Qubits n) (x : Fin k → Bool) :
    stateOracle φ (prefixQuery (n := n) x) = ‖slicePrefix hk φ x‖ ^ 2 := by
  have heq : prefixQuery (n := n) x =
      overrideRange (prefixQuery (n := n) x) k (n - k) (fun _ ↦ .id) := by
    funext i
    by_cases h : k ≤ i.val ∧ i.val < k + (n - k)
    · rw [overrideRange_of_mem _ k (n - k) _ h]
      exact prefixQuery_ge x h.1
    · rw [overrideRange_of_not_mem _ k (n - k) _ h]
  rw [heq, stateOracle_overrideRange_prefixQuery hk φ x (fun _ ↦ .id)]
  have hid : stateOracle (condPrefix hk φ x) (fun _ ↦ .id) = 1 := by
    rw [stateOracle_apply]
    have hm :
        ProductProjectorQuery.toMatrix (fun _ : Fin (n - k) ↦ SingleQubitProjector.id) = 1 := by
      ext y z
      rw [ProductProjectorQuery.toMatrix_apply, Matrix.one_apply]
      simp only [SingleQubitProjector.id_mat, Matrix.one_apply]
      by_cases hyz : y = z
      · subst hyz; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)]
        have hex : ∃ j : Fin (n - k), y j ≠ z j := by
          by_contra hall; push Not at hall; exact hyz (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hm, one_mulVec]
    have hinner : star (condPrefix hk φ x).ofLp ⬝ᵥ (condPrefix hk φ x).ofLp =
        inner ℂ (condPrefix hk φ x) (condPrefix hk φ x) := by
      rw [dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]; rfl
    rw [hinner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_condPrefix]
    norm_num
  rw [hid, mul_one]

/-- Key unified oracle/measurement formula on a split query: computational basis `x` on `[0, k)`,
rank-one projector `|u⟩⟨u|` on qubit `k`, and DT leaf `T.dtLeafQuery ℓ` on `[k + 1, n)`. -/
theorem stateOracle_splitQuery {n k : ℕ} (hk : k < n) (φ : Qubits n)
    (x : Fin k → Bool) (u : Qubit) (hu : ‖u‖ = 1)
    (T : DTBasis (n - (k + 1))) (ℓ : Fin (n - (k + 1)) → Bool) :
    stateOracle φ
      (Function.update
        (overrideRange (prefixQuery (n := n) x) (k + 1) (n - (k + 1)) (T.dtLeafQuery ℓ))
        ⟨k, hk⟩ (.rankOne u hu)) =
      ‖slicePrefix hk.le φ x‖ ^ 2 *
        ‖inner ℂ u (sliceTail T.toOrthonormalBasis ℓ
          (reIndexQubits (tailEquiv hk) (condPrefix hk.le φ x)))‖ ^ 2 := by
  let t : ProductProjectorQuery (n - k) := fun j ↦
    (Fin.cons (SingleQubitProjector.rankOne u hu) (T.dtLeafQuery ℓ) :
      ProductProjectorQuery ((n - (k + 1)) + 1)) (tailEquiv hk j)
  have hq : Function.update
      (overrideRange (prefixQuery (n := n) x) (k + 1) (n - (k + 1)) (T.dtLeafQuery ℓ))
      ⟨k, hk⟩ (.rankOne u hu) =
      overrideRange (prefixQuery (n := n) x) k (n - k) t := by
    funext i
    by_cases h0 : i = ⟨k, hk⟩
    · subst h0
      rw [Function.update_self, overrideRange_of_mem _ k (n - k) _ (by dsimp; omega)]
      have hidx : tailEquiv hk ⟨k - k, by omega⟩ = 0 := by ext; simp [tailEquiv]
      dsimp only [t]
      rw [hidx, Fin.cons_zero]
    · rw [Function.update_of_ne h0]
      have hne : i.val ≠ k := fun hv ↦ h0 (by ext; exact hv)
      by_cases h1 : k + 1 ≤ i.val ∧ i.val < k + 1 + (n - (k + 1))
      · rw [overrideRange_of_mem _ (k + 1) (n - (k + 1)) _ h1,
          overrideRange_of_mem _ k (n - k) _ ⟨by omega, by omega⟩]
        have hidx : tailEquiv hk ⟨i.val - k, by omega⟩ =
            Fin.succ ⟨i.val - (k + 1), by omega⟩ := by
          ext; dsimp [tailEquiv]; omega
        dsimp only [t]
        rw [hidx, Fin.cons_succ]
      · rw [overrideRange_of_not_mem _ (k + 1) (n - (k + 1)) _ h1,
          overrideRange_of_not_mem _ k (n - k) _ (by omega)]
  rw [hq, stateOracle_overrideRange_prefixQuery hk.le φ x t]
  congr 1
  let U : Qubits ((n - (k + 1)) + 1) := reIndexQubits (tailEquiv hk) (condPrefix hk.le φ x)
  have hre : stateOracle (condPrefix hk.le φ x) t =
      stateOracle U (Fin.cons (.rankOne u hu) (T.dtLeafQuery ℓ)) := by
    rw [stateOracle_apply, stateOracle_apply]
    congr 1
    let he : (Fin (n - k) → Bool) ≃ (Fin ((n - (k + 1)) + 1) → Bool) :=
      Equiv.arrowCongr (tailEquiv hk) (Equiv.refl Bool)
    have hmat : ∀ y z : Fin ((n - (k + 1)) + 1) → Bool,
        t.toMatrix (he.symm y) (he.symm z) =
          (ProductProjectorQuery.toMatrix (Fin.cons (.rankOne u hu) (T.dtLeafQuery ℓ))) y z := by
      intro y z
      rw [ProductProjectorQuery.toMatrix_apply, ProductProjectorQuery.toMatrix_apply]
      rw [← Equiv.prod_comp (tailEquiv hk).symm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [t, he]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp he.symm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Equiv.sum_comp he.symm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hmat y z]
    simp only [U, reIndexQubits_ofLp]
    rfl
  rw [hre, stateOracle_apply]
  have hmat2 : ProductProjectorQuery.toMatrix (Fin.cons (.rankOne u hu) (T.dtLeafQuery ℓ)) =
      pureState (tensorHead u (T.leafVec ℓ)) := by
    ext y z
    rw [ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ, pureState_apply,
      tensorHead_ofLp, tensorHead_ofLp]
    simp only [Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.rankOne_mat, pureState_apply,
      star_mul']
    have htail : ∏ i : Fin (n - (k + 1)),
        (T.dtLeafQuery ℓ i).mat (y i.succ) (z i.succ) =
        (T.leafVec ℓ).ofLp (Fin.tail y) * star ((T.leafVec ℓ).ofLp (Fin.tail z)) := by
      simpa [ProductProjectorQuery.toMatrix_apply, pureState_apply, Fin.tail] using
        congr_fun (congr_fun (dtLeafQuery_toMatrix T ℓ) (Fin.tail y)) (Fin.tail z)
    rw [htail]
    ring
  rw [hmat2]
  have hfid : (star U.ofLp ⬝ᵥ (pureState (tensorHead u (T.leafVec ℓ)) *ᵥ U.ofLp)).re =
      ‖inner ℂ (tensorHead u (T.leafVec ℓ)) U‖ ^ 2 := by
    have h1 := pureStateFidelity_pureState (tensorHead u (T.leafVec ℓ)) U
    have h2 : pureStateFidelity (tensorHead u (T.leafVec ℓ)) (pureState U) =
        (star U.ofLp ⬝ᵥ (pureState (tensorHead u (T.leafVec ℓ)) *ᵥ U.ofLp)).re := by
      rw [pureStateFidelity_eq_trace_mul, trace]
      congr 1
      simp only [diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    rw [← h2, h1]
  rw [hfid]
  have hinner : inner ℂ (tensorHead u (T.leafVec ℓ)) U =
      inner ℂ u (sliceTail T.toOrthonormalBasis ℓ U) := by
    rw [inner_eq_sum_sliceFirstQubit]
    conv_rhs => rw [PiLp.inner_apply, Fintype.sum_bool]
    have hslice : ∀ b : Bool,
        sliceFirstQubit (tensorHead u (T.leafVec ℓ)) b = (u.ofLp b) • T.leafVec ℓ := by
      intro b; ext y
      simp [sliceFirstQubit_ofLp, tensorHead_ofLp]
    simp only [hslice, inner_smul_left, sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply,
      RCLike.inner_apply, starRingEnd_apply]
    ring
  rw [hinner]

/-! ### Algorithm 1 (`alg:main`) as an explicit `OracleSingleQubitProtocol` -/

theorem mem_prefix_succ_iff {n off rem : ℕ} (hoff : off + (rem + 1) ≤ n)
    {measured m' : Finset (Fin n)}
    (hm' : ∀ i : Fin n, i ∈ m' ↔
      i ∈ insert (⟨off, by omega⟩ : Fin n) measured ∨ (off + 1 ≤ i.val ∧ i.val < off + 1 + rem))
    (i : Fin n) :
    i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + (rem + 1)) := by
  rw [hm' i, Finset.mem_insert]
  constructor
  · rintro ((rfl | hm) | hr)
    · dsimp; exact Or.inr ⟨le_rfl, by omega⟩
    · exact Or.inl hm
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (hm | hr)
    · exact Or.inl (Or.inr hm)
    · by_cases h0 : i.val = off
      · exact Or.inl (Or.inl (by ext; exact h0))
      · exact Or.inr ⟨by omega, by omega⟩

theorem fresh_prefix_step {n off rem : ℕ} (hoff : off + (rem + 1) ≤ n)
    {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin (rem + 1), ⟨off + j.val, by omega⟩ ∉ measured) (j : Fin rem) :
    (⟨off + 1 + j.val, by omega⟩ : Fin n) ∉ insert (⟨off, by omega⟩ : Fin n) measured := by
  rw [Finset.mem_insert, not_or]
  refine ⟨by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
  have hf := hfresh ⟨j.val + 1, by omega⟩
  have heq : (⟨off + (j.val + 1), by omega⟩ : Fin n) = ⟨off + 1 + j.val, by omega⟩ := by
    ext; dsimp; omega
  rwa [heq] at hf

/-- Phase 1 of Algorithm 1: measure `rem` qubits `[off, off + rem)` in the computational basis,
passing the outcome string `x : Fin rem → Bool` and accumulated query `acc'` to `cont`. -/
noncomputable def measurePrefixLoop {n : ℕ} {α : Type} :
    (rem : ℕ) → (off : ℕ) → (hoff : off + rem ≤ n) →
    {measured : Finset (Fin n)} →
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured) →
    (acc : ProductProjectorQuery n) →
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m') →
    OracleSingleQubitProtocol n α measured
  | 0, _, _, _, _, acc, cont =>
    cont Fin.elim0 acc (fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨h1, h2⟩ ↦ by omega)⟩)
  | rem + 1, off, hoff, _, hfresh, acc, cont =>
    let idx : Fin n := ⟨off, by omega⟩
    .measure idx (hfresh ⟨0, Nat.zero_lt_succ rem⟩) .computational fun b ↦
      measurePrefixLoop rem (off + 1) (by omega)
        (fresh_prefix_step hoff hfresh)
        (Function.update acc idx (.ofBasis .computational b))
        (fun tail acc' {m'} hm' ↦
          cont (Fin.cons b tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))

theorem measurePrefixLoop_queryCount_le {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m')
    {Q : ℕ} (hcont : ∀ x acc' {m'} hm', (cont x acc' (m' := m') hm').queryCount O ≤ Q) :
    (measurePrefixLoop rem off hoff hfresh acc cont).queryCount O ≤ Q := by
  induction rem generalizing off measured acc with
  | zero => exact hcont Fin.elim0 acc _
  | succ rem ih =>
    simp only [measurePrefixLoop, OracleSingleQubitProtocol.queryCount_measure]
    have hL := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational false))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons false tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    have hR := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational true))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons true tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    omega

theorem measurePrefixLoop_measCount_eq {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m')
    {M : ℕ} (hcont : ∀ x acc' {m'} hm', (cont x acc' (m' := m') hm').measCount O = M) :
    (measurePrefixLoop rem off hoff hfresh acc cont).measCount O = rem + M := by
  induction rem generalizing off measured acc with
  | zero => simpa only [measurePrefixLoop, zero_add] using hcont Fin.elim0 acc _
  | succ rem ih =>
    simp only [measurePrefixLoop, OracleSingleQubitProtocol.measCount_measure]
    have hL := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational false))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons false tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    have hR := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational true))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons true tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    omega

theorem measurePrefixLoop_effect {n : ℕ} {α : Type} [DecidableEq α]
    (O : ProductProjectorQuery n → ℝ)
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m')
    (f : (Fin rem → Bool) → ProductProjectorQuery n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : α)
    (hcont : ∀ x acc' {m'} hm',
      ((cont x acc' (m' := m') hm').evalOracle O).effect acc' a = f x acc') :
    ((measurePrefixLoop rem off hoff hfresh acc cont).evalOracle O).effect acc a =
      ∑ x : Fin rem → Bool,
        f x (overrideRange acc off rem (fun j ↦ .ofBasis .computational (x j))) := by
  induction rem generalizing off measured acc with
  | zero =>
    simp only [measurePrefixLoop]
    rw [hcont Fin.elim0 acc _, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim), overrideRange_zero]
  | succ rem ih =>
    simp only [measurePrefixLoop, OracleSingleQubitProtocol.evalOracle_measure,
      SingleQubitAdaptive.effect_measure]
    rw [ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh) _ _
          (fun tail q ↦ f (Fin.cons false tail) q) (fun _ _ {_} _ ↦ hcont _ _ _),
        ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh) _ _
          (fun tail q ↦ f (Fin.cons true tail) q) (fun _ _ {_} _ ↦ hcont _ _ _)]
    let heq : (Fin (rem + 1) → Bool) ≃ Bool × (Fin rem → Bool) :=
      { toFun := fun x ↦ (x 0, Fin.tail x)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun tail _ ↦ ?_
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk]
      congr 2; funext j; refine Fin.cases (by simp) (fun r ↦ by simp) j
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk]
      congr 2; funext j; refine Fin.cases (by simp) (fun r ↦ by simp) j

/-- Final single-qubit measurement basis computed from oracle queries on qubit `k` in Step 4 of
Algorithm 1 (falling back to the computational basis when `pSum = 0`). -/
noncomputable def certifyFinalBasis {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (k : Fin n) (pSum : ℝ) (acc' : ProductProjectorQuery n) : SingleQubitBasis :=
  if pSum = 0 then .computational
  else
    let sLeaf := pSum / (2 : ℝ) ^ (n - (k.val + 1))
    let r := normalizeBloch (blochFromScaledQueries sLeaf
      (O (Function.update acc' k (.rankOne ketPlus norm_ketPlus)))
      (O (Function.update acc' k (.rankOne ketI norm_ketI)))
      (O (Function.update acc' k (.rankOne ketZero norm_ketZero))))
    SingleQubitBasis.ofUnitVec (ketOfBloch r) (norm_ketOfBloch (normalizeBloch_dot_self _))

/-- **Algorithm 1 (`alg:main`)** for a fixed pivot qubit `k : Fin n`, outputting `true` for
`Accept` and `false` for `Reject`:
1. Measure qubits `0 .. k - 1` in the computational basis (outcome `x`).
2. Query the oracle for `p₀ = Pr[x0]` and `p₁ = Pr[x1]` (`2` queries).
3. Measure qubits `k + 1 .. n - 1` online in the simultaneous phase-state DT basis `T_x`
   via `onlineDTLoop` (`≤ 6 (n - k - 1)` queries, `n - k - 1` measurements).
4. Reconstruct the conditional 1-qubit target state on qubit `k` (`≤ 3` queries), measure qubit `k`
   in a basis containing it, and output `true` (`Accept`) iff the outcome matches. -/
noncomputable def certifyBranch (n : ℕ) (k : Fin n) : OracleSingleQubitProtocol n Bool ∅ :=
  measurePrefixLoop k.val 0 (by omega) (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ .id)
    fun _x acc {m₁} hm₁ ↦
      let q₀ := Function.update acc k (.ofBasis .computational false)
      let q₁ := Function.update acc k (.ofBasis .computational true)
      .query q₀ fun p₀ ↦
      .query q₁ fun p₁ ↦
        onlineDTLoop (n - (k.val + 1)) (k.val + 1) (by omega)
          (fun j hj ↦ by
            have := (hm₁ ⟨k.val + 1 + j.val, by omega⟩).mp hj
            simp only [Finset.notMem_empty, false_or] at this
            omega)
          q₀ q₁ acc p₀ p₁
          fun _ℓ acc' {m₂} hm₂ ↦
            have hk_fresh : k ∉ m₂ := by
              intro hk_in
              rcases (hm₂ k).mp hk_in with h1 | h1
              · have := (hm₁ k).mp h1
                simp only [Finset.notMem_empty, false_or] at this
                omega
              · omega
            let pSum := p₀ + p₁
            let sLeaf := pSum / (2 : ℝ) ^ (n - (k.val + 1))
            if pSum = 0 then
              .measure k hk_fresh .computational fun b ↦ .done (!b)
            else
              .query (Function.update acc' k (.rankOne ketPlus norm_ketPlus)) fun qPlus ↦
              .query (Function.update acc' k (.rankOne ketI norm_ketI)) fun qI ↦
              .query (Function.update acc' k (.rankOne ketZero norm_ketZero)) fun qZero ↦
                let r := normalizeBloch (blochFromScaledQueries sLeaf qPlus qI qZero)
                let B := SingleQubitBasis.ofUnitVec (ketOfBloch r)
                  (norm_ketOfBloch (normalizeBloch_dot_self _))
                .measure k hk_fresh B fun b ↦ .done (!b)

/-- `certifyBranch n k` performs exactly `n` single-qubit measurements. -/
theorem certifyBranch_measCount {n : ℕ} (O : ProductProjectorQuery n → ℝ) (k : Fin n) :
    (certifyBranch n k).measCount O = n := by
  unfold certifyBranch
  rw [measurePrefixLoop_measCount_eq O k.val 0 (by omega) _ _ _ (M := n - k.val)
    fun _x acc {_} _ ↦ by
      simp only [OracleSingleQubitProtocol.measCount_query]
      rw [onlineDTLoop_measCount_eq O (n - (k.val + 1)) (k.val + 1) (by omega) _ _ _ _ _ _ _
        (M := 1) fun _ℓ acc' {_} _ ↦ by split_ifs <;> simp]
      omega]
  omega

/-- `certifyBranch n k` makes at most `6 * n` product-projector oracle queries. -/
theorem certifyBranch_queryCount_le {n : ℕ} (O : ProductProjectorQuery n → ℝ) (k : Fin n) :
    (certifyBranch n k).queryCount O ≤ 6 * n := by
  unfold certifyBranch
  refine measurePrefixLoop_queryCount_le O k.val 0 (by omega) _ _ _ (Q := 6 * n)
    fun _x acc {_} _ ↦ ?_
  simp only [OracleSingleQubitProtocol.queryCount_query]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (onlineDTLoop_queryCount_le O (n - (k.val + 1)) (k.val + 1) (by omega)
      _ _ _ _ _ _ _ (Q := 3) fun _ℓ acc' {_} _ ↦ by split_ifs <;> simp) 1) 1) ?_
  have := k.isLt
  omega

/-- `certifyBranch n k` takes at most `7 * n` total steps (queries + single-qubit measurements). -/
theorem certifyBranch_stepCount_le {n : ℕ} (O : ProductProjectorQuery n → ℝ) (k : Fin n) :
    (certifyBranch n k).stepCount O ≤ 7 * n := by
  have h1 := (certifyBranch n k).stepCount_le O
  have h2 := certifyBranch_queryCount_le O k
  have h3 := certifyBranch_measCount O k
  omega

/-- Exact acceptance and rejection probabilities of `certifyBranch n k` on a pure lab state `lab`,
matched to `subtestAcceptProb` and `subtestRejectProb` on the online phase-state DT basis `T_x`. -/
theorem certifyBranch_pure_probs {n : ℕ} (k : Fin n) {hyp lab : Qubits n}
    (_hhyp : ‖hyp‖ = 1) (_hlab : ‖lab‖ = 1) :
    ∃ T : (Fin k.val → Bool) → DTBasis (n - (k.val + 1)),
      (∀ x : Fin k.val → Bool,
        IsPhaseState (T x).toOrthonormalBasis
          (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) false) ∧
        IsPhaseState (T x).toOrthonormalBasis
          (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) true)) ∧
      ((certifyBranch n k).toPOVM (stateOracle hyp)).prob lab true =
        ∑ x : Fin k.val → Bool, ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
          subtestAcceptProb (T x).toOrthonormalBasis
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x)) ∧
      ((certifyBranch n k).toPOVM (stateOracle hyp)).prob lab false =
        ∑ x : Fin k.val → Bool, ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
          subtestRejectProb (T x).toOrthonormalBasis
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x)) := by
  let O := stateOracle hyp
  let T : (Fin k.val → Bool) → DTBasis (n - (k.val + 1)) := fun x ↦
    let acc := prefixQuery (n := n) x
    let q₀ := Function.update acc k (.ofBasis .computational false)
    let q₁ := Function.update acc k (.ofBasis .computational true)
    onlineDTBasis O (n - (k.val + 1)) (k.val + 1) (by omega) q₀ q₁ (O q₀) (O q₁)
  have hT_phase : ∀ x : Fin k.val → Bool,
      IsPhaseState (T x).toOrthonormalBasis
        (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) false) ∧
      IsPhaseState (T x).toOrthonormalBasis
        (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) true) := by
    intro x
    rw [condFirstQubit_reIndex_condPrefix k.isLt hyp x false,
      condFirstQubit_reIndex_condPrefix k.isLt hyp x true]
    have hM : ∀ b : Bool,
        BranchMatchesState O (k.val + 1)
          (Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b))
          (O (Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b)))
          (condPrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x b)) := by
      intro b
      have hupd : Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b) =
          prefixQuery (n := n) (Fin.snoc x b) := update_prefixQuery_eq_snoc k.isLt x b
      have hval : O (Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b)) =
          ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x b)‖ ^ 2 := by
        rw [hupd]; exact stateOracle_prefixQuery (by omega) hyp (Fin.snoc x b)
      rw [hval]
      by_cases h0 : ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x b)‖ = 0
      · rw [h0, zero_pow two_ne_zero]
        exact BranchMatchesState.of_zero (condPrefix_eq_ketZero_of_eq_zero _ hyp _ h0)
      · refine BranchMatchesState.of_pos (by positivity) fun t ↦ ?_
        rw [hupd]
        exact stateOracle_overrideRange_prefixQuery (by omega) hyp (Fin.snoc x b) t
    have hq_id : ∀ (b : Bool) (j : Fin (n - (k.val + 1))),
        Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b)
          ⟨k.val + 1 + j.val, by omega⟩ = .id := by
      intro b j
      rw [update_prefixQuery_eq_snoc k.isLt x b]
      exact prefixQuery_ge (Fin.snoc x b) (by dsimp; omega)
    exact onlineDTBasis_isPhaseState O (n - (k.val + 1)) (k.val + 1) (by omega)
      _ _ _ _ (hq_id false) (hq_id true) (norm_condPrefix _ _ _) (norm_condPrefix _ _ _)
      (hM false) (hM true)
  have hfinal_basis : ∀ (x : Fin k.val → Bool) (ℓ : Fin (n - (k.val + 1)) → Bool),
      let acc := prefixQuery (n := n) x
      let q₀ := Function.update acc k (.ofBasis .computational false)
      let q₁ := Function.update acc k (.ofBasis .computational true)
      let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1)) ((T x).dtLeafQuery ℓ)
      let B := certifyFinalBasis O k (O q₀ + O q₁) acc'
      let U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)
      pureState (B.vec false) = pureState (condTail (T x).toOrthonormalBasis ℓ U) ∧
      pureState (B.vec true) = pureState (orthoQubit (condTail (T x).toOrthonormalBasis ℓ U)) := by
    intro x ℓ
    dsimp only
    let acc := prefixQuery (n := n) x
    let q₀ := Function.update acc k (.ofBasis .computational false)
    let q₁ := Function.update acc k (.ofBasis .computational true)
    let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1)) ((T x).dtLeafQuery ℓ)
    let U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)
    have hU_norm : ‖U‖ = 1 := by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix]
    have hpSum : O q₀ + O q₁ = ‖slicePrefix k.isLt.le hyp x‖ ^ 2 := by
      have h0 : O q₀ = ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x false)‖ ^ 2 := by
        dsimp [O, q₀, acc]
        rw [update_prefixQuery_eq_snoc k.isLt x false]
        exact stateOracle_prefixQuery (by omega) hyp (Fin.snoc x false)
      have h1 : O q₁ = ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x true)‖ ^ 2 := by
        dsimp [O, q₁, acc]
        rw [update_prefixQuery_eq_snoc k.isLt x true]
        exact stateOracle_prefixQuery (by omega) hyp (Fin.snoc x true)
      rw [h0, h1, ← sliceFirstQubit_reIndex_slicePrefix k.isLt hyp x false,
        ← sliceFirstQubit_reIndex_slicePrefix k.isLt hyp x true,
        ← norm_sq_eq_sum_sliceFirstQubit, (reIndexQubits (tailEquiv k.isLt)).norm_map]
    have htail_norm : ‖sliceTail (T x).toOrthonormalBasis ℓ U‖ ^ 2 =
        ((2 : ℝ) ^ (n - (k.val + 1)))⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, add_comm, sliceTail_ofLp, sliceTail_ofLp]
      have hb : ∀ b : Bool,
          ‖inner ℂ ((T x).toOrthonormalBasis ℓ) (sliceFirstQubit U b)‖ ^ 2 =
            ‖sliceFirstQubit U b‖ ^ 2 * ((2 : ℝ) ^ (n - (k.val + 1)))⁻¹ := by
        intro b
        conv_lhs => rw [← smul_condFirstQubit U b]
        rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), mul_pow]
        have hph := (isPhaseState_iff (T x).toOrthonormalBasis _).mp
          (by cases b <;> [exact (hT_phase x).1; exact (hT_phase x).2]) ℓ
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat] at hph
        rw [hph]
      rw [hb false, hb true, ← add_mul, ← norm_sq_eq_sum_sliceFirstQubit, hU_norm, one_pow,
        one_mul]
    have hproj_eq : ∀ (B : SingleQubitBasis),
        pureState (B.vec false) = pureState (condTail (T x).toOrthonormalBasis ℓ U) →
        pureState (B.vec true) =
          pureState (orthoQubit (condTail (T x).toOrthonormalBasis ℓ U)) := by
      intro B h0
      have hB := B.toPOVM.sum_effect
      rw [Fintype.sum_bool, add_comm, SingleQubitBasis.toPOVM_effect,
        SingleQubitBasis.toPOVM_effect] at hB
      have hC := (SingleQubitBasis.ofUnitVec (condTail (T x).toOrthonormalBasis ℓ U)
        (norm_condTail _ _ _)).toPOVM.sum_effect
      rw [Fintype.sum_bool, add_comm, SingleQubitBasis.toPOVM_effect,
        SingleQubitBasis.toPOVM_effect, SingleQubitBasis.ofUnitVec_false,
        SingleQubitBasis.ofUnitVec_true] at hC
      rw [h0] at hB
      exact add_left_cancel (hB.trans hC.symm)
    unfold certifyFinalBasis
    by_cases hp : O q₀ + O q₁ = 0
    · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh hp).elim)]
      have h0 : ‖slicePrefix k.isLt.le hyp x‖ = 0 := sq_eq_zero_iff.mp (hpSum.symm.trans hp)
      have hU0 : U = ket (fun _ ↦ false) := by
        dsimp [U]
        rw [condPrefix_eq_ketZero_of_eq_zero _ hyp x h0]
        ext y
        rw [reIndexQubits_ofLp, ket_apply, ket_apply]
        have hiff : (y ∘ tailEquiv k.isLt = fun _ ↦ false) ↔ (y = fun _ ↦ false) := by
          constructor
          · intro h; funext j; simpa using congr_fun h ((tailEquiv k.isLt).symm j)
          · intro h; subst h; rfl
        rw [if_congr hiff rfl rfl]
      have htrue0 : sliceFirstQubit U true = 0 := by
        rw [hU0]; ext y
        rw [sliceFirstQubit_ofLp, ket_apply]
        have hne : Fin.cons true y ≠ fun _ : Fin ((n - (k.val + 1)) + 1) ↦ false := by
          intro h; exact Bool.noConfusion (congr_fun h 0)
        simp [hne]
      have hcond_eq : ∃ ω : ℂ, ‖ω‖ = 1 ∧ condTail (T x).toOrthonormalBasis ℓ U = ω • ketZero := by
        have hne_tail : ‖sliceTail (T x).toOrthonormalBasis ℓ U‖ ≠ 0 := by
          intro h; rw [h, zero_pow two_ne_zero] at htail_norm
          exact (inv_pos.mpr (pow_pos two_pos _)).ne htail_norm
        have hct : (condTail (T x).toOrthonormalBasis ℓ U).ofLp true = 0 := by
          rw [condTail_eq_smul_of_ne_zero _ _ _ hne_tail]
          simp [sliceTail_ofLp, htrue0]
        refine ⟨(condTail (T x).toOrthonormalBasis ℓ U).ofLp false, ?_, ?_⟩
        · have hsq := EuclideanSpace.norm_sq_eq (condTail (T x).toOrthonormalBasis ℓ U)
          rw [norm_condTail, one_pow, Fintype.sum_bool, hct, norm_zero, zero_pow two_ne_zero,
            zero_add] at hsq
          nlinarith [norm_nonneg ((condTail (T x).toOrthonormalBasis ℓ U).ofLp false)]
        · ext b
          cases b <;> simp [ketZero_ofLp, hct]
      obtain ⟨ω, hω, hct⟩ := hcond_eq
      have hcomp0 : pureState (SingleQubitBasis.computational.vec false) =
          pureState (condTail (T x).toOrthonormalBasis ℓ U) := by
        rw [hct, SingleQubitBasis.computational_vec]
        have hket0 : (ket false : Qubit) = ketZero := by
          ext b; cases b <;> simp [ket_apply, ketZero_ofLp]
        rw [hket0]
        ext a b
        simp only [pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
        have hω2 : ω * star ω = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
            Complex.ofReal_one]
        calc ketZero.ofLp a * star (ketZero.ofLp b)
            = (ω * star ω) * (ketZero.ofLp a * star (ketZero.ofLp b)) := by rw [hω2, one_mul]
          _ = ω * ketZero.ofLp a * (star ω * star (ketZero.ofLp b)) := by ring
      exact ⟨hcomp0, hproj_eq .computational hcomp0⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim)]
      have hpos : 0 < O q₀ + O q₁ :=
        lt_of_le_of_ne (by rw [hpSum]; positivity) (Ne.symm hp)
      have hsLeaf_pos : 0 < (O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1)) := by positivity
      have htomo : ∀ (u : Qubit) (hu : ‖u‖ = 1),
          O (Function.update acc' k (.rankOne u hu)) /
            ((O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1))) =
          pureStateFidelity u (pureState (condTail (T x).toOrthonormalBasis ℓ U)) := by
        intro u hu
        have hst := stateOracle_splitQuery k.isLt hyp x u hu (T x) ℓ
        change O (Function.update acc' k (.rankOne u hu)) = _ at hst
        rw [hst, ← hpSum, pureStateFidelity_pureState]
        have hne_tail : ‖sliceTail (T x).toOrthonormalBasis ℓ U‖ ≠ 0 := by
          intro h; rw [h, zero_pow two_ne_zero] at htail_norm
          exact (inv_pos.mpr (pow_pos two_pos _)).ne htail_norm
        rw [condTail_eq_smul_of_ne_zero _ _ _ hne_tail, inner_smul_right, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          mul_pow, inv_pow, htail_norm, inv_inv]
        have h2ne : ((2 : ℝ) ^ (n - (k.val + 1))) ≠ 0 := by positivity
        field_simp [hpos.ne', h2ne]
        rfl
      have hbloch : blochFromScaledQueries ((O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1)))
            (O (Function.update acc' k (.rankOne ketPlus norm_ketPlus)))
            (O (Function.update acc' k (.rankOne ketI norm_ketI)))
            (O (Function.update acc' k (.rankOne ketZero norm_ketZero))) =
          blochVec (pureState (condTail (T x).toOrthonormalBasis ℓ U)) := by
        rw [blochFromScaledQueries_of_ne_zero hsLeaf_pos.ne',
          htomo ketPlus norm_ketPlus, htomo ketI norm_ketI, htomo ketZero norm_ketZero]
        have hd := isDensityMatrix_pureState (norm_condTail (T x).toOrthonormalBasis ℓ U)
        exact (blochVec_eq_tomography hd.posSemidef.isHermitian hd.trace_eq_one).symm
      have hunit : blochVec (pureState (condTail (T x).toOrthonormalBasis ℓ U)) ⬝ᵥ
          blochVec (pureState (condTail (T x).toOrthonormalBasis ℓ U)) = 1 :=
        blochVec_pureState_dot_self (norm_condTail (T x).toOrthonormalBasis ℓ U)
      have hB0 : pureState ((SingleQubitBasis.ofUnitVec
          (ketOfBloch (normalizeBloch (blochFromScaledQueries
            ((O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1)))
            (O (Function.update acc' k (.rankOne ketPlus norm_ketPlus)))
            (O (Function.update acc' k (.rankOne ketI norm_ketI)))
            (O (Function.update acc' k (.rankOne ketZero norm_ketZero))))))
          (norm_ketOfBloch (normalizeBloch_dot_self _))).vec false) =
          pureState (condTail (T x).toOrthonormalBasis ℓ U) := by
        rw [SingleQubitBasis.ofUnitVec_false, hbloch, normalizeBloch_of_dot_eq_one hunit,
          pureState_ketOfBloch hunit]
        have hd := isDensityMatrix_pureState (norm_condTail (T x).toOrthonormalBasis ℓ U)
        exact densityOfBloch_blochVec hd.posSemidef.isHermitian hd.trace_eq_one
      exact ⟨hB0, hproj_eq _ hB0⟩
  have heval_out : ∀ out : Bool,
      ((certifyBranch n k).toPOVM O).prob lab out =
        ∑ x : Fin k.val → Bool, ∑ ℓ : Fin (n - (k.val + 1)) → Bool,
          ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
            ‖inner ℂ
              (if out then condTail (T x).toOrthonormalBasis ℓ
                  (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
               else orthoQubit (condTail (T x).toOrthonormalBasis ℓ
                  (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))))
              (sliceTail (T x).toOrthonormalBasis ℓ
                (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x)))‖ ^ 2 := by
    intro out
    rw [POVM.prob, OracleSingleQubitProtocol.toPOVM_effect]
    unfold certifyBranch
    rw [measurePrefixLoop_effect O k.val 0 (by omega) _ _ _
      (f := fun _x acc ↦
        ∑ ℓ : Fin (n - (k.val + 1)) → Bool,
          let q₀ := Function.update acc k (.ofBasis .computational false)
          let q₁ := Function.update acc k (.ofBasis .computational true)
          let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1))
            ((onlineDTBasis O (n - (k.val + 1)) (k.val + 1) (by omega)
              q₀ q₁ (O q₀) (O q₁)).dtLeafQuery ℓ)
          ProductProjectorQuery.toMatrix
            (Function.update acc' k (.ofBasis (certifyFinalBasis O k (O q₀ + O q₁) acc') (!out))))
      out
      (fun _x acc {_} _ ↦ by
        simp only [OracleSingleQubitProtocol.evalOracle_query]
        rw [onlineDTLoop_effect O (n - (k.val + 1)) (k.val + 1) (by omega) _ _ _ _ _ _ _
          (f := fun _ℓ acc' ↦
            let q₀ := Function.update acc k (.ofBasis .computational false)
            let q₁ := Function.update acc k (.ofBasis .computational true)
            ProductProjectorQuery.toMatrix
              (Function.update acc' k
                (.ofBasis (certifyFinalBasis O k (O q₀ + O q₁) acc') (!out))))
          out
          (fun _ℓ acc' {_} _ ↦ by
            dsimp only
            unfold certifyFinalBasis
            split_ifs with h0
            · simp only [OracleSingleQubitProtocol.evalOracle_measure,
                OracleSingleQubitProtocol.evalOracle_done, SingleQubitAdaptive.effect_measure,
                SingleQubitAdaptive.effect_done]
              cases out <;> simp
            · simp only [OracleSingleQubitProtocol.evalOracle_query,
                OracleSingleQubitProtocol.evalOracle_measure,
                OracleSingleQubitProtocol.evalOracle_done, SingleQubitAdaptive.effect_measure,
                SingleQubitAdaptive.effect_done]
              cases out <;> simp)])]
    simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hproj := hfinal_basis x ℓ
    let U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)
    let u : Qubit := if out then condTail (T x).toOrthonormalBasis ℓ U
      else orthoQubit (condTail (T x).toOrthonormalBasis ℓ U)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      cases out
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_orthoQubit]
        exact norm_condTail _ _ _
      · simp only [↓reduceIte]
        exact norm_condTail _ _ _
    let acc := prefixQuery (n := n) x
    let q₀ := Function.update acc k (.ofBasis .computational false)
    let q₁ := Function.update acc k (.ofBasis .computational true)
    let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1)) ((T x).dtLeafQuery ℓ)
    have hmat_eq : ProductProjectorQuery.toMatrix
        (Function.update acc' k (.ofBasis (certifyFinalBasis O k (O q₀ + O q₁) acc') (!out))) =
        ProductProjectorQuery.toMatrix (Function.update acc' k (.rankOne u hu)) := by
      ext y z
      rw [ProductProjectorQuery.toMatrix_apply, ProductProjectorQuery.toMatrix_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = k
      · rw [hi, Function.update_self, Function.update_self, SingleQubitProjector.ofBasis_mat,
          SingleQubitProjector.rankOne_mat]
        dsimp only [u]
        cases out
        · simpa using congr_fun (congr_fun hproj.2 (y k)) (z k)
        · simpa using congr_fun (congr_fun hproj.1 (y k)) (z k)
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have hstep := stateOracle_splitQuery k.isLt lab x u hu (T x) ℓ
    rw [stateOracle_apply] at hstep
    rw [← hstep]
    congr 3
  refine ⟨T, hT_phase, ?_, ?_⟩
  · rw [heval_out true]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [subtestAcceptProb_eq, Finset.mul_sum]
    simp
  · rw [heval_out false]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [subtestRejectProb_eq, Finset.mul_sum]
    simp


/-! ### Theorem 2 (`thm:main`): Single-copy certification for all mixed states -/

/-- The single-copy certification POVM of **Algorithm 1 (`alg:main`)** / **Theorem 2 (`thm:main`)**:
sample `k ∈ Fin n` uniformly at random and execute `certifyBranch n k` with oracle `O`. -/
noncomputable def certifySingleCopyPOVM (n : ℕ) [NeZero n] (O : ProductProjectorQuery n → ℝ) :
    POVM Bool (Fin n → Bool) :=
  POVM.mixture (PMF.uniformOfFintype (Fin n))
    (fun k ↦ (certifyBranch n k).toPOVM O)

/-- **Theorem 2 (`thm:main`, Section 1 & Section 2)**: Given product-projector oracle access to
any pure `n`-qubit state `|hyp⟩` and one copy of any mixed state `ρ`, Algorithm 1
(`certifySingleCopyPOVM`) uses `n` single-qubit measurements, at most `6n` oracle queries, and
at most `7n` total steps per branch, and outputs:
* `Accept` (`true`) with probability at least `⟨hyp|ρ|hyp⟩`;
* `Reject` (`false`) with probability at least `(1 - ⟨hyp|ρ|hyp⟩) / n`. -/
theorem certify_single_copy (n : ℕ) [NeZero n] {hyp : Qubits n} (hhyp : ‖hyp‖ = 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    (∀ k : Fin n, (certifyBranch n k).measCount (stateOracle hyp) = n) ∧
    (∀ k : Fin n, (certifyBranch n k).queryCount (stateOracle hyp) ≤ 6 * n) ∧
    (∀ k : Fin n, (certifyBranch n k).stepCount (stateOracle hyp) ≤ 7 * n) ∧
    pureStateFidelity hyp ρ ≤ (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ true ∧
    (1 - pureStateFidelity hyp ρ) / (n : ℝ) ≤
      (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ false := by
  refine ⟨fun k ↦ certifyBranch_measCount _ k, fun k ↦ certifyBranch_queryCount_le _ k,
    fun k ↦ certifyBranch_stepCount_le _ k, ?_⟩
  have hpure : ∀ (lab : Qubits n), ‖lab‖ = 1 →
      ‖inner ℂ hyp lab‖ ^ 2 ≤
        (certifySingleCopyPOVM n (stateOracle hyp)).prob lab true ∧
      (1 - ‖inner ℂ hyp lab‖ ^ 2) / (n : ℝ) ≤
        (certifySingleCopyPOVM n (stateOracle hyp)).prob lab false := by
    intro lab hlab
    have hmix : ∀ b : Bool,
        (certifySingleCopyPOVM n (stateOracle hyp)).prob lab b =
          (n : ℝ)⁻¹ * ∑ k : Fin n, ((certifyBranch n k).toPOVM (stateOracle hyp)).prob lab b := by
      intro b
      rw [POVM.prob, certifySingleCopyPOVM, POVM.mixture_effect, sum_mulVec, dotProduct_sum,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_mulVec, dotProduct_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    constructor
    · rw [hmix true]
      refine (expected_prefix_fidelity_ge hhyp hlab).trans ?_
      gcongr with k
      obtain ⟨T, hT, hAcc, _⟩ := certifyBranch_pure_probs k hhyp hlab
      rw [hAcc, fidelityPotential]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hge := subtest_accept_ge (T x).toOrthonormalBasis
        (U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
        (V := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x))
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (hT x).1 (hT x).2
      simpa [(reIndexQubits (tailEquiv k.isLt)).inner_map_map] using hge
    · rw [hmix false, ← expected_fidelityGap_eq hhyp hlab]
      gcongr with k
      obtain ⟨T, hT, _, hRej⟩ := certifyBranch_pure_probs k hhyp hlab
      rw [hRej]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact subtest_reject_ge (T x).toOrthonormalBasis
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (hT x).1 (hT x).2
  obtain ⟨p, ψ, hψ_norm, hρ_eq⟩ := exists_pmf_pureState_decomposition hρ
  have hsum_p : ∑ i, (p i).toReal = 1 := by
    have h1 := p.tsum_coe
    rw [tsum_fintype] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top p i), ENNReal.toReal_one] at h2
    exact h2
  have hfid_eq : pureStateFidelity hyp ρ =
      ∑ i, (p i).toReal * ‖inner ℂ hyp (ψ i)‖ ^ 2 := by
    rw [hρ_eq, pureStateFidelity_sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pureStateFidelity_pureState]
  have hprob_eq : ∀ b : Bool,
      (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ b =
        ∑ i, (p i).toReal * (certifySingleCopyPOVM n (stateOracle hyp)).prob (ψ i) b := by
    intro b
    rw [hρ_eq, POVM.densityProb_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [POVM.densityProb_smul, POVM.densityProb_pureState]
  constructor
  · rw [hfid_eq, hprob_eq true]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hpure (ψ i) (hψ_norm i)).1 ENNReal.toReal_nonneg
  · rw [hfid_eq, hprob_eq false]
    have h1 : (1 - ∑ i, (p i).toReal * ‖inner ℂ hyp (ψ i)‖ ^ 2) / (n : ℝ) =
        ∑ i, (p i).toReal * ((1 - ‖inner ℂ hyp (ψ i)‖ ^ 2) / (n : ℝ)) := by
      conv_lhs => rw [← hsum_p]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hpure (ψ i) (hψ_norm i)).2 ENNReal.toReal_nonneg
end Papers.arxiv_2506_11355
end

-- === Bridge ===
section

/-! Bridge between the ported arXiv:2506.11355 formalization and the proven platform
definitions for `SQCertAlg`. -/

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-- Matrix whose columns are the two basis vectors of `B`. -/
noncomputable def basisUnitaryMat (B : SingleQubitBasis) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => (B.vec j).ofLp i

/-- The unitary matrix associated to a single-qubit orthonormal basis. -/
noncomputable def basisUnitary (B : SingleQubitBasis) : Matrix.unitaryGroup Bool ℂ :=
  ⟨basisUnitaryMat B, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := B.inner_vec a b
    rw [PiLp.inner_apply, Fintype.sum_bool] at hinner
    simp only [RCLike.inner_apply, basisUnitaryMat, Matrix.of_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fintype.sum_bool] at hinner ⊢
    simpa [mul_comm, Complex.star_def] using hinner⟩

lemma basisUnitary_coe (B : SingleQubitBasis) :
    (basisUnitary B : Matrix Bool Bool ℂ) = basisUnitaryMat B := rfl

lemma basisUnitary_projector (B : SingleQubitBasis) (j : Bool) :
    (basisUnitary B : Matrix Bool Bool ℂ) * Matrix.single j j 1 *
        star (basisUnitary B : Matrix Bool Bool ℂ) =
      pureState (B.vec j) := by
  ext a b
  rw [pureState_apply]
  rcases a with ⟨⟩ <;> rcases b with ⟨⟩ <;> rcases j with ⟨⟩ <;>
    simp [basisUnitary_coe, basisUnitaryMat, Matrix.mul_apply,
      Matrix.single, Matrix.star_eq_conjTranspose]

/-- Upstream tensor-product operator `tensorProductOp` agrees with platform `kronAll`. -/
lemma tensorProductOp_eq_kronAll {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    tensorProductOp M = QAlgorithms.kronAll M := rfl

/-- The platform product-projector oracle agrees with the upstream `stateOracle`. -/
theorem productProjOracle_eq_stateOracle {n : ℕ} (ψ : Qubits n)
    (q : ProductProjectorQuery n) :
    QAlgorithms.productProjOracle ψ (fun k => (q k).mat) = stateOracle ψ q := by
  unfold QAlgorithms.productProjOracle stateOracle
  change (inner ℂ ψ (QAlgorithms.act (QAlgorithms.kronAll (fun k => (q k).mat)) ψ)).re =
    (star ψ.ofLp ⬝ᵥ (q.toMatrix *ᵥ ψ.ofLp)).re
  have hk : QAlgorithms.kronAll (fun k => (q k).mat) = q.toMatrix := rfl
  rw [hk]
  unfold QAlgorithms.act
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The single-qubit operator on wire `q` equals the tensor product with `M` at wire `q`
and identities elsewhere. -/
theorem qubitOp1_eq_kronAll {n : ℕ} (M : Matrix Bool Bool ℂ) (q : Fin n) :
    QAlgorithms.qubitOp1 M q =
      QAlgorithms.kronAll (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) q M) := by
  ext x y
  rw [QAlgorithms.qubitOp1, QAlgorithms.kronAll]
  unfold QAlgorithms.embedOp QAlgorithms.Gate.ofMatrix1
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have hwire0 : (QAlgorithms.Stabilizer.wire1 q) 0 = q := rfl
  simp only [Function.comp_apply, hwire0]
  by_cases h : ∀ a : Fin n, a ≠ q → x a = y a
  · have hcond : (∀ a : Fin n, a ∉ Set.range (QAlgorithms.Stabilizer.wire1 q) → x a = y a) := by
      intro a ha
      apply h a
      intro hq
      subst hq
      exact ha ⟨0, rfl⟩
    rw [if_pos hcond]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a => (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) q M a) (x a) (y a))
      (Finset.mem_univ q)]
    simp only [Function.update_self]
    have hprod : (∏ a ∈ Finset.univ.erase q,
        Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) q M a (x a) (y a)) = 1 := by
      refine Finset.prod_eq_one fun a ha => ?_
      have haq : a ≠ q := Finset.ne_of_mem_erase ha
      simp [Function.update_of_ne haq, h a haq]
    rw [hprod, mul_one]
  · have hneg : ¬ (∀ a : Fin n, a ∉ Set.range (QAlgorithms.Stabilizer.wire1 q) → x a = y a) := by
      intro hc
      apply h
      intro a ha
      apply hc a
      rintro ⟨i, hi⟩
      have hq : q = a := hi
      exact ha hq.symm
    rw [if_neg hneg]
    have hne : ∃ a : Fin n, a ≠ q ∧ x a ≠ y a := by
      by_contra hc
      apply h
      intro a ha
      by_contra hxy
      exact hc ⟨a, ha, hxy⟩
    obtain ⟨a, haq, hxy⟩ := hne
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [Function.update_of_ne haq, hxy]

end Papers.arxiv_2506_11355
end

-- === Bridge2 ===
section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-- Product-projector matrix of `acc` is idempotent. -/
theorem ProductProjectorQuery.toMatrix_idempotent {n : ℕ} (acc : ProductProjectorQuery n) :
    acc.toMatrix * acc.toMatrix = acc.toMatrix := by
  rw [ProductProjectorQuery.toMatrix, tensorProductOp_mul]
  congr 1
  funext k
  exact (acc k).idempotent

/-- Compile an oracle single-qubit protocol to a platform `SQCertAlg`. -/
noncomputable def toSQCertAlg {n : ℕ} :
    {m : Finset (Fin n)} → OracleSingleQubitProtocol n Bool m → QAlgorithms.SQCertAlg n
  | _, .done out => .output out
  | _, .query q next =>
      .query (fun k => (q k).mat)
        (fun k => ⟨(q k).isHermitian, (q k).idempotent⟩)
        (fun y => toSQCertAlg (next y))
  | _, .measure i _ B next =>
      .measure i (basisUnitary B) (fun b => toSQCertAlg (next b))

/-- Platform result probability expressed via a recursively defined effect matrix, with the
query oracle passed as a function on raw matrices. -/
noncomputable def sqEffect {n : ℕ} (O : (Fin n → Matrix Bool Bool ℂ) → ℝ) :
    QAlgorithms.SQCertAlg n → Bool → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | .output b, a => if b = a then 1 else 0
  | .query Pj _ next, a => sqEffect O (next (O Pj)) a
  | .sample m _ next, a => ((m : ℝ)⁻¹) • ∑ i : Fin m, sqEffect O (next i) a
  | .measure q U next, a =>
      ∑ j : Bool, QAlgorithms.qubitOp1
          ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q *
        sqEffect O (next j) a *
        QAlgorithms.qubitOp1
          ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q

/-- The raw-matrix oracle induced by a pure hypothesis state. -/
noncomputable def matOracle {n : ℕ} (ψ : Qubits n)
    (Pj : Fin n → Matrix Bool Bool ℂ) : ℝ :=
  QAlgorithms.productProjOracle ψ Pj

lemma matOracle_valid {n : ℕ} (ψ : Qubits n) (q : ProductProjectorQuery n) :
    matOracle ψ (fun k => (q k).mat) = stateOracle ψ q :=
  productProjOracle_eq_stateOracle ψ q

/-- `outProb` is the trace against the recursively defined effect matrix. -/
theorem outProb_eq_trace_sqEffect {n : ℕ} (alg : QAlgorithms.SQCertAlg n) :
    ∀ (ψ : Qubits n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (a : Bool),
      alg.outProb ψ ρ a = (sqEffect (matOracle ψ) alg a * ρ).trace.re := by
  induction alg with
  | output b =>
    intro ψ ρ a
    by_cases h : b = a <;> simp [QAlgorithms.SQCertAlg.outProb, sqEffect, h]
  | query Pj hPj next ih =>
    intro ψ ρ a
    simp only [QAlgorithms.SQCertAlg.outProb, sqEffect]
    exact ih (matOracle ψ Pj) ψ ρ a
  | sample m hm next ih =>
    intro ψ ρ a
    simp only [QAlgorithms.SQCertAlg.outProb, sqEffect]
    have hsum : ∑ i : Fin m, (next i).outProb ψ ρ a =
        ∑ i : Fin m, (sqEffect (matOracle ψ) (next i) a * ρ).trace.re := by
      refine Finset.sum_congr rfl fun i _ => ih i ψ ρ a
    rw [hsum]
    have hR : ((((m : ℝ)⁻¹) • ∑ i : Fin m,
          sqEffect (matOracle ψ) (next i) a) * ρ).trace.re =
        (m : ℝ)⁻¹ * ∑ i : Fin m, (sqEffect (matOracle ψ) (next i) a * ρ).trace.re := by
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Matrix.sum_mul,
        Matrix.trace_sum, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hR]
  | measure q U next ih =>
    intro ψ ρ a
    simp only [QAlgorithms.SQCertAlg.outProb, sqEffect]
    have hsum : ∑ j : Bool, (next j).outProb ψ
        (QAlgorithms.qubitOp1
            ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q *
          ρ *
          QAlgorithms.qubitOp1
            ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q) a =
        ∑ j : Bool,
          ((QAlgorithms.qubitOp1
              ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q *
            sqEffect (matOracle ψ) (next j) a *
            QAlgorithms.qubitOp1
              ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q) * ρ).trace.re := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j ψ (QAlgorithms.qubitOp1
        ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q * ρ *
        QAlgorithms.qubitOp1
        ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q) a]
      congr 1
      set P := QAlgorithms.qubitOp1
        ((U : Matrix Bool Bool ℂ) * Matrix.single j j 1 * star (U : Matrix Bool Bool ℂ)) q
      set E := sqEffect (matOracle ψ) (next j) a
      calc (E * (P * ρ * P)).trace
          = ((E * P) * ρ * P).trace := by rw [Matrix.mul_assoc E P ρ, Matrix.mul_assoc E (P * ρ) P]
        _ = (P * (E * P) * ρ).trace := Matrix.trace_mul_cycle (E * P) ρ P
        _ = ((P * E * P) * ρ).trace := by rw [Matrix.mul_assoc P E P]
    rw [hsum]
    simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

end Papers.arxiv_2506_11355
end

-- === Check6 ===
section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

lemma update_toMatrix_mul_eq {n : ℕ} (acc : ProductProjectorQuery n) (i : Fin n)
    (hacc : acc i = .id) (P : SingleQubitProjector) :
    ProductProjectorQuery.toMatrix (Function.update acc i P) =
      QAlgorithms.qubitOp1 P.mat i * acc.toMatrix := by
  rw [qubitOp1_eq_kronAll, ← tensorProductOp_eq_kronAll]
  change tensorProductOp (fun k => (Function.update acc i P k).mat) =
    tensorProductOp (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) i P.mat) *
      tensorProductOp (fun k => (acc k).mat)
  rw [tensorProductOp_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp [hacc]
  · simp [Function.update_of_ne hk]

lemma toMatrix_mul_qubitOp1_eq {n : ℕ} (acc : ProductProjectorQuery n) (i : Fin n)
    (hacc : acc i = .id) (P : SingleQubitProjector) :
    ProductProjectorQuery.toMatrix (Function.update acc i P) =
      acc.toMatrix * QAlgorithms.qubitOp1 P.mat i := by
  rw [qubitOp1_eq_kronAll, ← tensorProductOp_eq_kronAll]
  change tensorProductOp (fun k => (Function.update acc i P k).mat) =
    tensorProductOp (fun k => (acc k).mat) *
      tensorProductOp (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) i P.mat)
  rw [tensorProductOp_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp [hacc]
  · simp [Function.update_of_ne hk]

lemma sandwich_update_eq {n : ℕ} (acc : ProductProjectorQuery n) (i : Fin n)
    (hacc : acc i = .id) (P : SingleQubitProjector)
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ProductProjectorQuery.toMatrix (Function.update acc i P) * E *
        ProductProjectorQuery.toMatrix (Function.update acc i P) =
      acc.toMatrix *
        (QAlgorithms.qubitOp1 P.mat i * E * QAlgorithms.qubitOp1 P.mat i) *
        acc.toMatrix := by
  set Q := QAlgorithms.qubitOp1 P.mat i
  have h1 : ProductProjectorQuery.toMatrix (Function.update acc i P) = Q * acc.toMatrix :=
    update_toMatrix_mul_eq acc i hacc P
  have h2 : ProductProjectorQuery.toMatrix (Function.update acc i P) = acc.toMatrix * Q :=
    toMatrix_mul_qubitOp1_eq acc i hacc P
  have hcomm : Q * acc.toMatrix = acc.toMatrix * Q := h1.symm.trans h2
  rw [h1]
  nth_rewrite 1 [hcomm]
  simp only [Matrix.mul_assoc]

theorem evalOracle_effect_eq_sandwich {n : ℕ} {m : Finset (Fin n)}
    (P : OracleSingleQubitProtocol n Bool m) :
    ∀ (O : ProductProjectorQuery n → ℝ)
      (Omat : (Fin n → Matrix Bool Bool ℂ) → ℝ),
      (∀ q : ProductProjectorQuery n, Omat (fun k => (q k).mat) = O q) →
      ∀ (a : Bool) (acc : ProductProjectorQuery n),
        (∀ j, j ∉ m → acc j = .id) →
        (P.evalOracle O).effect acc a =
          acc.toMatrix * sqEffect Omat (toSQCertAlg P) a * acc.toMatrix := by
  induction P with
  | done out =>
    intro O Omat hO a acc hacc
    by_cases h : a = out
    · subst h
      simp only [OracleSingleQubitProtocol.evalOracle_done, SingleQubitAdaptive.effect_done,
        toSQCertAlg, sqEffect, if_true, Matrix.mul_one]
      exact (ProductProjectorQuery.toMatrix_idempotent acc).symm
    · have h' : out ≠ a := fun hh => h hh.symm
      simp only [OracleSingleQubitProtocol.evalOracle_done, SingleQubitAdaptive.effect_done,
        if_neg h, toSQCertAlg, sqEffect, if_neg h', Matrix.mul_zero, Matrix.zero_mul]
  | query q next ih =>
    intro O Omat hO a acc hacc
    simp only [OracleSingleQubitProtocol.evalOracle_query]
    rw [ih (O q) O Omat hO a acc hacc]
    simp only [toSQCertAlg, sqEffect]
    rw [hO q]
  | measure i hfresh B next ih =>
    intro O Omat hO a acc hacc
    simp only [OracleSingleQubitProtocol.evalOracle_measure, SingleQubitAdaptive.effect_measure]
    have hacc_i : acc i = .id := hacc i hfresh
    have hf := ih false O Omat hO a
      (Function.update acc i (SingleQubitProjector.ofBasis B false)) (by
        intro j hj
        rw [Finset.mem_insert, not_or] at hj
        rw [Function.update_of_ne hj.1]
        exact hacc j hj.2)
    have ht := ih true O Omat hO a
      (Function.update acc i (SingleQubitProjector.ofBasis B true)) (by
        intro j hj
        rw [Finset.mem_insert, not_or] at hj
        rw [Function.update_of_ne hj.1]
        exact hacc j hj.2)
    rw [hf, ht]
    simp only [toSQCertAlg, sqEffect, Fintype.sum_bool]
    have hproj : ∀ b : Bool,
        QAlgorithms.qubitOp1
            ((basisUnitary B : Matrix Bool Bool ℂ) * Matrix.single b b 1 *
              star (basisUnitary B : Matrix Bool Bool ℂ)) i =
          QAlgorithms.qubitOp1 (SingleQubitProjector.ofBasis B b).mat i := by
      intro b
      rw [basisUnitary_projector, ← SingleQubitProjector.ofBasis_mat]
    rw [hproj false, hproj true]
    rw [sandwich_update_eq acc i hacc_i (SingleQubitProjector.ofBasis B false),
      sandwich_update_eq acc i hacc_i (SingleQubitProjector.ofBasis B true)]
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [add_comm]

end Papers.arxiv_2506_11355
end

-- === Check7 ===
section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

lemma pureDensity_eq_pureState {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    QAlgorithms.pureDensity ψ = pureState ψ := by
  ext a b
  rfl

lemma effectProb_eq_pureStateFidelity {ι : Type*} [Fintype ι]
    (hyp : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    QAlgorithms.effectProb (QAlgorithms.pureDensity hyp) ρ = pureStateFidelity hyp ρ := by
  rw [QAlgorithms.effectProb, pureDensity_eq_pureState, pureStateFidelity_eq_trace_mul]

lemma cslib_isDensityMatrix_iff {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    Cslib.Quantum.IsDensityMatrix ρ ↔ QAlgorithms.IsDensityMatrix ρ :=
  ⟨fun h => ⟨h.posSemidef, h.trace_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩

theorem outProb_toSQCertAlg_eq_densityProb {n : ℕ}
    (P : OracleSingleQubitProtocol n Bool ∅) (ψ : Qubits n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (a : Bool) :
    (toSQCertAlg P).outProb ψ ρ a =
      (P.toPOVM (stateOracle ψ)).densityProb ρ a := by
  rw [outProb_eq_trace_sqEffect]
  rw [POVM.densityProb, OracleSingleQubitProtocol.toPOVM_effect]
  congr 1
  have hacc : ∀ j : Fin n, j ∉ (∅ : Finset (Fin n)) →
      (fun _ : Fin n => SingleQubitProjector.id) j = .id := by
    intro j _
    rfl
  have h := evalOracle_effect_eq_sandwich P (stateOracle ψ) (matOracle ψ)
    (matOracle_valid ψ) a (fun _ : Fin n => SingleQubitProjector.id) hacc
  rw [h]
  have hone : ProductProjectorQuery.toMatrix (fun _ : Fin n => SingleQubitProjector.id) = 1 := by
    rw [ProductProjectorQuery.toMatrix]
    simp [SingleQubitProjector.id_mat, tensorProductOp_one]
  rw [hone, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_2506_11355
end

-- === Check8 ===
section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

theorem stepsAtMost_mono {n : ℕ} {a b : ℕ} (hab : a ≤ b) :
    ∀ (alg : QAlgorithms.SQCertAlg n), alg.StepsAtMost a → alg.StepsAtMost b
  | .output _, _ => trivial
  | .query _ _ next, ⟨ha, hnext⟩ =>
      ⟨le_trans ha hab, fun y => stepsAtMost_mono (Nat.sub_le_sub_right hab 1) (next y) (hnext y)⟩
  | .sample _ _ next, ⟨ha, hnext⟩ =>
      ⟨le_trans ha hab, fun i => stepsAtMost_mono (Nat.sub_le_sub_right hab 1) (next i) (hnext i)⟩
  | .measure _ _ next, ⟨ha, hnext⟩ =>
      ⟨le_trans ha hab, fun j => stepsAtMost_mono (Nat.sub_le_sub_right hab 1) (next j) (hnext j)⟩

theorem stepsAtMost_ite {n : ℕ} {m : Finset (Fin n)} (c : Prop) [Decidable c]
    (p q : OracleSingleQubitProtocol n Bool m) (B : ℕ)
    (hp : (toSQCertAlg p).StepsAtMost B) (hq : (toSQCertAlg q).StepsAtMost B) :
    (toSQCertAlg (if c then p else q)).StepsAtMost B := by
  split_ifs <;> assumption

theorem stepsAtMost_query {n : ℕ} {m : Finset (Fin n)} (q : ProductProjectorQuery n)
    (next : ℝ → OracleSingleQubitProtocol n Bool m) (B : ℕ)
    (hB : 1 ≤ B) (hnext : ∀ y, (toSQCertAlg (next y)).StepsAtMost (B - 1)) :
    (toSQCertAlg (.query q next)).StepsAtMost B :=
  ⟨hB, hnext⟩

theorem stepsAtMost_measure {n : ℕ} {m : Finset (Fin n)} (i : Fin n) (hfresh : i ∉ m)
    (basis : SingleQubitBasis) (next : Bool → OracleSingleQubitProtocol n Bool (insert i m))
    (B : ℕ) (hB : 1 ≤ B) (hnext : ∀ b, (toSQCertAlg (next b)).StepsAtMost (B - 1)) :
    (toSQCertAlg (.measure i hfresh basis next)).StepsAtMost B :=
  ⟨hB, hnext⟩

theorem stepsAtMost_measurePrefixLoop {n : ℕ}
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n Bool m')
    (B : ℕ)
    (hcont : ∀ x acc' {m'} hm', (toSQCertAlg (cont x acc' (m' := m') hm')).StepsAtMost B) :
    (toSQCertAlg (measurePrefixLoop rem off hoff hfresh acc cont)).StepsAtMost (rem + B) := by
  induction rem generalizing off measured acc with
  | zero =>
    simpa [measurePrefixLoop] using hcont Fin.elim0 acc _
  | succ rem ih =>
    simp only [measurePrefixLoop]
    refine stepsAtMost_measure _ _ _ _ (rem + 1 + B) (by omega) fun b => ?_
    have hsub : rem + 1 + B - 1 = rem + B := by omega
    rw [hsub]
    exact ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational b))
      (fun tail acc' {m'} hm' =>
        cont (Fin.cons b tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ => hcont _ _ _)

theorem stepsAtMost_onlineDTLoop {n : ℕ}
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n Bool m')
    (B : ℕ)
    (hcont : ∀ x acc' {m'} hm', (toSQCertAlg (cont x acc' (m' := m') hm')).StepsAtMost B) :
    (toSQCertAlg (onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont)).StepsAtMost (7 * d + B) := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simpa [onlineDTLoop] using hcont Fin.elim0 acc _
  | succ d ih =>
    simp only [onlineDTLoop]
    have hstep : ∀ (r₀ r₁ : Fin 3 → ℝ),
        (toSQCertAlg (.measure ⟨off, by omega⟩ (hfresh ⟨0, Nat.zero_lt_succ d⟩)
          (balancedBasisFromBloch r₀ r₁) fun b =>
            onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
              (Function.update q₀ ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ r₁) b))
              (Function.update q₁ ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ r₁) b))
              (Function.update acc ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ r₁) b))
              (s₀ / 2) (s₁ / 2)
              (fun tail acc' {m'} hm' =>
                cont (Fin.cons b tail) acc' (m' := m') (mem_range_succ_iff hoff hm')))).StepsAtMost
          (1 + (7 * d + B)) := by
      intro r₀ r₁
      refine stepsAtMost_measure _ _ _ _ (1 + (7 * d + B)) (by omega) fun b => ?_
      have hsub : 1 + (7 * d + B) - 1 = 7 * d + B := by omega
      rw [hsub]
      exact ih (off + 1) (by omega) (fresh_tail_step hoff hfresh) _ _ _ (s₀ / 2) (s₁ / 2)
        (fun tail acc' {m'} hm' =>
          cont (Fin.cons b tail) acc' (m' := m') (mem_range_succ_iff hoff hm'))
        (fun _ _ {_} _ => hcont _ _ _)
    have hwithR0 : ∀ (r₀ : Fin 3 → ℝ),
        (toSQCertAlg (if s₁ = 0 then
          .measure ⟨off, by omega⟩ (hfresh ⟨0, Nat.zero_lt_succ d⟩)
            (balancedBasisFromBloch r₀ ![0, 0, 1]) fun b =>
              onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
                (Function.update q₀ ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ ![0, 0, 1]) b))
                (Function.update q₁ ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ ![0, 0, 1]) b))
                (Function.update acc ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ ![0, 0, 1]) b))
                (s₀ / 2) (s₁ / 2)
                (fun tail acc' {m'} hm' =>
                  cont (Fin.cons b tail) acc' (m' := m') (mem_range_succ_iff hoff hm'))
        else
          .query (Function.update q₁ ⟨off, by omega⟩ (.rankOne ketPlus norm_ketPlus)) fun p1Plus =>
          .query (Function.update q₁ ⟨off, by omega⟩ (.rankOne ketI norm_ketI)) fun p1I =>
          .query (Function.update q₁ ⟨off, by omega⟩ (.rankOne ketZero norm_ketZero)) fun p1Zero =>
          .measure ⟨off, by omega⟩ (hfresh ⟨0, Nat.zero_lt_succ d⟩)
            (balancedBasisFromBloch r₀ (blochFromScaledQueries s₁ p1Plus p1I p1Zero)) fun b =>
              onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
                (Function.update q₀ ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ (blochFromScaledQueries s₁ p1Plus p1I p1Zero)) b))
                (Function.update q₁ ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ (blochFromScaledQueries s₁ p1Plus p1I p1Zero)) b))
                (Function.update acc ⟨off, by omega⟩ (.ofBasis (balancedBasisFromBloch r₀ (blochFromScaledQueries s₁ p1Plus p1I p1Zero)) b))
                (s₀ / 2) (s₁ / 2)
                (fun tail acc' {m'} hm' =>
                  cont (Fin.cons b tail) acc' (m' := m') (mem_range_succ_iff hoff hm')))).StepsAtMost
          (4 + (7 * d + B)) := by
      intro r₀
      refine stepsAtMost_ite _ _ _ _ ?_ ?_
      · exact stepsAtMost_mono (by omega) _ (hstep r₀ ![0, 0, 1])
      · refine stepsAtMost_query _ _ _ (by omega) fun _ =>
          stepsAtMost_query _ _ _ (by omega) fun _ =>
            stepsAtMost_query _ _ _ (by omega) fun _ => ?_
        have hsub : 4 + (7 * d + B) - 1 - 1 - 1 = 1 + (7 * d + B) := by omega
        rw [hsub]
        exact hstep _ _
    refine stepsAtMost_ite _ _ _ _ ?_ ?_
    · exact stepsAtMost_mono (by omega) _ (hwithR0 ![0, 0, 1])
    · refine stepsAtMost_query _ _ _ (by omega) fun _ =>
        stepsAtMost_query _ _ _ (by omega) fun _ =>
          stepsAtMost_query _ _ _ (by omega) fun _ => ?_
      have hsub : 7 * (d + 1) + B - 1 - 1 - 1 = 4 + (7 * d + B) := by omega
      rw [hsub]
      exact hwithR0 _

theorem stepsAtMost_certifyBranch {n : ℕ} (k : Fin n) :
    (toSQCertAlg (certifyBranch n k)).StepsAtMost (7 * n) := by
  unfold certifyBranch
  refine stepsAtMost_mono (by omega : k.val + (7 * (n - (k.val + 1)) + 6) ≤ 7 * n) _ ?_
  refine stepsAtMost_measurePrefixLoop k.val 0 (by omega) _ _ _ (7 * (n - (k.val + 1)) + 6)
    fun _x acc {m'} hm' => ?_
  refine stepsAtMost_query _ _ _ (by omega) fun p₀ =>
    stepsAtMost_query _ _ _ (by omega) fun p₁ => ?_
  have hsub : 7 * (n - (k.val + 1)) + 6 - 1 - 1 = 7 * (n - (k.val + 1)) + 4 := by omega
  rw [hsub]
  refine stepsAtMost_onlineDTLoop (n - (k.val + 1)) (k.val + 1) (by omega) _ _ _ _ p₀ p₁ _ 4
    fun _ℓ acc' {m''} hm'' => ?_
  refine stepsAtMost_ite _ _ _ 4 ?_ ?_
  · refine stepsAtMost_mono (by omega : 1 ≤ 4) _ ?_
    exact stepsAtMost_measure _ _ _ _ 1 (by omega) fun b => trivial
  · refine stepsAtMost_query _ _ 4 (by omega) fun _ =>
      stepsAtMost_query _ _ 3 (by omega) fun _ =>
        stepsAtMost_query _ _ 2 (by omega) fun _ =>
          stepsAtMost_measure _ _ _ _ 1 (by omega) fun b => trivial

noncomputable def singleCopySQCertAlg (n : ℕ) : QAlgorithms.SQCertAlg n :=
  if h : 0 < n then
    .sample n h (fun k => toSQCertAlg (certifyBranch n k))
  else
    .output true

theorem singleCopySQCertAlg_stepsAtMost (n : ℕ) (hn : 1 ≤ n) :
    (singleCopySQCertAlg n).StepsAtMost (8 * n) := by
  have hpos : 0 < n := by omega
  simp only [singleCopySQCertAlg, dif_pos hpos]
  refine ⟨by omega, fun k => ?_⟩
  exact stepsAtMost_mono (by omega : 7 * n ≤ 8 * n - 1) _ (stepsAtMost_certifyBranch k)

theorem singleCopySQCertAlg_outProb_eq (n : ℕ) [NeZero n]
    (hyp : Qubits n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (a : Bool) :
    (singleCopySQCertAlg n).outProb hyp ρ a =
      (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ a := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [singleCopySQCertAlg, dif_pos hpos, QAlgorithms.SQCertAlg.outProb]
  have hsum : ∑ k : Fin n, (toSQCertAlg (certifyBranch n k)).outProb hyp ρ a =
      ∑ k : Fin n, ((certifyBranch n k).toPOVM (stateOracle hyp)).densityProb ρ a := by
    refine Finset.sum_congr rfl fun k _ => outProb_toSQCertAlg_eq_densityProb _ hyp ρ a
  rw [hsum]
  simp only [certifySingleCopyPOVM, POVM.densityProb, POVM.mixture_effect,
    Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem certify_single_qubit_measurements_aux :
    ∃ (alg : (n : ℕ) → QAlgorithms.SQCertAlg n) (C : ℕ),
      ∀ n : ℕ, 1 ≤ n →
        (alg n).StepsAtMost (C * n) ∧
        ∀ (hyp : EuclideanSpace ℂ (QAlgorithms.Qubits n))
          (ρlab : Matrix (QAlgorithms.Qubits n) (QAlgorithms.Qubits n) ℂ),
          QAlgorithms.IsState hyp → QAlgorithms.IsDensityMatrix ρlab →
            (alg n).outProb hyp ρlab true ≥
              QAlgorithms.effectProb (QAlgorithms.pureDensity hyp) ρlab ∧
            (alg n).outProb hyp ρlab false ≥
              (1 - QAlgorithms.effectProb (QAlgorithms.pureDensity hyp) ρlab) / n := by
  refine ⟨singleCopySQCertAlg, 8, fun n hn => ⟨singleCopySQCertAlg_stepsAtMost n hn, ?_⟩⟩
  intro hyp ρlab hhyp hρlab
  have : NeZero n := ⟨by omega⟩
  have hcert := certify_single_copy n (hyp := hyp) hhyp ((cslib_isDensityMatrix_iff ρlab).mpr hρlab)
  rw [singleCopySQCertAlg_outProb_eq n hyp ρlab true,
      singleCopySQCertAlg_outProb_eq n hyp ρlab false,
      effectProb_eq_pureStateFidelity]
  exact ⟨hcert.2.2.2.1, hcert.2.2.2.2⟩

end Papers.arxiv_2506_11355
end

set_option autoImplicit false

theorem solution :
    ∃ (alg : (n : ℕ) → QAlgorithms.SQCertAlg n) (C : ℕ),
      ∀ n : ℕ, 1 ≤ n →
        (alg n).StepsAtMost (C * n) ∧
        ∀ (hyp : EuclideanSpace ℂ (QAlgorithms.Qubits n))
          (ρlab : Matrix (QAlgorithms.Qubits n) (QAlgorithms.Qubits n) ℂ),
          QAlgorithms.IsState hyp → QAlgorithms.IsDensityMatrix ρlab →
            (alg n).outProb hyp ρlab true ≥
              QAlgorithms.effectProb (QAlgorithms.pureDensity hyp) ρlab ∧
            (alg n).outProb hyp ρlab false ≥
              (1 - QAlgorithms.effectProb (QAlgorithms.pureDensity hyp) ρlab) / n :=
  Papers.arxiv_2506_11355.certify_single_qubit_measurements_aux
