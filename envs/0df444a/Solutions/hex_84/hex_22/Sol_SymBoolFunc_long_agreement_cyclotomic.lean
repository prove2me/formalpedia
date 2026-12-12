-- Prove2me | solution 1 for SymBoolFunc.long_agreement_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:52.252543+00:00
-- url     : https://prove2.me/submissions/7fcbd11d-5e20-48cf-beac-81353a5bcd52

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Theorems.hex_31.hex_de.Thm_SymBoolFunc_bounded_block_arithmetic
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

theorem dite_eq_left {α : Sort*} {p : Prop} [Decidable p] {x : p → α} {y : ¬p → α} (h : p) :
    dite p x y = x h := dif_pos h

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- The monic characteristic polynomial for the convention `x(k+d) = Σ x(k+j)c_j`. -/
noncomputable def recurrencePolynomial {d : ℕ} (c : Fin d → K) : K[X] :=
  X ^ d - ∑ j : Fin d, C (c j) * X ^ j.val

theorem degree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).degree = d := by
  have h := degree_sum_fin_lt c
  unfold recurrencePolynomial
  rw [degree_sub_eq_left_of_degree_lt (by simpa only [degree_X_pow] using h), degree_X_pow]

theorem natDegree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePolynomial c)

theorem monic_recurrencePolynomial {d : ℕ} (c : Fin d → K) : (recurrencePolynomial c).Monic :=
  (monic_X_pow d).sub_of_left (by simpa only [degree_X_pow] using degree_sum_fin_lt c)

theorem coeff_recurrencePolynomial_lt {d : ℕ} (c : Fin d → K) (j : Fin d) :
    (recurrencePolynomial c).coeff j.val = -c j := by
  classical
  simp [recurrencePolynomial, finsetSum_coeff, C_mul_X_pow_eq_monomial,
    coeff_monomial, Fin.val_inj, Nat.ne_of_lt j.isLt]

theorem coeff_recurrencePolynomial_top {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).coeff d = 1 := by
  have h : (recurrencePolynomial c).coeff (recurrencePolynomial c).natDegree = 1 := by
    rw [coeff_natDegree]
    exact (monic_recurrencePolynomial c).leadingCoeff
  simpa only [natDegree_recurrencePolynomial] using h

theorem recurrenceValue_eq_sum {d : ℕ} (x : ℕ → K) (P : K[X]) (k : ℕ)
    (hP : P.degree < d) : recurrenceValue x P k = ∑ j : Fin d, x (k + j.val) * P.coeff j.val :=
  (Polynomial.sum_fin (fun j a ↦ x (k + j) * a) (fun _ ↦ mul_zero _) hP).symm

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix InnerProductSpace Module
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Hadamard's inequality in the coordinates of an orthonormal basis. -/
theorem norm_orthonormalBasis_det_le [FiniteDimensional ℂ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ E) (v : Fin d → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hdim : Module.finrank ℂ E = Fintype.card (Fin d) := Module.finrank_eq_card_basis b.toBasis
  let c := gramSchmidtOrthonormalBasis hdim v
  have hbc : ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
    rw [b.toBasis.det.eq_smul_basis_det c.toBasis]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, norm_mul,
      c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]
  rw [hbc, gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
  intro i _
  have h := norm_inner_le_norm (𝕜 := ℂ) (c i) (v i)
  simpa only [c.orthonormal.1 i, one_mul] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K]

/-- Number of occurrences of `a` before position `j`. -/
noncomputable def earlierMultiplicity (u : ℕ → K) (a : K) (j : ℕ) : ℕ := by
  classical
  exact ((range j).filter (fun i ↦ u i = a)).card

/-- Monic Newton interpolation polynomial using the first `j` nodes. -/
noncomputable def newtonPolynomial (u : ℕ → K) (j : ℕ) : K[X] :=
  ∏ i ∈ range j, (X - C (u i))

theorem monic_newtonPolynomial (u : ℕ → K) (j : ℕ) : (newtonPolynomial u j).Monic :=
  monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (u i))

theorem natDegree_newtonPolynomial (u : ℕ → K) (j : ℕ) :
    (newtonPolynomial u j).natDegree = j := by
  rw [newtonPolynomial, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (u i))]
  simp

omit [Field K] in
theorem earlierMultiplicity_mono (u : ℕ → K) (a : K) : Monotone (earlierMultiplicity u a) := by
  classical
  intro i j hij
  exact card_le_card (filter_subset_filter _ (range_mono hij))

omit [Field K] in
theorem earlierMultiplicity_lt_later (u : ℕ → K) {i j : ℕ} (hij : i < j) :
    earlierMultiplicity u (u i) i < earlierMultiplicity u (u i) j := by
  classical
  have he : earlierMultiplicity u (u i) (i + 1) = earlierMultiplicity u (u i) i + 1 := by
    simp [earlierMultiplicity, range_add_one, filter_insert]
  have hm := earlierMultiplicity_mono u (u i) (Nat.succ_le_of_lt hij)
  rw [he] at hm
  omega

/-- Taylor translation isolates the full power of the repeated node. -/
theorem taylor_newtonPolynomial_factor (u : ℕ → K) (a : K) (j : ℕ) :
    taylor a (newtonPolynomial u j) = X ^ earlierMultiplicity u a j *
      ∏ i ∈ (range j).filter (fun i ↦ u i ≠ a), (X + C (a - u i)) := by
  classical
  have ht : taylor a (newtonPolynomial u j) =
      ∏ i ∈ range j, (X + C (a - u i)) := by
    change (taylorAlgHom a) (∏ i ∈ range j, (X - C (u i))) = _
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    change taylor a (X - C (u i)) = _
    rw [map_sub, taylor_X, taylor_C, C_sub]
    ring
  rw [ht, ← prod_filter_mul_prod_filter_not (range j) (fun i ↦ u i = a)
    (fun i ↦ (X : K[X]) + C (a - u i))]
  congr 1
  calc
    _ = ∏ _i ∈ (range j).filter (fun i ↦ u i = a), (X : K[X]) := by
      apply prod_congr rfl
      intro i hi
      simp [(mem_filter.mp hi).2]
    _ = _ := by simp [earlierMultiplicity]

theorem taylor_newtonPolynomial_coeff_zero (u : ℕ → K) (a : K) {j k : ℕ}
    (hk : k < earlierMultiplicity u a j) :
    (taylor a (newtonPolynomial u j)).coeff k = 0 := by
  rw [taylor_newtonPolynomial_factor, coeff_X_pow_mul', ite_eq_right (not_le.mpr hk)]

theorem taylor_newtonPolynomial_coeff_first (u : ℕ → K) (a : K) (j : ℕ) :
    (taylor a (newtonPolynomial u j)).coeff (earlierMultiplicity u a j) =
      ∏ i ∈ (range j).filter (fun i ↦ u i ≠ a), (a - u i) := by
  classical
  rw [taylor_newtonPolynomial_factor, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero, eval_prod]

/-- The Taylor-coefficient evaluation matrix, with rows indexed by node occurrences. -/
noncomputable def confluentVandermonde (u : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j ↦ (taylor (u i.val) (X ^ j.val)).coeff
    (earlierMultiplicity u (u i.val) i.val))

/-- The matrix entries are normalized derivatives of monomials. -/
theorem confluentVandermonde_apply (u : ℕ → K) {n : ℕ} (i j : Fin n) :
    confluentVandermonde u n i j =
      (j.val.choose (earlierMultiplicity u (u i.val) i.val) : K) *
        u i.val ^ (j.val - earlierMultiplicity u (u i.val) i.val) := by
  change (taylor (u i.val) (X ^ j.val)).coeff _ = _
  rw [taylor_coeff, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial, eval_monomial]
  simp

/-- Multiplication by a coefficient matrix evaluates the corresponding polynomials. -/
theorem confluentVandermonde_mul_coefficients (u : ℕ → K) {n : ℕ} (P : Fin n → K[X])
    (hP : ∀ j, (P j).natDegree < n) :
    confluentVandermonde u n * Matrix.of (fun i j : Fin n ↦ (P j).coeff i.val) =
      Matrix.of (fun i j : Fin n ↦ (taylor (u i.val) (P j)).coeff
        (earlierMultiplicity u (u i.val) i.val)) := by
  apply Matrix.ext
  intro i j
  have hp := (P j).as_sum_range_C_mul_X_pow' (hP j)
  rw [← Fin.sum_univ_eq_sum_range] at hp
  have h := congrArg (fun Q : K[X] ↦ (taylor (u i.val) Q).coeff
    (earlierMultiplicity u (u i.val) i.val)) hp
  simp only [map_sum, finsetSum_coeff, taylor_mul, taylor_C, coeff_C_mul] at h
  change (∑ k : Fin n, (taylor (u i.val) (X ^ k.val)).coeff
      (earlierMultiplicity u (u i.val) i.val) * (P j).coeff k.val) = _
  simpa only [mul_comm, Matrix.of_apply] using h.symm

/-- Newton basis evaluation is lower triangular, even when nodes repeat. -/
theorem confluent_newton_isLowerTriangular (u : ℕ → K) (n : ℕ) :
    (Matrix.of (fun i j : Fin n ↦ (taylor (u i.val) (newtonPolynomial u j.val)).coeff
      (earlierMultiplicity u (u i.val) i.val))).IsLowerTriangular := by
  intro i j hij
  apply taylor_newtonPolynomial_coeff_zero
  exact earlierMultiplicity_lt_later u hij

/-- The confluent Vandermonde formula with exact sign and arbitrary occurrence order.
Equal pairs are omitted; their contribution is the normalized derivative at that node. -/
theorem det_confluentVandermonde (u : ℕ → K) (n : ℕ) :
    (confluentVandermonde u n).det =
      ∏ j : Fin n, ∏ i ∈ (range j.val).filter (fun i ↦ u i ≠ u j.val), (u j.val - u i) := by
  let N : Matrix (Fin n) (Fin n) K :=
    Matrix.of (fun i j ↦ (newtonPolynomial u j.val).coeff i.val)
  have hN : N.det = 1 := det_matrixOfPolynomials (fun j ↦ newtonPolynomial u j.val)
    (fun j ↦ natDegree_newtonPolynomial u j.val) (fun j ↦ monic_newtonPolynomial u j.val)
  have hmul := confluentVandermonde_mul_coefficients u (fun j : Fin n ↦ newtonPolynomial u j.val)
    (fun j ↦ by rw [natDegree_newtonPolynomial]; exact j.isLt)
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hN, mul_one,
    det_of_isLowerTriangular _ (confluent_newton_isLowerTriangular u n)] at hdet
  simpa only [Matrix.of_apply, taylor_newtonPolynomial_coeff_first] using hdet

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Zero K] [One K]

/-- The column convention is preserved by a change of coefficient ring. -/
theorem map_recurrenceCompanion {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {d : ℕ} (c : Fin (d + 1) → R) :
    (recurrenceCompanion c).map f = recurrenceCompanion (fun i ↦ f (c i)) := by
  apply Matrix.ext
  intro i j
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp [apply_ite f]

variable {K : Type*} [Field K]

theorem recurrenceCompanion_mul_single {d : ℕ} (c : Fin (d + 1) → K) (j : Fin d) :
    recurrenceCompanion c *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
  ext i
  simp [Matrix.mulVec_single, Pi.single_apply]

theorem recurrenceCompanion_mul_last {d : ℕ} (c : Fin (d + 1) → K) :
    recurrenceCompanion c *ᵥ Pi.single (Fin.last d) 1 = c := by
  ext i
  simp [Matrix.mulVec_single]

/-- The first basis vector is cyclic, including order one. -/
theorem recurrenceCompanion_pow_single {d : ℕ} (c : Fin (d + 1) → K) {j : ℕ} (hj : j < d + 1) :
    recurrenceCompanion c ^ j *ᵥ Pi.single 0 1 = Pi.single ⟨j, hj⟩ 1 := by
  induction j with
  | zero => simp only [pow_zero, one_mulVec]; rfl
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact recurrenceCompanion_mul_single c ⟨j, by omega⟩

theorem recurrenceCompanion_pow_order_single {d : ℕ} (c : Fin (d + 1) → K) :
    recurrenceCompanion c ^ (d + 1) *ᵥ Pi.single 0 1 = c := by
  rw [pow_succ', ← mulVec_mulVec, recurrenceCompanion_pow_single c (Nat.lt_succ_self d)]
  exact recurrenceCompanion_mul_last c

theorem aeval_companion_single {d : ℕ} (c : Fin (d + 1) → K) (P : K[X])
    (hdeg : P.natDegree ≤ d + 1) (i : Fin (d + 1)) :
    (aeval (recurrenceCompanion c) P *ᵥ Pi.single 0 1) i =
      P.coeff i.val + P.coeff (d + 1) * c i := by
  rw [aeval_eq_sum_range' (show P.natDegree < d + 2 by omega), Finset.sum_range_succ,
    add_mulVec, Matrix.sum_mulVec, smul_mulVec, recurrenceCompanion_pow_order_single]
  simp only [Pi.add_apply, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  calc
    _ = ∑ j ∈ Finset.range (d + 1), if i.val = j then P.coeff j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [recurrenceCompanion_pow_single c (Finset.mem_range.mp hj)]
      simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    _ = _ := by simp [i.isLt]

/-- Cayley--Hamilton identifies the actual matrix characteristic polynomial. -/
theorem charpoly_recurrenceCompanion {d : ℕ} (c : Fin (d + 1) → K) :
    (recurrenceCompanion c).charpoly = recurrencePolynomial c := by
  let P := (recurrenceCompanion c).charpoly
  have hdeg : P.natDegree = d + 1 := by simp [P]
  have hmonic : P.Monic := Matrix.charpoly_monic _
  have htop : P.coeff (d + 1) = 1 := by rw [← hdeg, coeff_natDegree]; exact hmonic
  have hlow (i : Fin (d + 1)) : P.coeff i.val = -c i := by
    have h := aeval_companion_single c P hdeg.le i
    rw [Matrix.aeval_self_charpoly, zero_mulVec, Pi.zero_apply, htop, one_mul] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  change P = recurrencePolynomial c
  ext j
  by_cases hj : j < d + 1
  · exact (hlow ⟨j, hj⟩).trans (coeff_recurrencePolynomial_lt c ⟨j, hj⟩).symm
  · by_cases he : j = d + 1
    · subst j
      rw [htop, coeff_recurrencePolynomial_top]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega)]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

section Field

variable {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}

theorem card_roots_charpoly (M : Matrix (Fin d) (Fin d) K) : M.charpoly.roots.card = d := by
  rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots]
  simp

theorem det_add_scalar_eq_prod_roots (M : Matrix (Fin d) (Fin d) K) (a : K) :
    (M + Matrix.scalar (Fin d) a).det = (M.charpoly.roots.map (fun z ↦ z + a)).prod := by
  have h := (IsAlgClosed.splits M.charpoly).eval_eq_prod_roots_of_monic M.charpoly_monic (-a)
  have hm : Matrix.scalar (Fin d) (-a) - M = -(M + Matrix.scalar (Fin d) a) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.neg_apply, Matrix.add_apply,
      Matrix.sub_apply]
    split_ifs <;> ring
  rw [Matrix.eval_charpoly, hm, Matrix.det_neg, Fintype.card_fin] at h
  have hp : (M.charpoly.roots.map (fun z ↦ -a - z)).prod =
      (-1 : K) ^ d * (M.charpoly.roots.map (fun z ↦ z + a)).prod := by
    have hmap : M.charpoly.roots.map (fun z ↦ -a - z) =
        (M.charpoly.roots.map (fun z ↦ z + a)).map Neg.neg := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro z _
      dsimp
      ring
    rw [hmap, Multiset.prod_map_neg, Multiset.card_map, card_roots_charpoly]
  rw [hp] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem det_aeval_eq_prod_roots (M : Matrix (Fin d) (Fin d) K) (P : K[X]) :
    (aeval M P).det = (M.charpoly.roots.map (fun z ↦ P.eval z)).prod := by
  have hP := IsAlgClosed.splits P
  induction hP using Submonoid.closure_induction with
  | mem P hP =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hP
    · simp [Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, card_roots_charpoly]
    · simpa [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Pi.algebraMap_def] using
        det_add_scalar_eq_prod_roots M a
  | one => simp
  | mul P Q _ _ hP hQ =>
    simpa only [map_mul, Matrix.det_mul, eval_mul, Multiset.prod_map_mul] using
      congrArg₂ (· * ·) hP hQ

/-- Characteristic roots of a matrix power are the powers of the roots, retaining multiplicity. -/
theorem charpoly_pow_eq_prod_roots (M : Matrix (Fin d) (Fin d) K) (t : ℕ) :
    (M ^ t).charpoly = (M.charpoly.roots.map (fun z ↦ X - C (z ^ t))).prod := by
  apply Polynomial.funext
  intro z
  have h := det_aeval_eq_prod_roots M (C z - X ^ t)
  simpa [Matrix.eval_charpoly, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply,
    Pi.algebraMap_def, eval_multiset_prod, Multiset.map_map, Function.comp_def] using h

theorem roots_charpoly_pow (M : Matrix (Fin d) (Fin d) K) (t : ℕ) :
    (M ^ t).charpoly.roots = M.charpoly.roots.map (fun z ↦ z ^ t) := by
  rw [charpoly_pow_eq_prod_roots]
  have heq : M.charpoly.roots.map (fun z ↦ X - C (z ^ t)) =
      (M.charpoly.roots.map (fun z ↦ z ^ t)).map (fun z ↦ X - C z) := by
    simp only [Multiset.map_map, Function.comp_def]
  rw [heq, roots_multiset_prod_X_sub_C]

end Field

theorem max_one_pow {x : ℝ} (hx : 0 ≤ x) (t : ℕ) : max 1 (x ^ t) = (max 1 x) ^ t := by
  by_cases h : x ≤ 1
  · simp only [max_eq_left h, max_eq_left (pow_le_one₀ hx h), one_pow]
  · have h' : 1 ≤ x := (lt_of_not_ge h).le
    simp only [max_eq_right h', max_eq_right (one_le_pow₀ h')]

theorem mahlerMeasure_charpoly_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) :
    (M ^ t).charpoly.mahlerMeasure = M.charpoly.mahlerMeasure ^ t := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  simp only [Matrix.charpoly_monic, Monic.leadingCoeff, norm_one, one_mul]
  rw [roots_charpoly_pow]
  simp only [Multiset.map_map, Function.comp_def, norm_pow,
    max_one_pow (norm_nonneg _), Multiset.prod_map_pow]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

/-- Polynomial evaluation of a matrix commutes with a change of coefficient ring. -/
theorem map_matrix_aeval {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (M : Matrix (Fin d) (Fin d) R) (P : R[X]) :
    (aeval M P).map f = aeval (M.map f) (P.map f) := by
  have h : (algebraMap S (Matrix (Fin d) (Fin d) S)).comp f =
      (f.mapMatrix : Matrix (Fin d) (Fin d) R →+* Matrix (Fin d) (Fin d) S).comp
        (algebraMap R (Matrix (Fin d) (Fin d) R)) := by
    apply RingHom.ext
    intro a
    apply Matrix.ext
    intro i j
    simp [Matrix.algebraMap_eq_diagonal, RingHom.mapMatrix_apply, Matrix.diagonal_apply,
      Pi.algebraMap_def, apply_ite f]
  exact map_aeval_eq_aeval_map h P M

/-- Frobenius fixes the coefficients over the prime field. -/
theorem polynomial_expand_zmod {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) :
    expand (ZMod p) p P = P ^ p := by
  have hf : frobenius (ZMod p) p = RingHom.id _ := by
    ext a
    exact ZMod.pow_card a
  have h := map_frobenius_expand (R := ZMod p) p P
  simpa only [hf, Polynomial.map_id] using h

/-- Cayley--Hamilton and Frobenius annihilate the p-th power over the prime field. -/
theorem aeval_charpoly_pow_zmod {p d : ℕ} [hp : Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) (ZMod p)) : aeval (M ^ p) M.charpoly = 0 := by
  rw [← expand_aeval, polynomial_expand_zmod, map_pow, Matrix.aeval_self_charpoly,
    zero_pow hp.out.ne_zero]

/-- The integral determinant whose complex factorization supplies the prime contribution. -/
noncomputable def frobeniusDeterminant {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) : ℤ :=
  (aeval (M ^ p) M.charpoly).det

theorem prime_dvd_charpoly_pow_entry {p d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (p : ℤ) ∣ aeval (M ^ p) M.charpoly i j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have h : (aeval (M ^ p) M.charpoly).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [map_matrix_aeval, Matrix.map_pow, ← Matrix.charpoly_map]
    exact aeval_charpoly_pow_zmod _
  exact congrFun (congrFun h i) j

/-- The full degree, rather than just one factor of `p`, divides the determinant. -/
theorem prime_pow_dvd_frobeniusDeterminant {p d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) ℤ) : (p : ℤ) ^ d ∣ frobeniusDeterminant M p := by
  classical
  choose A hA using prime_dvd_charpoly_pow_entry (p := p) M
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of A
  have he : aeval (M ^ p) M.charpoly = (p : ℤ) • B := by
    apply Matrix.ext
    intro i j
    exact hA i j
  refine ⟨B.det, ?_⟩
  rw [frobeniusDeterminant, he, Matrix.det_smul, Fintype.card_fin]

theorem frobeniusDeterminant_eq_prod_roots {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) :
    (frobeniusDeterminant M p : K) =
      ((M.map (Int.castRingHom K)).charpoly.roots.map
        (fun z ↦ (M.map (Int.castRingHom K)).charpoly.eval (z ^ p))).prod := by
  have he : ((aeval (M ^ p) M.charpoly).det : K) =
      ((aeval (M ^ p) M.charpoly).map (Int.castRingHom K)).det :=
    (Int.castRingHom K).map_det _
  change ((aeval (M ^ p) M.charpoly).det : K) = _
  rw [he, map_matrix_aeval, Matrix.map_pow, ← Matrix.charpoly_map,
    det_aeval_eq_prod_roots, roots_charpoly_pow]
  simp only [Multiset.map_map, Function.comp_def]

/-- The prime contribution gives a quantitative lower bound whenever the determinant is nonzero. -/
theorem prime_pow_le_frobeniusDeterminant {p d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) ℤ) (hM : frobeniusDeterminant M p ≠ 0) :
    (p : ℝ) ^ d ≤ ‖(frobeniusDeterminant M p : ℂ)‖ := by
  have h := Int.natAbs_le_of_dvd_ne_zero (prime_pow_dvd_frobeniusDeterminant (p := p) M) hM
  simpa using (Nat.cast_le (α := ℝ)).mpr h

/-- Every monic integer polynomial is the characteristic polynomial of an integer matrix. -/
theorem exists_integer_matrix_charpoly (P : ℤ[X]) (hP : P.Monic) :
    ∃ M : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ, M.charpoly = P := by
  cases hd : P.natDegree with
  | zero =>
    refine ⟨0, ?_⟩
    rw [eq_one_of_monic_natDegree_zero hP hd]
    simp
  | succ d =>
    let c : Fin (d + 1) → ℤ := fun j ↦ -P.coeff j.val
    refine ⟨recurrenceCompanion c, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    rw [← Matrix.charpoly_map, map_recurrenceCompanion, charpoly_recurrenceCompanion]
    ext j
    rw [coeff_map]
    by_cases hj : j < d + 1
    · have h := coeff_recurrencePolynomial_lt (fun i ↦ (c i : ℚ)) ⟨j, hj⟩
      simpa [c] using h
    · by_cases he : j = d + 1
      · subst j
        rw [coeff_recurrencePolynomial_top]
        have htop := hP.coeff_natDegree
        rw [hd] at htop
        simp [htop]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega),
          coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- Raising all roots to a natural power preserves integrality, degree, and multiplicity.
Its Mahler measure is raised to that same power. -/
theorem exists_integer_root_power_polynomial (P : ℤ[X]) (hP : P.Monic) (t : ℕ) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      (Q.map (Int.castRingHom ℂ)).roots =
        (P.map (Int.castRingHom ℂ)).roots.map (fun z ↦ z ^ t) ∧
      (Q.map (Int.castRingHom ℂ)).mahlerMeasure =
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ t := by
  obtain ⟨M, hM⟩ := exists_integer_matrix_charpoly P hP
  refine ⟨(M ^ t).charpoly, (M ^ t).charpoly_monic, by simp, ?_, ?_⟩
  · rw [← Matrix.charpoly_map, Matrix.map_pow, roots_charpoly_pow,
      Matrix.charpoly_map, hM]
  · rw [← Matrix.charpoly_map, Matrix.map_pow, mahlerMeasure_charpoly_pow,
      Matrix.charpoly_map, hM]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

/-- A complete root enumeration, retaining multiplicity and including degree zero. -/
theorem exists_complex_root_enumeration (P : ℂ[X]) :
    ∃ u : Fin P.natDegree → ℂ, P.roots = univ.val.map u := by
  classical
  let e : Fin P.natDegree ≃ P.roots :=
    (Fintype.equivFinOfCardEq (by
      rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots])).symm
  refine ⟨fun i ↦ (e i : ℂ), ?_⟩
  have h := congrArg (fun s : Multiset P.roots ↦ s.map (fun z : P.roots ↦ (z : ℂ)))
    (Multiset.map_univ_val_equiv e)
  simpa only [Multiset.map_map, Function.comp_def, Multiset.map_univ_coe] using h.symm

theorem root_enumeration_injective {d : ℕ} (P : ℂ[X]) (hP : P.Separable)
    (u : Fin d → ℂ) (hu : P.roots = univ.val.map u) : Function.Injective u := by
  have h := Polynomial.nodup_roots hP
  rw [hu] at h
  exact fun i j he ↦ Multiset.inj_on_of_nodup_map h i (mem_univ i) j (mem_univ j) he

/-- A product of values of an integer polynomial at all roots of a monic
integer polynomial is an integer, with all root multiplicities retained. -/
theorem exists_integer_polynomial_root_product (P Q : ℤ[X]) (hP : P.Monic) :
    ∃ D : ℤ, (D : ℂ) = ((P.map (Int.castRingHom ℂ)).roots.map
      (fun z ↦ (Q.map (Int.castRingHom ℂ)).eval z)).prod := by
  obtain ⟨M, hM⟩ := exists_integer_matrix_charpoly P hP
  refine ⟨(aeval M Q).det, ?_⟩
  have he : ((aeval M Q).det : ℂ) =
      ((aeval M Q).map (Int.castRingHom ℂ)).det := (Int.castRingHom ℂ).map_det _
  rw [he, map_matrix_aeval, det_aeval_eq_prod_roots, Matrix.charpoly_map, hM]

theorem one_le_norm_integer_root_product (P Q : ℤ[X]) (hP : P.Monic)
    (hne : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots,
      (Q.map (Int.castRingHom ℂ)).eval z ≠ 0) :
    1 ≤ ‖((P.map (Int.castRingHom ℂ)).roots.map
      (fun z ↦ (Q.map (Int.castRingHom ℂ)).eval z)).prod‖ := by
  obtain ⟨D, hD⟩ := exists_integer_polynomial_root_product P Q hP
  have hn : D ≠ 0 := by
    intro he
    have hp : ((P.map (Int.castRingHom ℂ)).roots.map
        (fun z ↦ (Q.map (Int.castRingHom ℂ)).eval z)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp hz
      exact hne z hz he
    apply hp
    simpa only [he, Int.cast_zero] using hD.symm
  rw [← hD]
  have h := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  simpa only [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one] using
    (Nat.cast_le (α := ℝ)).mpr h

theorem prod_map_root_enumeration {d : ℕ} {M : Type*} [CommMonoid M]
    (u : Fin d → ℂ) (f : ℂ → M) :
    ((univ.val.map u).map f).prod = ∏ i, f (u i) := by
  rw [Multiset.map_map]
  rfl

/-- A finite enumeration of the roots of a monic polynomial gives its factorization. -/
theorem eq_prod_X_sub_C_of_roots {d : ℕ} (P : ℂ[X]) (hP : P.Monic)
    (u : Fin d → ℂ) (hu : P.roots = (univ.val.map u)) :
    P = ∏ i, (X - C (u i)) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP, hu,
    prod_map_root_enumeration]

/-- Evaluation of the derivative at a simple root is the product of its
differences from all the other roots. -/
theorem eval_derivative_prod_linear {d : ℕ} (u : Fin d → ℂ) (i : Fin d) :
    (∏ j, (X - C (u j))).derivative.eval (u i) =
      ∏ j ∈ univ.erase i, (u i - u j) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum]
  simp only [derivative_X_sub_C, mul_one, eval_prod,
    eval_sub, eval_X, eval_C]
  apply sum_eq_single i
  · intro j _ hji
    apply prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩)
    exact sub_self _
  · simp

/-- The product of all distinct-index differences in a simple integral root
set has norm at least one. This is the discriminant bound needed here. -/
theorem one_le_prod_norm_root_differences {d : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = (univ.val.map u))
    (hinj : Function.Injective u) :
    1 ≤ ∏ i, ∏ j ∈ univ.erase i, ‖u i - u j‖ := by
  classical
  have hfactor := eq_prod_X_sub_C_of_roots _ (hP.map _) u hu
  have hder (i : Fin d) : (P.derivative.map (Int.castRingHom ℂ)).eval (u i) =
      ∏ j ∈ univ.erase i, (u i - u j) := by
    rw [← derivative_map, hfactor, eval_derivative_prod_linear]
  have hn (i : Fin d) : (P.derivative.map (Int.castRingHom ℂ)).eval (u i) ≠ 0 := by
    rw [hder]
    exact prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr
      (fun he ↦ (mem_erase.mp hj).1 (hinj he).symm)
  have h := one_le_norm_integer_root_product P P.derivative hP (fun z hz ↦ by
    rw [hu] at hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact hn i)
  simpa only [hu, prod_map_root_enumeration, hder, norm_prod] using h

/-- The cross product between disjoint complete integral root sets also has
norm at least one. -/
theorem one_le_prod_norm_cross_differences {d e : ℕ} (P Q : ℤ[X])
    (hP : P.Monic) (hQ : Q.Monic) (u : Fin d → ℂ) (v : Fin e → ℂ)
    (hu : (P.map (Int.castRingHom ℂ)).roots = (univ.val.map u))
    (hv : (Q.map (Int.castRingHom ℂ)).roots = (univ.val.map v))
    (hdis : ∀ i j, u i ≠ v j) :
    1 ≤ ∏ i, ∏ j, ‖u i - v j‖ := by
  have hfactor := eq_prod_X_sub_C_of_roots _ (hQ.map _) v hv
  have he (i : Fin d) : (Q.map (Int.castRingHom ℂ)).eval (u i) =
      ∏ j, (u i - v j) := by simp only [hfactor, eval_prod, eval_sub, eval_X, eval_C]
  have h := one_le_norm_integer_root_product P Q hP (fun z hz ↦ by
    rw [hu] at hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    rw [he]
    exact prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hdis i j))
  simpa only [hu, prod_map_root_enumeration, he, norm_prod] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Algebraicity makes the orbit of an element under one automorphism periodic. -/
theorem exists_algEquiv_pow_fix (σ : L ≃ₐ[K] L) (x : L) (hx : IsIntegral K x) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
  let f : ℕ → (minpoly K x).rootSet L := fun n ↦
    ⟨(σ ^ n) x, (isConjRoot_iff_mem_minpoly_rootSet hx).mp
      (isConjRoot_of_algEquiv x (σ ^ n))⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : (σ ^ i) x = (σ ^ j) x := congrArg Subtype.val he
  have hcycle (a b : ℕ) (hab : a < b) (heq : (σ ^ a) x = (σ ^ b) x) :
      ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have hb : b = a + (b - a) := by omega
    rw [hb, pow_add, AlgEquiv.mul_apply] at heq
    exact (σ ^ a).injective heq.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact hcycle i j h he'
  · exact hcycle j i h he'.symm

/-- A nonzero element which is not a root of unity has distinct natural powers. -/
theorem pow_injective_of_not_rootOfUnity {x : L} (hx : x ≠ 0)
    (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) : Function.Injective (fun m : ℕ ↦ x ^ m) := by
  let u : Lˣ := Units.mk0 x hx
  have hu : ¬IsOfFinOrder u := by
    intro h
    obtain ⟨m, hm, he⟩ := h.exists_pow_eq_one
    apply hroot m hm
    exact congrArg (fun v : Lˣ ↦ (v : L)) he
  have hinj := injective_pow_iff_not_isOfFinOrder.mpr hu
  intro i j he
  apply hinj
  apply Units.ext
  exact he

/-- The equality of conjugate powers iterates with both exponents. -/
theorem algEquiv_pow_relation (σ : L ≃ₐ[K] L) (x : L) {r s : ℕ}
    (h : x ^ r = (σ x) ^ s) (m : ℕ) : (σ ^ m) x ^ (s ^ m) = x ^ (r ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he := congrArg (fun y ↦ (σ ^ m) y) h
    rw [map_pow, map_pow, ← AlgEquiv.mul_apply, ← pow_succ] at he
    calc
      (σ ^ (m + 1)) x ^ (s ^ (m + 1)) = ((σ ^ (m + 1)) x ^ s) ^ (s ^ m) := by
        rw [← pow_mul]
        congr 1
        exact pow_succ' s m
      _ = ((σ ^ m) x ^ r) ^ (s ^ m) := by rw [he]
      _ = ((σ ^ m) x ^ (s ^ m)) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm r]
      _ = x ^ (r ^ (m + 1)) := by rw [ih, ← pow_mul, pow_succ]

/-- In a normal algebraic extension, unequal powers of non-torsion conjugates are distinct. -/
theorem conjugate_pow_eq_imp_exponents_eq [Normal K L] {x y : L}
    (hx : x ≠ 0) (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (hconj : IsConjRoot K x y) {r s : ℕ} (he : x ^ r = y ^ s) : r = s := by
  obtain ⟨σ, hσ⟩ := hconj.symm.exists_algEquiv
  obtain ⟨m, hm, hfix⟩ := exists_algEquiv_pow_fix σ x (Algebra.IsIntegral.isIntegral x)
  have hrel := algEquiv_pow_relation σ x (by rwa [hσ]) m
  rw [hfix] at hrel
  exact (Nat.pow_left_injective hm.ne'
    (pow_injective_of_not_rootOfUnity hx hroot hrel)).symm

/-- The exclusion of roots of unity propagates to every conjugate. -/
theorem conjugate_not_rootOfUnity [Normal K L] {x y : L}
    (hconj : IsConjRoot K x y) (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) :
    ∀ m : ℕ, 0 < m → y ^ m ≠ 1 := by
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  intro m hm he
  apply hroot m hm
  have h := congrArg σ he
  simpa only [map_pow, map_one, hσ] using h

/-- The same distinctness theorem in an algebraically closed ambient field,
which may also contain transcendental elements, such as the complex numbers. -/
theorem conjugate_pow_eq_imp_exponents_eq_algClosed [IsAlgClosed L] {x y : L}
    (hint : IsIntegral K x) (hx : x ≠ 0)
    (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (hconj : IsConjRoot K x y) {r s : ℕ} (he : x ^ r = y ^ s) : r = s := by
  let a : algebraicClosure K L := ⟨x, hint⟩
  let b : algebraicClosure K L := ⟨y, hconj.isIntegral hint⟩
  have hc : IsConjRoot K a b :=
    (isConjRoot_algHom_iff (algebraicClosure K L).val).mp hconj
  apply conjugate_pow_eq_imp_exponents_eq (x := a) (y := b) (K := K)
    (fun h ↦ hx (congrArg Subtype.val h))
    (fun m hm h ↦ hroot m hm (congrArg Subtype.val h)) hc
  exact Subtype.ext he

theorem conjugate_not_rootOfUnity_algClosed [IsAlgClosed L] {x y : L}
    (hint : IsIntegral K x) (hconj : IsConjRoot K x y)
    (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) :
    ∀ m : ℕ, 0 < m → y ^ m ≠ 1 := by
  let a : algebraicClosure K L := ⟨x, hint⟩
  let b : algebraicClosure K L := ⟨y, hconj.isIntegral hint⟩
  have hc : IsConjRoot K a b :=
    (isConjRoot_algHom_iff (algebraicClosure K L).val).mp hconj
  intro m hm he
  apply conjugate_not_rootOfUnity hc
    (fun m hm h ↦ hroot m hm (congrArg Subtype.val h)) m hm
  exact Subtype.ext he

theorem aeval_pow_ne_zero_of_irreducible_algClosed [IsAlgClosed L]
    (P : K[X]) (hP : P.Monic) (hirr : Irreducible P) {x : L} (hx : x ≠ 0)
    (hzero : aeval x P = 0) (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    {p : ℕ} (hp : p ≠ 1) : aeval (x ^ p) P ≠ 0 := by
  intro he
  have hc : IsConjRoot K x (x ^ p) := by
    rw [isConjRoot_def, ← minpoly.eq_of_irreducible_of_monic hirr hzero hP,
      ← minpoly.eq_of_irreducible_of_monic hirr he hP]
  apply hp
  exact conjugate_pow_eq_imp_exponents_eq_algClosed ⟨P, hP, hzero⟩ hx hroot hc
    (by rw [pow_one])

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset Polynomial

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K]

/-- Two coprime powers distinguish nonzero elements. -/
theorem eq_of_coprime_powers {x y : K} (hy : y ≠ 0) {a b : ℕ}
    (hab : a.Coprime b) (ha : x ^ a = y ^ a) (hb : x ^ b = y ^ b) : x = y := by
  have hpa : (x / y) ^ a = 1 := by rw [div_pow, ha, div_self (pow_ne_zero _ hy)]
  have hpb : (x / y) ^ b = 1 := by rw [div_pow, hb, div_self (pow_ne_zero _ hy)]
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpa) (orderOf_dvd_of_pow_eq_one hpb)
  rw [hab.gcd_eq_one] at hd
  exact (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))

/-- If every value has a distinct partner, the image has at most half the
cardinality of the original finite set. -/
theorem two_mul_card_image_le_of_partners {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β)
    (hpartner : ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ f y = f x) :
    2 * (S.image f).card ≤ S.card := by
  classical
  calc
    _ = ∑ z ∈ S.image f, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ S.image f, (S.filter (fun x ↦ f x = z)).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨y, hy, hyx, he⟩ := hpartner x hx
      exact one_lt_card.mpr ⟨y, mem_filter.mpr ⟨hy, he⟩, x,
        mem_filter.mpr ⟨hx, rfl⟩, hyx⟩
    _ = _ := (card_eq_sum_card_image f S).symm

/-- Each pairwise coprime collision exponent forces another factor of two
in the number of elements. No algebraicity or irreducibility is used here. -/
theorem two_pow_card_le_of_power_partners (B : Finset ℕ) (S : Finset K)
    (hS : S.Nonempty) (hzero : ∀ x ∈ S, x ≠ 0)
    (hcop : (B : Set ℕ).Pairwise Nat.Coprime)
    (hpartner : ∀ p ∈ B, ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ y ^ p = x ^ p) :
    2 ^ B.card ≤ S.card := by
  classical
  induction B using Finset.induction_on generalizing S with
  | empty => simpa using card_pos.mpr hS
  | @insert p B hp ih =>
    let T := S.image (fun x ↦ x ^ p)
    have hT : T.Nonempty := hS.image _
    have hTzero : ∀ z ∈ T, z ≠ 0 := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact pow_ne_zero _ (hzero x hx)
    have hBcop : (B : Set ℕ).Pairwise Nat.Coprime := hcop.mono (subset_insert _ _)
    have hTpartner : ∀ q ∈ B, ∀ z ∈ T, ∃ w ∈ T, w ≠ z ∧ w ^ q = z ^ q := by
      intro q hq z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨y, hy, hyx, hpow⟩ := hpartner q (mem_insert_of_mem hq) x hx
      refine ⟨y ^ p, mem_image_of_mem _ hy, ?_, ?_⟩
      · intro he
        exact hyx (eq_of_coprime_powers (hzero x hx)
          (hcop (mem_insert_self _ _) (mem_insert_of_mem hq) (fun he ↦ hp (he ▸ hq)))
          he hpow)
      · calc
          (y ^ p) ^ q = (y ^ q) ^ p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ = (x ^ q) ^ p := by rw [hpow]
          _ = (x ^ p) ^ q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hsmall := ih T hT hTzero hBcop hTpartner
    have hhalf := two_mul_card_image_le_of_partners S (fun x ↦ x ^ p)
      (hpartner p (mem_insert_self _ _))
    rw [card_insert_of_notMem hp, pow_succ]
    dsimp only [T] at hsmall
    omega

/-- For an irreducible polynomial, one collision under a power propagates
to a collision partner for every root. -/
theorem power_partners_of_not_injOn_rootSet {L : Type*} [Field L] [Algebra K L]
    [IsAlgClosed L] (P : K[X]) (hP : P.Monic) (hirr : Irreducible P) (p : ℕ)
    (hbad : ¬Set.InjOn (fun z : L ↦ z ^ p) (P.rootSet L)) :
    ∀ x ∈ P.rootSet L, ∃ y ∈ P.rootSet L, y ≠ x ∧ y ^ p = x ^ p := by
  classical
  simp only [Set.InjOn] at hbad
  push Not at hbad
  obtain ⟨a, ha, b, hb, hpow, hab⟩ := hbad
  intro x hx
  have ha0 := hP.mem_rootSet.mp ha
  have hb0 := hP.mem_rootSet.mp hb
  have hx0 := hP.mem_rootSet.mp hx
  let A : algebraicClosure K L := ⟨a, ⟨P, hP, ha0⟩⟩
  let B : algebraicClosure K L := ⟨b, ⟨P, hP, hb0⟩⟩
  let X : algebraicClosure K L := ⟨x, ⟨P, hP, hx0⟩⟩
  have hc : IsConjRoot K X A := by
    apply (isConjRoot_algHom_iff (algebraicClosure K L).val).mp
    change IsConjRoot K x a
    rw [isConjRoot_def, ← minpoly.eq_of_irreducible_of_monic hirr hx0 hP,
      ← minpoly.eq_of_irreducible_of_monic hirr ha0 hP]
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  refine ⟨(σ B : L), ?_, ?_, ?_⟩
  · apply hP.mem_rootSet.mpr
    have hB : aeval B P = 0 := by
      apply (algebraicClosure K L).val.injective
      rw [map_zero]
      change (algebraicClosure K L).val (aeval B P) = 0
      rw [← aeval_algHom_apply (algebraicClosure K L).val B P]
      exact hb0
    have hσB : aeval (σ B) P = 0 := by rw [aeval_algHom_apply, hB, map_zero]
    simpa only [map_zero, ← aeval_algHom_apply, IntermediateField.coe_val] using
      congrArg (algebraicClosure K L).val hσB
  · intro he
    apply hab
    have he' : σ B = σ A := Subtype.ext (he.trans (congrArg Subtype.val hσ).symm)
    exact (congrArg Subtype.val (σ.injective he')).symm
  · have he : B ^ p = A ^ p := Subtype.ext hpow.symm
    have h := congrArg σ he
    rw [map_pow, map_pow, hσ] at h
    exact congrArg Subtype.val h

/-- A degree-`d` irreducible polynomial with nonzero constant coefficient
has at most `log₂ d` exceptional primes, expressed without rounding or logs. -/
theorem two_pow_card_exceptional_primes_le_natDegree {L : Type*} [Field L] [Algebra K L]
    [IsAlgClosed L] (P : K[X]) (hP : P.Monic) (hirr : Irreducible P)
    (hzero : P.coeff 0 ≠ 0) (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime)
    (hbad : ∀ p ∈ B, ¬Set.InjOn (fun z : L ↦ z ^ p) (P.rootSet L)) :
    2 ^ B.card ≤ P.natDegree := by
  classical
  let S := (P.aroots L).toFinset
  have hmem (x : L) : x ∈ S ↔ x ∈ P.rootSet L := Iff.rfl
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L P (degree_pos_of_irreducible hirr).ne'
    exact ⟨x, (hmem x).mpr (hP.mem_rootSet.mpr hx)⟩
  have hSzero (x : L) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    subst x
    have h := hP.mem_rootSet.mp ((hmem 0).mp hx)
    rw [← coeff_zero_eq_aeval_zero'] at h
    exact hzero ((algebraMap K L).injective (by simpa only [map_zero] using h))
  have hcop : (B : Set ℕ).Pairwise Nat.Coprime := by
    intro p hpB q hqB hpq
    exact (Nat.coprime_primes (hp p hpB) (hp q hqB)).mpr hpq
  have hpartner : ∀ p ∈ B, ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ y ^ p = x ^ p := by
    intro p hpB x hx
    obtain ⟨y, hy, hyx, he⟩ :=
      power_partners_of_not_injOn_rootSet P hP hirr p (hbad p hpB) x ((hmem x).mp hx)
    exact ⟨y, (hmem y).mpr hy, hyx, he⟩
  apply (two_pow_card_le_of_power_partners B S hS hSzero hcop hpartner).trans
  exact (Multiset.toFinset_card_le _).trans P.card_roots_map_le_natDegree

/-- The number of discarded primes in any finite collection is logarithmic
in the degree. -/
theorem card_exceptional_primes_le_log {L : Type*} [Field L] [Algebra K L]
    [IsAlgClosed L] (P : K[X]) (hP : P.Monic) (hirr : Irreducible P)
    (hzero : P.coeff 0 ≠ 0) (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime)
    (hbad : ∀ p ∈ B, ¬Set.InjOn (fun z : L ↦ z ^ p) (P.rootSet L)) :
    B.card ≤ Nat.log 2 P.natDegree :=
  Nat.le_log_of_pow_le (by decide)
    (two_pow_card_exceptional_primes_le_natDegree P hP hirr hzero B hp hbad)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Module

theorem norm_det_le_prod_column_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.det‖ ≤ ∏ j, Real.sqrt (∑ i, ‖M i j‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have h := norm_orthonormalBasis_det_le b v
  have hm : b.toBasis.toMatrix v = M := rfl
  rw [Basis.det_apply, hm] at h
  simpa only [EuclideanSpace.norm_eq] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Finset

theorem norm_det_sq_le_prod_row_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖M i j‖ ^ 2 := by
  have h := norm_det_le_prod_column_norm M.transpose
  rw [det_transpose] at h
  have hp : 0 ≤ ∏ j, Real.sqrt (∑ i, ‖M.transpose i j‖ ^ 2) :=
    prod_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  have hs := (sq_le_sq₀ (norm_nonneg M.det) hp).mpr h
  simpa only [← prod_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
    transpose_apply] using hs

theorem norm_confluentVandermonde_entry_le (u : ℕ → ℂ) {n : ℕ} (i j : Fin n) :
    ‖confluentVandermonde u n i j‖ ≤
      (n : ℝ) ^ earlierMultiplicity u (u i.val) i.val * (max 1 ‖u i.val‖) ^ n := by
  rw [confluentVandermonde_apply, norm_mul, Complex.norm_natCast, norm_pow]
  have hchoose : (j.val.choose (earlierMultiplicity u (u i.val) i.val) : ℝ) ≤
      (n : ℝ) ^ earlierMultiplicity u (u i.val) i.val := by
    exact_mod_cast (Nat.choose_le_pow j.val _).trans (Nat.pow_le_pow_left j.isLt.le _)
  have hpower : ‖u i.val‖ ^ (j.val - earlierMultiplicity u (u i.val) i.val) ≤
      (max 1 ‖u i.val‖) ^ n := by
    calc
      _ ≤ (max 1 ‖u i.val‖) ^ (j.val - earlierMultiplicity u (u i.val) i.val) := by
        gcongr
        exact le_max_right _ _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  exact mul_le_mul hchoose hpower (by positivity) (by positivity)

/-- A uniform Hadamard estimate retaining the exact derivative-order cost. -/
theorem norm_det_confluentVandermonde_sq_le (u : ℕ → ℂ) (n : ℕ) :
    ‖(confluentVandermonde u n).det‖ ^ 2 ≤
      (n : ℝ) ^ (n + 2 * ∑ i : Fin n, earlierMultiplicity u (u i.val) i.val) *
        (∏ i : Fin n, max 1 ‖u i.val‖) ^ (2 * n) := by
  have hrow (i : Fin n) : (∑ j : Fin n, ‖confluentVandermonde u n i j‖ ^ 2) ≤
      (n : ℝ) * ((n : ℝ) ^ earlierMultiplicity u (u i.val) i.val *
        (max 1 ‖u i.val‖) ^ n) ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin n, ((n : ℝ) ^ earlierMultiplicity u (u i.val) i.val *
          (max 1 ‖u i.val‖) ^ n) ^ 2 := by
        apply sum_le_sum
        intro j _
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          (norm_confluentVandermonde_entry_le u i j)
      _ = _ := by simp
  apply (norm_det_sq_le_prod_row_sq _).trans
  calc
    _ ≤ ∏ i : Fin n, (n : ℝ) * ((n : ℝ) ^ earlierMultiplicity u (u i.val) i.val *
        (max 1 ‖u i.val‖) ^ n) ^ 2 :=
      prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (fun i _ ↦ hrow i)
    _ = _ := by
      simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow,
        prod_pow_eq_pow_sum, mul_pow, ← pow_mul]
      rw [Nat.mul_comm 2 (∑ i : Fin n, earlierMultiplicity u (u i.val) i.val),
        Nat.mul_comm 2 n, pow_add]
      rw [← sum_mul]
      ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

/-- Equal nodes contribute one to the confluent product, since derivatives
replace their zero differences. -/
noncomputable def confluentPairNorm (x y : ℂ) : ℝ := if x = y then 1 else ‖x - y‖

theorem confluentPairNorm_symm (x y : ℂ) : confluentPairNorm x y = confluentPairNorm y x := by
  classical
  simp only [confluentPairNorm, eq_comm, norm_sub_rev]

theorem norm_det_confluentVandermonde_eq_lower_product (u : ℕ → ℂ) (n : ℕ) :
    ‖(confluentVandermonde u n).det‖ =
      ∏ j : Fin n, ∏ i : Fin n, if i < j then confluentPairNorm (u i.val) (u j.val) else 1 := by
  classical
  rw [det_confluentVandermonde, norm_prod]
  apply prod_congr rfl
  intro j _
  rw [norm_prod, prod_filter]
  have he (i : ℕ) : (if u i ≠ u j.val then ‖u j.val - u i‖ else 1) =
      confluentPairNorm (u i) (u j.val) := by
    by_cases h : u i = u j.val <;> simp [confluentPairNorm, h, norm_sub_rev]
  simp_rw [he]
  exact prod_range_eq_prod_fin_lt _ j

/-- The square of the determinant norm is a product over all ordered pairs. -/
theorem norm_det_confluentVandermonde_sq_eq_product (u : ℕ → ℂ) (n : ℕ) :
    ‖(confluentVandermonde u n).det‖ ^ 2 =
      ∏ i : Fin n, ∏ j : Fin n, confluentPairNorm (u i.val) (u j.val) := by
  rw [norm_det_confluentVandermonde_eq_lower_product]
  have h := prod_symmetric_eq_diagonal_mul_lower_sq
    (fun i j : Fin n ↦ confluentPairNorm (u i.val) (u j.val))
    (fun i j ↦ confluentPairNorm_symm _ _)
  simpa only [confluentPairNorm, ite_true, prod_const_one, one_mul] using h.symm

/-- Exact Hadamard dimension cost, counted as ordered pairs of equal nodes. -/
theorem confluent_dimension_cost_eq_equal_pairs (u : ℕ → ℂ) (n : ℕ) :
    n + 2 * ∑ i : Fin n, earlierMultiplicity u (u i.val) i.val =
      ∑ i : Fin n, ∑ j : Fin n, if u i.val = u j.val then 1 else 0 := by
  classical
  have hm (j : Fin n) : earlierMultiplicity u (u j.val) j.val =
      ∑ i : Fin n, if i < j then (if u i.val = u j.val then 1 else 0) else 0 := by
    rw [earlierMultiplicity, card_eq_sum_ones, sum_filter]
    exact sum_range_eq_sum_fin_lt _ j
  have h := sum_symmetric_eq_diagonal_add_twice_lower
    (fun i j : Fin n ↦ if u i.val = u j.val then (1 : ℕ) else 0)
    (fun i j ↦ by simp only [eq_comm])
  simpa only [ite_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, ← hm] using h.symm

/-- Regroup the determinant into complete root families using any enumeration. -/
theorem norm_det_confluentVandermonde_sq_eq_groups {G I : Type*} [Fintype G] [Fintype I]
    {n : ℕ} (e : Fin n ≃ G × I) (u : ℕ → ℂ) (v : G → I → ℂ)
    (hu : ∀ a : Fin n, u a.val = v (e a).1 (e a).2) :
    ‖(confluentVandermonde u n).det‖ ^ 2 =
      ∏ g, ∏ h, ∏ i, ∏ j, confluentPairNorm (v g i) (v h j) := by
  rw [norm_det_confluentVandermonde_sq_eq_product]
  calc
    _ = ∏ a : G × I, ∏ b : G × I, confluentPairNorm (v a.1 a.2) (v b.1 b.2) := by
      apply Fintype.prod_equiv e
      intro a
      apply Fintype.prod_equiv e
      intro b
      simp only [hu]
    _ = _ := by
      simp only [Fintype.prod_prod_type]
      apply prod_congr rfl
      intro g _
      rw [prod_comm]

/-- Every complete root-pair factor may now be bounded independently. -/
theorem le_norm_det_confluentVandermonde_sq_of_groups {G I : Type*}
    [Fintype G] [Fintype I] {n : ℕ} (e : Fin n ≃ G × I) (u : ℕ → ℂ)
    (v : G → I → ℂ) (hu : ∀ a : Fin n, u a.val = v (e a).1 (e a).2)
    (b : G → G → ℝ) (hb : ∀ g h, 0 ≤ b g h)
    (hle : ∀ g h, b g h ≤ ∏ i, ∏ j, confluentPairNorm (v g i) (v h j)) :
    (∏ g, ∏ h, b g h) ≤ ‖(confluentVandermonde u n).det‖ ^ 2 := by
  rw [norm_det_confluentVandermonde_sq_eq_groups e u v hu]
  exact prod_le_prod₀ (fun g _ ↦ prod_nonneg fun h _ ↦ hb g h)
    (fun g _ ↦ prod_le_prod₀ (fun h _ ↦ hb g h) (fun h _ ↦ hle g h))

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]

theorem frobeniusDeterminant_ne_zero_of_irreducible {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hirr : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    {x : L} (hx : x ≠ 0)
    (hzero : aeval x (M.charpoly.map (Int.castRingHom ℚ)) = 0)
    (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) {p : ℕ} (hp : p ≠ 1) :
    frobeniusDeterminant M p ≠ 0 := by
  let P := M.charpoly.map (Int.castRingHom ℚ)
  let N := M.map (Int.castRingHom L)
  have hP : P.Monic := M.charpoly_monic.map _
  have hpoly : N.charpoly = P.map (algebraMap ℚ L) := by
    dsimp only [N, P]
    rw [Matrix.charpoly_map, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hprod : (N.charpoly.roots.map (fun z ↦ N.charpoly.eval (z ^ p))).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro ha
    obtain ⟨z, hz, hzpow⟩ := Multiset.mem_map.mp ha
    have hz0 : aeval z P = 0 := by
      rw [← eval_map_algebraMap, ← hpoly]
      exact isRoot_of_mem_roots hz
    have hc : IsConjRoot ℚ x z := by
      rw [isConjRoot_def, ← minpoly.eq_of_irreducible_of_monic hirr hzero hP,
        ← minpoly.eq_of_irreducible_of_monic hirr hz0 hP]
    have hzne : z ≠ 0 := by
      intro he
      subst z
      exact hx (isConjRoot_zero_iff_eq_zero'.mp hc)
    apply aeval_pow_ne_zero_of_irreducible_algClosed P hP hirr hzne hz0
      (conjugate_not_rootOfUnity_algClosed ⟨P, hP, hzero⟩ hc hroot) hp
    rw [← eval_map_algebraMap, ← hpoly]
    exact hzpow
  intro he
  apply hprod
  have hc := frobeniusDeterminant_eq_prod_roots (K := L) M p
  rw [he, Int.cast_zero] at hc
  exact hc.symm

/-- The quantitative prime contribution for an arbitrary irreducible monic integer polynomial. -/
theorem prime_pow_le_polynomial_root_product (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    {x : L} (hx : x ≠ 0)
    (hzero : aeval x (P.map (Int.castRingHom ℚ)) = 0)
    (hroot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) {p : ℕ} [hp : Fact p.Prime] :
    (p : ℝ) ^ P.natDegree ≤
      ‖((P.map (Int.castRingHom ℂ)).roots.map
        (fun z ↦ (P.map (Int.castRingHom ℂ)).eval (z ^ p))).prod‖ := by
  obtain ⟨M, hM⟩ := exists_integer_matrix_charpoly P hP
  have hn := frobeniusDeterminant_ne_zero_of_irreducible M (by rwa [hM]) hx
    (by rwa [hM]) hroot hp.out.ne_one
  have h := prime_pow_le_frobeniusDeterminant (p := p) M hn
  rw [frobeniusDeterminant_eq_prod_roots] at h
  simpa only [Matrix.charpoly_map, hM] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem eval_integer_map_eq_rat_aeval (P : ℤ[X]) (z : ℂ) :
    (P.map (Int.castRingHom ℂ)).eval z = aeval z (P.map (Int.castRingHom ℚ)) := by
  rw [← eval_map_algebraMap, Polynomial.map_map]
  congr 2

/-- Roots of an irreducible integer polynomial are conjugate over the rationals. -/
theorem integer_roots_isConjRoot (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) {x y : ℂ}
    (hx : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hy : (P.map (Int.castRingHom ℂ)).IsRoot y) : IsConjRoot ℚ x y := by
  rw [IsRoot.def, eval_integer_map_eq_rat_aeval] at hx hy
  rw [isConjRoot_def, ← minpoly.eq_of_irreducible_of_monic hirr hx (hP.map _),
    ← minpoly.eq_of_irreducible_of_monic hirr hy (hP.map _)]

/-- Nonzero, non-torsion behavior propagates throughout a complete root set. -/
theorem integer_root_non_torsion (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) {x y : ℂ}
    (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (hy0 : (P.map (Int.castRingHom ℂ)).IsRoot y) :
    y ≠ 0 ∧ ∀ m : ℕ, 0 < m → y ^ m ≠ 1 := by
  have hc := integer_roots_isConjRoot P hP hirr hx0 hy0
  refine ⟨?_, conjugate_not_rootOfUnity_algClosed ?_ hc hnot⟩
  · intro he
    subst y
    exact hx (isConjRoot_zero_iff_eq_zero'.mp hc)
  · exact ⟨P.map (Int.castRingHom ℚ), hP.map _,
      (eval_integer_map_eq_rat_aeval P x).symm.trans hx0⟩

theorem integer_root_powers_distinct (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) {x a b : ℂ}
    (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (ha : (P.map (Int.castRingHom ℂ)).IsRoot a)
    (hb : (P.map (Int.castRingHom ℂ)).IsRoot b) {r s : ℕ} (hrs : r ≠ s) :
    a ^ r ≠ b ^ s := by
  obtain ⟨ha0, hant⟩ := integer_root_non_torsion P hP hirr hx hx0 hnot ha
  intro he
  apply hrs
  exact conjugate_pow_eq_imp_exponents_eq_algClosed
    ⟨P.map (Int.castRingHom ℚ), hP.map _,
      (eval_integer_map_eq_rat_aeval P a).symm.trans ha⟩
    ha0 hant (integer_roots_isConjRoot P hP hirr ha hb) he

/-- Pair products within a simple complete root family are discriminant factors. -/
theorem one_le_confluentPairNorm_self {d : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (hinj : Function.Injective u) :
    1 ≤ ∏ i, ∏ j, confluentPairNorm (u i) (u j) := by
  classical
  have he (i : Fin d) : (∏ j, confluentPairNorm (u i) (u j)) =
      ∏ j ∈ univ.erase i, ‖u i - u j‖ := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [confluentPairNorm, ite_true, mul_one]
    apply prod_congr rfl
    intro j hj
    exact ite_eq_right (fun h ↦ (mem_erase.mp hj).1 (hinj h).symm)
  simpa only [he] using one_le_prod_norm_root_differences P hP u hu hinj

theorem one_le_confluentPairNorm_cross {d e : ℕ} (P Q : ℤ[X])
    (hP : P.Monic) (hQ : Q.Monic) (u : Fin d → ℂ) (v : Fin e → ℂ)
    (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (hv : (Q.map (Int.castRingHom ℂ)).roots = univ.val.map v)
    (hdis : ∀ i j, u i ≠ v j) :
    1 ≤ ∏ i, ∏ j, confluentPairNorm (u i) (v j) := by
  classical
  simpa only [confluentPairNorm, ite_eq_right (hdis _ _)] using
    one_le_prod_norm_cross_differences P Q hP hQ u v hu hv hdis

theorem prime_pow_le_confluentPairNorm_root_power {d : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) {p : ℕ} [hp : Fact p.Prime] :
    (p : ℝ) ^ P.natDegree ≤ ∏ i, ∏ j, confluentPairNorm (u i) (u j ^ p) := by
  classical
  have hmem (i : Fin d) : (P.map (Int.castRingHom ℂ)).IsRoot (u i) := by
    apply isRoot_of_mem_roots
    rw [hu]
    exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hdis (i j : Fin d) : u i ≠ u j ^ p := by
    simpa only [pow_one] using integer_root_powers_distinct P hP hirr hx hx0 hnot
      (hmem i) (hmem j) hp.out.ne_one.symm
  have h := prime_pow_le_polynomial_root_product P hP hirr hx
    ((eval_integer_map_eq_rat_aeval P x).symm.trans hx0) hnot (p := p)
  have hfactor := eq_prod_X_sub_C_of_roots _ (hP.map _) u hu
  rw [hu, prod_map_root_enumeration, norm_prod] at h
  simp only [hfactor, eval_prod, eval_sub, eval_X, eval_C, norm_prod] at h
  rw [prod_comm] at h
  simpa only [confluentPairNorm, ite_eq_right (hdis _ _), norm_sub_rev] using h

/-- Root families in the determinant: `k` base copies and `s` prime powers. -/
def heightRootFamily {d k s : ℕ} (u : Fin d → ℂ) (p : Fin s → ℕ) :
    Fin k ⊕ Fin s → Fin d → ℂ := Sum.elim (fun _ ↦ u) (fun a i ↦ u i ^ p a)

/-- A powered family is still the complete root set of a monic integer polynomial. -/
theorem exists_integer_powered_root_family {d : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u) (t : ℕ) :
    ∃ Q : ℤ[X], Q.Monic ∧
      (Q.map (Int.castRingHom ℂ)).roots = univ.val.map (fun i ↦ u i ^ t) := by
  obtain ⟨Q, hQ, _, hroots, _⟩ := exists_integer_root_power_polynomial P hP t
  refine ⟨Q, hQ, ?_⟩
  simpa only [hu, Multiset.map_map, Function.comp_def] using hroots

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

/-- The guaranteed factor for an ordered pair of root families. -/
def heightFamilyLower {k s : ℕ} (p : Fin s → ℕ) (d : ℕ) :
    (Fin k ⊕ Fin s) → (Fin k ⊕ Fin s) → ℝ
  | .inl _, .inl _ => 1
  | .inl _, .inr b => (p b : ℝ) ^ d
  | .inr a, .inl _ => (p a : ℝ) ^ d
  | .inr _, .inr _ => 1

theorem prod_heightFamilyLower {k s : ℕ} (p : Fin s → ℕ) (d : ℕ) :
    (∏ g : Fin k ⊕ Fin s, ∏ h : Fin k ⊕ Fin s, heightFamilyLower p d g h) =
      (∏ a, (p a : ℝ)) ^ (2 * k * d) := by
  simp only [Fintype.prod_sum_type, heightFamilyLower, prod_const_one, one_mul, mul_one,
    prod_const, card_univ, Fintype.card_fin, prod_pow, ← pow_mul]
  rw [← pow_add]
  congr 1
  ring

/-- All cross factors in the height determinant, including those between
two auxiliary prime-power families, are controlled arithmetically. -/
theorem heightFamilyLower_le_pair_product {d k s : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (hinj : Function.Injective u) (p : Fin s → ℕ) (hp : ∀ a, (p a).Prime)
    (hpinj : Function.Injective p) (hpowinj : ∀ a, Function.Injective (fun i ↦ u i ^ p a))
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) (g h : Fin k ⊕ Fin s) :
    heightFamilyLower p P.natDegree g h ≤
      ∏ i, ∏ j, confluentPairNorm (heightRootFamily u p g i) (heightRootFamily u p h j) := by
  have hmem (i : Fin d) : (P.map (Int.castRingHom ℂ)).IsRoot (u i) := by
    apply isRoot_of_mem_roots
    rw [hu]
    exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
  cases g with
  | inl a =>
    cases h with
    | inl b => exact one_le_confluentPairNorm_self P hP u hu hinj
    | inr b =>
      have : Fact (p b).Prime := ⟨hp b⟩
      exact prime_pow_le_confluentPairNorm_root_power P hP hirr u hu hx hx0 hnot
  | inr a =>
    cases h with
    | inl b =>
      have : Fact (p a).Prime := ⟨hp a⟩
      have he := prime_pow_le_confluentPairNorm_root_power P hP hirr u hu hx hx0 hnot
        (p := p a)
      rw [prod_comm] at he
      simpa only [heightFamilyLower, heightRootFamily, Sum.elim_inl, Sum.elim_inr,
        confluentPairNorm_symm] using he
    | inr b =>
      obtain ⟨Q, hQ, hQr⟩ := exists_integer_powered_root_family P hP u hu (p a)
      by_cases hab : a = b
      · subst b
        exact one_le_confluentPairNorm_self Q hQ _ hQr (hpowinj a)
      · obtain ⟨R, hR, hRr⟩ := exists_integer_powered_root_family P hP u hu (p b)
        apply one_le_confluentPairNorm_cross Q R hQ hR _ _ hQr hRr
        intro i j
        exact integer_root_powers_distinct P hP hirr hx hx0 hnot (hmem i) (hmem j)
          (fun h ↦ hab (hpinj h))

/-- The complete prime gain in the confluent determinant. No discriminant
estimate beyond the nonzero-integer bound is assumed. -/
theorem prime_product_le_confluent_det_sq {d k s n : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (hinj : Function.Injective u) (p : Fin s → ℕ) (hp : ∀ a, (p a).Prime)
    (hpinj : Function.Injective p) (hpowinj : ∀ a, Function.Injective (fun i ↦ u i ^ p a))
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (e : Fin n ≃ (Fin k ⊕ Fin s) × Fin d) (w : ℕ → ℂ)
    (hw : ∀ a : Fin n, w a.val = heightRootFamily u p (e a).1 (e a).2) :
    (∏ a, (p a : ℝ)) ^ (2 * k * P.natDegree) ≤
      ‖(confluentVandermonde w n).det‖ ^ 2 := by
  rw [← prod_heightFamilyLower (k := k)]
  apply le_norm_det_confluentVandermonde_sq_of_groups e w (heightRootFamily u p) hw
    (heightFamilyLower p P.natDegree)
  · intro g h
    cases g <;> cases h <;> simp only [heightFamilyLower] <;> positivity
  · exact heightFamilyLower_le_pair_product P hP hirr u hu hinj p hp hpinj hpowinj
      hx hx0 hnot

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

/-- The number of identical root families in an ordered pair of groups. -/
noncomputable def heightFamilyMultiplicity {k s : ℕ} :
    (Fin k ⊕ Fin s) → (Fin k ⊕ Fin s) → ℕ
  | .inl _, .inl _ => 1
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr a, .inr b => if a = b then 1 else 0

theorem sum_heightFamilyMultiplicity (k s : ℕ) :
    (∑ g : Fin k ⊕ Fin s, ∑ h : Fin k ⊕ Fin s, heightFamilyMultiplicity g h) =
      k ^ 2 + s := by
  classical
  simp [Fintype.sum_sum_type, heightFamilyMultiplicity, pow_two]

theorem heightRootFamily_pair_count {d k s : ℕ} (u : Fin d → ℂ) (p : Fin s → ℕ)
    (hinj : Function.Injective u) (hpowinj : ∀ a, Function.Injective (fun i ↦ u i ^ p a))
    (hbase : ∀ a i j, u i ≠ u j ^ p a)
    (haux : ∀ a b, a ≠ b → ∀ i j, u i ^ p a ≠ u j ^ p b) (g h : Fin k ⊕ Fin s) :
    (∑ i, ∑ j, if heightRootFamily u p g i = heightRootFamily u p h j then 1 else 0) =
      d * heightFamilyMultiplicity g h := by
  classical
  cases g with
  | inl a =>
    cases h with
    | inl b => simp [heightRootFamily, heightFamilyMultiplicity, hinj.eq_iff]
    | inr b => simp [heightRootFamily, heightFamilyMultiplicity, hbase]
  | inr a =>
    cases h with
    | inl b => simp [heightRootFamily, heightFamilyMultiplicity, fun i j ↦ (hbase a j i).symm]
    | inr b =>
      by_cases hab : a = b
      · subst b
        simp [heightRootFamily, heightFamilyMultiplicity, (hpowinj a).eq_iff]
      · simp [heightRootFamily, heightFamilyMultiplicity, hab, haux a b hab]

/-- The Hadamard dimension exponent is `d * (k² + s)`. -/
theorem height_confluent_dimension_cost {d k s n : ℕ} (u : Fin d → ℂ) (p : Fin s → ℕ)
    (hinj : Function.Injective u) (hpowinj : ∀ a, Function.Injective (fun i ↦ u i ^ p a))
    (hbase : ∀ a i j, u i ≠ u j ^ p a)
    (haux : ∀ a b, a ≠ b → ∀ i j, u i ^ p a ≠ u j ^ p b)
    (e : Fin n ≃ (Fin k ⊕ Fin s) × Fin d) (w : ℕ → ℂ)
    (hw : ∀ a : Fin n, w a.val = heightRootFamily u p (e a).1 (e a).2) :
    n + 2 * ∑ i : Fin n, earlierMultiplicity w (w i.val) i.val = d * (k ^ 2 + s) := by
  classical
  rw [confluent_dimension_cost_eq_equal_pairs]
  calc
    _ = ∑ a : (Fin k ⊕ Fin s) × Fin d, ∑ b : (Fin k ⊕ Fin s) × Fin d,
        if heightRootFamily u p a.1 a.2 = heightRootFamily u p b.1 b.2 then 1 else 0 := by
      apply Fintype.sum_equiv e
      intro a
      apply Fintype.sum_equiv e
      intro b
      simp only [hw]
    _ = ∑ g : Fin k ⊕ Fin s, ∑ h : Fin k ⊕ Fin s, d * heightFamilyMultiplicity g h := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro g _
      rw [sum_comm]
      exact sum_congr rfl (fun h _ ↦ heightRootFamily_pair_count u p hinj hpowinj hbase haux g h)
    _ = _ := by simp_rw [← mul_sum]; rw [sum_heightFamilyMultiplicity]

/-- Exact Mahler cost of the repeated base roots and their prime powers. -/
theorem height_confluent_mahler_cost {d k s n : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (p : Fin s → ℕ) (e : Fin n ≃ (Fin k ⊕ Fin s) × Fin d) (w : ℕ → ℂ)
    (hw : ∀ a : Fin n, w a.val = heightRootFamily u p (e a).1 (e a).2) :
    (∏ i : Fin n, max 1 ‖w i.val‖) =
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (k + ∑ a, p a) := by
  have hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = ∏ i, max 1 ‖u i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hP.map _).leadingCoeff,
      norm_one, one_mul, hu, prod_map_root_enumeration]
  calc
    _ = ∏ a : (Fin k ⊕ Fin s) × Fin d, max 1 ‖heightRootFamily u p a.1 a.2‖ := by
      apply Fintype.prod_equiv e
      intro a
      rw [hw]
    _ = _ := by
      simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, heightRootFamily,
        Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin,
        norm_pow, max_one_pow (norm_nonneg _), prod_pow, prod_pow_eq_pow_sum]
      rw [← pow_add, hM]

/-- A finite-parameter Dobrowolski determinant comparison, before choosing
the primes and estimating the loss from omitted exceptional primes. -/
theorem height_determinant_comparison {d k s n : ℕ} (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (hinj : Function.Injective u) (p : Fin s → ℕ) (hp : ∀ a, (p a).Prime)
    (hpinj : Function.Injective p) (hpowinj : ∀ a, Function.Injective (fun i ↦ u i ^ p a))
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (e : Fin n ≃ (Fin k ⊕ Fin s) × Fin d) (w : ℕ → ℂ)
    (hw : ∀ a : Fin n, w a.val = heightRootFamily u p (e a).1 (e a).2) :
    (∏ a, (p a : ℝ)) ^ (2 * k * P.natDegree) ≤
      (n : ℝ) ^ (d * (k ^ 2 + s)) *
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * n * (k + ∑ a, p a)) := by
  have hmem (i : Fin d) : (P.map (Int.castRingHom ℂ)).IsRoot (u i) := by
    apply isRoot_of_mem_roots
    rw [hu]
    exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hbase (a : Fin s) (i j : Fin d) : u i ≠ u j ^ p a := by
    simpa only [pow_one] using integer_root_powers_distinct P hP hirr hx hx0 hnot
      (hmem i) (hmem j) (hp a).ne_one.symm
  have haux (a b : Fin s) (hab : a ≠ b) (i j : Fin d) : u i ^ p a ≠ u j ^ p b :=
    integer_root_powers_distinct P hP hirr hx hx0 hnot (hmem i) (hmem j)
      (fun h ↦ hab (hpinj h))
  apply (prime_product_le_confluent_det_sq P hP hirr u hu hinj p hp hpinj hpowinj
    hx hx0 hnot e w hw).trans
  have h := norm_det_confluentVandermonde_sq_le w n
  rw [height_confluent_dimension_cost u p hinj hpowinj hbase haux e w hw,
    height_confluent_mahler_cost P hP u hu p e w hw, ← pow_mul] at h
  simpa only [Nat.mul_comm (k + ∑ a, p a) (2 * n)] using h

/-- Logarithmic form of the finite determinant comparison. -/
theorem height_determinant_log_comparison {d k s n : ℕ} (hn : 0 < n)
    (P : ℤ[X]) (hP : P.Monic) (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (u : Fin d → ℂ) (hu : (P.map (Int.castRingHom ℂ)).roots = univ.val.map u)
    (hinj : Function.Injective u) (p : Fin s → ℕ) (hp : ∀ a, (p a).Prime)
    (hpinj : Function.Injective p) (hpowinj : ∀ a, Function.Injective (fun i ↦ u i ^ p a))
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1)
    (e : Fin n ≃ (Fin k ⊕ Fin s) × Fin d) (w : ℕ → ℂ)
    (hw : ∀ a : Fin n, w a.val = heightRootFamily u p (e a).1 (e a).2) :
    (2 * k * P.natDegree : ℕ) * ∑ a, Real.log (p a) ≤
      (d * (k ^ 2 + s) : ℕ) * Real.log n +
        (2 * n * (k + ∑ a, p a) : ℕ) *
          Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hpp : ∀ a : Fin s, 0 < (p a : ℝ) := fun a ↦ Nat.cast_pos.mpr (hp a).pos
  have hM : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [mahlerMeasure, ite_eq_left (hP.map _).ne_zero]
    exact Real.exp_pos _
  have h := Real.log_le_log (pow_pos (prod_pos (fun a _ ↦ hpp a)) _)
    (height_determinant_comparison P hP hirr u hu hinj p hp hpinj hpowinj
      hx hx0 hnot e w hw)
  rw [Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) (pow_ne_zero _ hM.ne'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_prod (fun a _ ↦ (hpp a).ne')] at h
  exact h

/-- The normalized logarithmic inequality with the determinant and its
enumeration constructed internally. The only extra arithmetic condition is
that the chosen prime powers do not identify distinct conjugates. -/
theorem monic_integer_prime_log_comparison {k s : ℕ} (hk : 0 < k)
    (P : ℤ[X]) (hP : P.Monic) (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (p : Fin s → ℕ) (hp : ∀ a, (p a).Prime) (hpinj : Function.Injective p)
    (hpow : ∀ a, Set.InjOn (fun z : ℂ ↦ z ^ p a)
      {z | (P.map (Int.castRingHom ℂ)).IsRoot z})
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) :
    2 * (k : ℝ) * ∑ a, Real.log (p a) ≤
      (k ^ 2 + s : ℕ) * Real.log ((k + s : ℕ) * P.natDegree : ℕ) +
        2 * (k + s : ℕ) * (k + ∑ a, p a : ℕ) *
          Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  classical
  have hdc : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) P
  have hdq : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) P
  have hd : 0 < P.natDegree := by
    rw [← hdq]
    exact hirr.natDegree_pos
  have hn : 0 < (k + s) * P.natDegree := Nat.mul_pos (by omega) hd
  obtain ⟨u, hu⟩ : ∃ u : Fin P.natDegree → ℂ,
      (P.map (Int.castRingHom ℂ)).roots = univ.val.map u := by
    have h := exists_complex_root_enumeration (P.map (Int.castRingHom ℂ))
    rw [hdc] at h
    exact h
  have hsep : (P.map (Int.castRingHom ℂ)).Separable := by
    have h := hirr.separable.map (f := algebraMap ℚ ℂ)
    rw [Polynomial.map_map] at h
    have he : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      Subsingleton.elim _ _
    rwa [he] at h
  have hinj := root_enumeration_injective _ hsep u hu
  have hmem (i : Fin P.natDegree) : (P.map (Int.castRingHom ℂ)).IsRoot (u i) := by
    apply isRoot_of_mem_roots
    rw [hu]
    exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hpowinj (a : Fin s) : Function.Injective (fun i ↦ u i ^ p a) := by
    intro i j he
    exact hinj (hpow a (hmem i) (hmem j) he)
  let e : Fin ((k + s) * P.natDegree) ≃ (Fin k ⊕ Fin s) × Fin P.natDegree :=
    finProdFinEquiv.symm.trans (finSumFinEquiv.symm.prodCongr (Equiv.refl _))
  let w : ℕ → ℂ := fun j ↦ if h : j < (k + s) * P.natDegree then
    heightRootFamily u p (e ⟨j, h⟩).1 (e ⟨j, h⟩).2 else 0
  have hw (a : Fin ((k + s) * P.natDegree)) :
      w a.val = heightRootFamily u p (e a).1 (e a).2 := by
    simp only [w, dite_eq_left a.isLt]
  have h := height_determinant_log_comparison hn P hP hirr u hu hinj p hp hpinj hpowinj
    hx hx0 hnot e w hw
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < P.natDegree)).mp
  convert h using 1 <;> try with_reducible_and_instances rfl
  all_goals push_cast; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter Asymptotics
open scoped Topology

attribute [local instance] Classical.propDecidable

/-- A power that does not identify distinct complex roots. -/
def GoodPower (P : ℤ[X]) (p : ℕ) : Prop :=
  Set.InjOn (fun z : ℂ ↦ z ^ p) {z | (P.map (Int.castRingHom ℂ)).IsRoot z}

/-- The good primes up to a real cutoff. -/
noncomputable def goodPrimeSet (P : ℤ[X]) (X : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊X⌋₊).filter (GoodPower P)

theorem rational_rootSet_eq_complex_roots (P : ℤ[X]) (hP : P.Monic) :
    (P.map (Int.castRingHom ℚ)).rootSet ℂ =
      {z | (P.map (Int.castRingHom ℂ)).IsRoot z} := by
  ext z
  rw [(hP.map _).mem_rootSet]
  change aeval z (P.map (Int.castRingHom ℚ)) = 0 ↔
    (P.map (Int.castRingHom ℂ)).eval z = 0
  rw [eval_integer_map_eq_rat_aeval]

theorem goodPrimeSet_prime {P : ℤ[X]} {X : ℝ} {p : ℕ} (hp : p ∈ goodPrimeSet P X) :
    p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

theorem goodPrimeSet_good {P : ℤ[X]} {X : ℝ} {p : ℕ} (hp : p ∈ goodPrimeSet P X) :
    GoodPower P p := (mem_filter.mp hp).2

theorem goodPrimeSet_le {P : ℤ[X]} {X : ℝ} (hX : 0 ≤ X) {p : ℕ}
    (hp : p ∈ goodPrimeSet P X) : (p : ℝ) ≤ X :=
  (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp hp).1)).trans (Nat.floor_le hX)

theorem card_goodPrimeSet_le (P : ℤ[X]) (X : ℝ) :
    (goodPrimeSet P X).card ≤ Nat.primeCounting ⌊X⌋₊ := by
  exact (card_le_card (filter_subset _ _)).trans_eq (by simp)

theorem sum_goodPrimeSet_le (P : ℤ[X]) {X : ℝ} (hX : 0 ≤ X) :
    (∑ p ∈ goodPrimeSet P X, (p : ℝ)) ≤ (goodPrimeSet P X).card * X := by
  calc
    _ ≤ ∑ _p ∈ goodPrimeSet P X, X := sum_le_sum (fun _ hp ↦ goodPrimeSet_le hX hp)
    _ = _ := by simp

/-- The finite exceptional-prime estimate in the same root convention as
the height determinant. -/
theorem card_bad_primes_le_log (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) (hzero : P.coeff 0 ≠ 0)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    (T.filter (fun p ↦ ¬GoodPower P p)).card ≤ Nat.log 2 P.natDegree := by
  have hz : (P.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
    rw [coeff_map]
    change (P.coeff 0 : ℚ) ≠ 0
    exact_mod_cast hzero
  have h := card_exceptional_primes_le_log (L := ℂ) (P.map (Int.castRingHom ℚ))
    (hP.map _) hirr hz (T.filter (fun p ↦ ¬GoodPower P p))
    (fun p hpT ↦ hp p (mem_filter.mp hpT).1) (fun p hpT ↦ by
      rw [rational_rootSet_eq_complex_roots P hP]
      exact (mem_filter.mp hpT).2)
  simpa only [natDegree_map_eq_of_injective (f := Int.castRingHom ℚ)
    (Int.cast_injective (α := ℚ))] using h

/-- Discarding exceptional primes loses at most `log₂(degree) * log X`
from the Chebyshev logarithmic prime sum. -/
theorem theta_le_goodPrimeSet_log_sum_add_loss (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) (hzero : P.coeff 0 ≠ 0)
    {X : ℝ} (hX : 1 ≤ X) :
    Chebyshev.theta X ≤ (∑ p ∈ goodPrimeSet P X, Real.log p) +
      (Nat.log 2 P.natDegree : ℝ) * Real.log X := by
  let T := Nat.primesLE ⌊X⌋₊
  let B := T.filter (fun p ↦ ¬GoodPower P p)
  have hb := card_bad_primes_le_log P hP hirr hzero T
    (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
  have hloss : (∑ p ∈ B, Real.log p) ≤ (Nat.log 2 P.natDegree : ℝ) * Real.log X := by
    calc
      _ ≤ ∑ _p ∈ B, Real.log X := by
        apply sum_le_sum
        intro p hp
        have hpT := (mem_filter.mp hp).1
        apply Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hpT).pos)
        exact (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hpT)).trans
          (Nat.floor_le (by linarith))
      _ = B.card * Real.log X := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Real.log_nonneg hX)
  have he := sum_filter_add_sum_filter_not T (GoodPower P) (fun p ↦ Real.log p)
  rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log]
  change (∑ p ∈ T, Real.log p) ≤ _
  change (∑ p ∈ T.filter (GoodPower P), Real.log p) + (∑ p ∈ B, Real.log p) = _ at he
  change _ ≤ (∑ p ∈ T.filter (GoodPower P), Real.log p) + _
  linarith

/-- The integer logarithm in the exceptional-prime count is bounded by
the corresponding real logarithm. -/
theorem nat_log_two_le_real_log {d : ℕ} (hd : 0 < d) :
    (Nat.log 2 d : ℝ) ≤ Real.log d / Real.log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 d ≤ d := by
    exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hp
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h

/-- An elementary eventual lower bound for the logarithmic prime sum. -/
theorem eventually_theta_linear_lower :
    ∀ᶠ X : ℝ in atTop, Real.log 2 / 2 * X ≤ Chebyshev.theta X := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < Real.log 2 / 12 by positivity)
  filter_upwards [hl, eventually_ge_atTop (8 : ℝ)] with X hlog hX
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hX1), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hX0 _), ← Real.sqrt_eq_rpow] at hlog
  have hs : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX1)
  have hloglin : Real.log X ≤ Real.log 2 / 12 * X :=
    hlog.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hprod : Real.sqrt X * Real.log X ≤ Real.log 2 / 12 * X := by
    calc
      _ ≤ Real.sqrt X * (Real.log 2 / 12 * Real.sqrt X) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
      _ = _ := by nlinarith [Real.sq_sqrt hX0]
  have hshift : Real.log (X + 2) ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : X ≠ 0)]
    apply Real.log_le_log (by positivity)
    linarith
  have h := Chebyshev.theta_ge' hX1
  nlinarith

/-- A uniform cardinality bound for every retained prime set. -/
theorem eventually_goodPrimeSet_card_upper :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℤ[X],
      ((goodPrimeSet P X).card : ℝ) ≤ (Real.log 4 + 1) * X / Real.log X := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)] with X hX
  intro P
  exact (Nat.cast_le.mpr (card_goodPrimeSet_le P X)).trans hX

/-- Convenient rational constants for the two elementary prime estimates. -/
theorem eventually_prime_cutoff_bounds :
    ∀ᶠ X : ℝ in atTop, X / 4 ≤ Chebyshev.theta X ∧
      ∀ P : ℤ[X], ((goodPrimeSet P X).card : ℝ) ≤ 3 * X / Real.log X := by
  filter_upwards [eventually_theta_linear_lower, eventually_goodPrimeSet_card_upper,
    eventually_ge_atTop (2 : ℝ)] with X hl hu hX
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfour : Real.log 4 + 1 ≤ 3 := by
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  refine ⟨?_, fun P ↦ (hu P).trans ?_⟩
  · nlinarith
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfour (by linarith))
      (Real.log_nonneg (by linarith))

/-- The height determinant comparison for a finite set of good primes. -/
theorem monic_integer_prime_set_log_comparison {k : ℕ} (hk : 0 < k)
    (P : ℤ[X]) (hP : P.Monic) (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) (hgood : ∀ p ∈ T, GoodPower P p)
    {x : ℂ} (hx : x ≠ 0) (hx0 : (P.map (Int.castRingHom ℂ)).IsRoot x)
    (hnot : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) :
    2 * (k : ℝ) * (∑ p ∈ T, Real.log p) ≤
      ((k : ℝ) ^ 2 + T.card) * Real.log (((k : ℝ) + T.card) * P.natDegree) +
        2 * ((k : ℝ) + T.card) * ((k : ℝ) + ∑ p ∈ T, (p : ℝ)) *
          Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let p : Fin T.card → ℕ := fun i ↦ (e i).val
  have hsum (f : ℕ → ℝ) : (∑ i, f (p i)) = ∑ j ∈ T, f j := by
    calc
      _ = ∑ j : T, f j.val := e.sum_comp (fun j ↦ f j.val)
      _ = _ := Finset.sum_coe_sort T f
  have h := monic_integer_prime_log_comparison hk P hP hirr p
    (fun i ↦ hp _ (e i).property) (Subtype.val_injective.comp e.injective)
    (fun i ↦ hgood _ (e i).property) hx hx0 hnot
  push_cast at h
  rw [hsum (fun j ↦ Real.log j), hsum (fun j ↦ (j : ℝ))] at h
  exact h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter Asymptotics
open scoped Topology

noncomputable def heightScale (d : ℕ) : ℝ := Real.log d / Real.log (Real.log d)

noncomputable def heightMultiplicity (d : ℕ) : ℕ := ⌈64 * heightScale d⌉₊

noncomputable def heightPrimeCutoff (d : ℕ) : ℝ :=
  4096 * heightScale d ^ 2 * Real.log (Real.log d)

/-- The elementary logarithmic budgets used in the parameter choice. -/
theorem eventually_height_log_budgets :
    ∀ᶠ d : ℕ in atTop, 4096 ≤ Real.log d ∧ 1 ≤ Real.log (Real.log d) ∧
      Real.log (Real.log d) ^ 2 ≤ Real.log d ∧
      12353 * Real.log d ^ 2 ≤ d := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hlarge := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 / 12353 by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 4096),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ht.eventually hsmall, tendsto_natCast_atTop_atTop.eventually hlarge]
    with d hL hl hll hLd
  dsimp only [Function.comp_apply] at hL hl hll
  simp only [Real.norm_eq_abs, Real.rpow_two, Real.rpow_one,
    abs_of_nonneg (sq_nonneg (Real.log (Real.log (d : ℝ)))),
    abs_of_nonneg (show 0 ≤ Real.log (d : ℝ) by linarith),
    one_mul] at hll
  simp only [Real.norm_eq_abs, Real.rpow_two, Real.rpow_one,
    abs_of_nonneg (sq_nonneg (Real.log (d : ℝ))),
    abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)] at hLd
  exact ⟨hL, hl, hll, by linarith⟩

/-- Bounds on the scale and integer multiplicity, with all rounding retained. -/
theorem height_scale_bounds {d : ℕ} (hl : 1 ≤ Real.log (Real.log d))
    (hll : Real.log (Real.log d) ^ 2 ≤ Real.log d) :
    1 ≤ heightScale d ∧ Real.log (Real.log d) ≤ heightScale d ∧
      heightScale d ≤ Real.log d ∧
      64 * heightScale d ≤ (heightMultiplicity d : ℝ) ∧
      (heightMultiplicity d : ℝ) ≤ 65 * heightScale d := by
  have hl0 : 0 < Real.log (Real.log (d : ℝ)) := by linarith
  have hL0 : 0 ≤ Real.log (d : ℝ) := (sq_nonneg _).trans hll
  have hlt : Real.log (Real.log (d : ℝ)) ≤ heightScale d := by
    apply (le_div_iff₀ hl0).mpr
    nlinarith
  have ht : 1 ≤ heightScale d := hl.trans hlt
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 64 * heightScale d by linarith)
  refine ⟨ht, hlt, ?_, Nat.le_ceil _, ?_⟩
  · exact div_le_self hL0 hl
  · change (⌈64 * heightScale d⌉₊ : ℝ) ≤ _
    linarith

/-- The cutoff has logarithm between `log log d` and three times that quantity. -/
theorem height_cutoff_bounds {d : ℕ} (hL : 4096 ≤ Real.log d)
    (hl : 1 ≤ Real.log (Real.log d)) (hll : Real.log (Real.log d) ^ 2 ≤ Real.log d) :
    Real.log d ≤ heightPrimeCutoff d ∧
      Real.log (Real.log d) ≤ Real.log (heightPrimeCutoff d) ∧
      Real.log (heightPrimeCutoff d) ≤ 3 * Real.log (Real.log d) := by
  have hs := height_scale_bounds hl hll
  have ht0 : 0 ≤ heightScale d := by linarith [hs.1]
  have hl0 : 0 < Real.log (Real.log (d : ℝ)) := by linarith
  have hL0 : 0 < Real.log (d : ℝ) := by linarith
  have he : heightScale d * Real.log (Real.log d) = Real.log d :=
    div_mul_cancel₀ _ hl0.ne'
  have hlo : Real.log d ≤ heightPrimeCutoff d := by
    unfold heightPrimeCutoff
    nlinarith [mul_nonneg (show 0 ≤ heightScale d * Real.log (Real.log d) by positivity)
      (show 0 ≤ 4096 * heightScale d - 1 by linarith [hs.1])]
  have hhi : heightPrimeCutoff d ≤ Real.log d ^ 3 := by
    have hc : (4096 : ℝ) ≤ Real.log d * Real.log (Real.log d) :=
      hL.trans (le_mul_of_one_le_right hL0.le hl)
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (heightScale d))
    have heq : Real.log d * Real.log (Real.log d) * heightScale d ^ 2 *
        Real.log (Real.log d) = Real.log d ^ 3 := by
      calc
        _ = Real.log d * (heightScale d * Real.log (Real.log d)) ^ 2 := by ring
        _ = _ := by rw [he]; ring
    unfold heightPrimeCutoff
    nlinarith [mul_le_mul_of_nonneg_right hm hl0.le]
  refine ⟨hlo, Real.log_le_log hL0 hlo, ?_⟩
  have h := Real.log_le_log (hL0.trans_le hlo) hhi
  rwa [Real.log_pow, Nat.cast_ofNat] at h

/-- In particular the cutoff eventually reaches every Chebyshev threshold. -/
theorem tendsto_heightPrimeCutoff : Tendsto heightPrimeCutoff atTop atTop := by
  have hle : (fun d : ℕ ↦ Real.log d) ≤ᶠ[atTop] heightPrimeCutoff := by
    filter_upwards [eventually_height_log_budgets] with d hd
    exact (height_cutoff_bounds hd.1 hd.2.1 hd.2.2.1).1
  exact tendsto_atTop_mono' atTop hle
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The logarithmic weight lost to bad primes is a small part of the cutoff. -/
theorem height_exceptional_loss {d : ℕ} (hd : 0 < d) (hL : 4096 ≤ Real.log d)
    (hl : 1 ≤ Real.log (Real.log d)) (hll : Real.log (Real.log d) ^ 2 ≤ Real.log d) :
    (Nat.log 2 d : ℝ) * Real.log (heightPrimeCutoff d) ≤ heightPrimeCutoff d / 8 := by
  have hs := height_scale_bounds hl hll
  have hc := height_cutoff_bounds hL hl hll
  have ht0 : 0 ≤ heightScale d := by linarith [hs.1]
  have hl0 : 0 < Real.log (Real.log (d : ℝ)) := by linarith
  have he : heightScale d * Real.log (Real.log d) = Real.log d :=
    div_mul_cancel₀ _ hl0.ne'
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb : (Nat.log 2 d : ℝ) ≤ 2 * Real.log d := by
    apply (nat_log_two_le_real_log hd).trans
    apply (div_le_iff₀ (by linarith : 0 < Real.log (2 : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left htwo (show 0 ≤ 2 * Real.log d by linarith)]
  calc
    _ ≤ (2 * Real.log d) * (3 * Real.log (Real.log d)) :=
      mul_le_mul hb hc.2.2 (by linarith [hc.2.1]) (by linarith)
    _ = 6 * heightScale d * Real.log (Real.log d) * Real.log (Real.log d) := by
      nth_rw 1 [← he]
      ring
    _ ≤ 6 * heightScale d * heightScale d * Real.log (Real.log d) := by
      gcongr
      exact hs.2.1
    _ ≤ heightPrimeCutoff d / 8 := by
      unfold heightPrimeCutoff
      nlinarith [mul_nonneg (sq_nonneg (heightScale d)) hl0.le]

/-- All prime-set budgets required by the determinant, at the chosen cutoff. -/
theorem height_good_prime_budgets (P : ℤ[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) (hzero : P.coeff 0 ≠ 0)
    (hd : 0 < P.natDegree) (hL : 4096 ≤ Real.log P.natDegree)
    (hl : 1 ≤ Real.log (Real.log P.natDegree))
    (hll : Real.log (Real.log P.natDegree) ^ 2 ≤ Real.log P.natDegree)
    (hθ : heightPrimeCutoff P.natDegree / 4 ≤
      Chebyshev.theta (heightPrimeCutoff P.natDegree))
    (hcard : ((goodPrimeSet P (heightPrimeCutoff P.natDegree)).card : ℝ) ≤
      3 * heightPrimeCutoff P.natDegree / Real.log (heightPrimeCutoff P.natDegree)) :
    512 * heightScale P.natDegree ^ 2 * Real.log (Real.log P.natDegree) ≤
        ∑ p ∈ goodPrimeSet P (heightPrimeCutoff P.natDegree), Real.log p ∧
      ((goodPrimeSet P (heightPrimeCutoff P.natDegree)).card : ℝ) ≤
        12288 * heightScale P.natDegree ^ 2 ∧
      (∑ p ∈ goodPrimeSet P (heightPrimeCutoff P.natDegree), (p : ℝ)) ≤
        50331648 * heightScale P.natDegree ^ 4 * Real.log (Real.log P.natDegree) := by
  have hc := height_cutoff_bounds hL hl hll
  have hl0 : 0 < Real.log (Real.log (P.natDegree : ℝ)) := by linarith
  have hX : 1 ≤ heightPrimeCutoff P.natDegree := by linarith [hc.1]
  have hb := theta_le_goodPrimeSet_log_sum_add_loss P hP hirr hzero hX
  have hbad := height_exceptional_loss hd hL hl hll
  have hs : ((goodPrimeSet P (heightPrimeCutoff P.natDegree)).card : ℝ) ≤
      12288 * heightScale P.natDegree ^ 2 := by
    calc
      _ ≤ 3 * heightPrimeCutoff P.natDegree /
          Real.log (heightPrimeCutoff P.natDegree) := hcard
      _ ≤ 3 * heightPrimeCutoff P.natDegree / Real.log (Real.log P.natDegree) :=
        div_le_div_of_nonneg_left (by positivity) hl0 hc.2.1
      _ = _ := by unfold heightPrimeCutoff; field_simp; ring
  refine ⟨?_, hs, ?_⟩
  · have h := show heightPrimeCutoff P.natDegree / 8 ≤
        ∑ p ∈ goodPrimeSet P (heightPrimeCutoff P.natDegree), Real.log p by linarith
    convert h using 1
    unfold heightPrimeCutoff
    ring
  · calc
      _ ≤ (goodPrimeSet P (heightPrimeCutoff P.natDegree)).card *
          heightPrimeCutoff P.natDegree := sum_goodPrimeSet_le P (by linarith)
      _ ≤ (12288 * heightScale P.natDegree ^ 2) * heightPrimeCutoff P.natDegree := by
        gcongr
      _ = _ := by unfold heightPrimeCutoff; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

/-- Mahler measure of an integer polynomial, using its complex realization. -/
noncomputable def integerMahlerMeasure (p : ℤ[X]) : ℝ :=
  (p.map (Int.castRingHom ℂ)).mahlerMeasure

/-- A nonzero root that is not a root of unity. -/
def HasNoncyclotomicRoot (p : ℤ[X]) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).IsRoot z ∧
    ∀ k : ℕ, 0 < k → z ^ k ≠ 1

theorem one_lt_integerMahlerMeasure {p : ℤ[X]} (hp : p ≠ 0)
    (hroot : HasNoncyclotomicRoot p) : 1 < integerMahlerMeasure p := by
  have hle : 1 ≤ integerMahlerMeasure p := Polynomial.one_le_mahlerMeasure_of_ne_zero hp
  apply lt_of_le_of_ne hle
  intro heq
  obtain ⟨z, hz, hzero, hnot⟩ := hroot
  have hmem : z ∈ p.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨hp, ?_⟩
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _] using hzero
  obtain ⟨k, hk, hpow⟩ := Polynomial.pow_eq_one_of_mahlerMeasure_eq_one heq.symm hz hmem
  exact hnot k hk hpow

private theorem finite_positive_lower_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, c ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc, hcs⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine ⟨min (f a) c, lt_min (hf a (Finset.mem_insert_self _ _)) hc, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hcs b hb)

/-- A positive logarithmic height gap at each fixed degree bound. -/
theorem bounded_degree_log_mahler_gap (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℤ[X], p.natDegree ≤ d → p ≠ 0 →
      HasNoncyclotomicRoot p → c ≤ Real.log (integerMahlerMeasure p) := by
  classical
  let s := (Polynomial.finite_mahlerMeasure_le d 2).toFinset.filter
    (fun p => 1 < integerMahlerMeasure p)
  obtain ⟨c, hc, hcs⟩ := finite_positive_lower_bound s
    (fun p => Real.log (integerMahlerMeasure p)) (fun p hp =>
      Real.log_pos (Finset.mem_filter.mp hp).2)
  refine ⟨min c (Real.log 2), lt_min hc (Real.log_pos (by norm_num)), ?_⟩
  intro p hd hp hroot
  by_cases hmeasure : integerMahlerMeasure p ≤ 2
  · apply (min_le_left _ _).trans
    apply hcs p
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨⟨hd, hmeasure⟩, one_lt_integerMahlerMeasure hp hroot⟩
  · exact (min_le_right _ _).trans (Real.log_le_log (by norm_num) (le_of_not_ge hmeasure))

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter
open scoped Topology

/-- Denominator of the absolute height-gap constant. -/
def heightGapDenominator : ℝ := 2 * 12353 * 50331713

theorem heightGapDenominator_pos : 0 < heightGapDenominator := by
  norm_num [heightGapDenominator]

/-- The numerical inequality closing the determinant comparison. -/
theorem height_gap_of_budgets {t l k s A S B H : ℝ}
    (ht : 1 ≤ t) (hl : 1 ≤ l) (hk : 64 * t ≤ k) (hk' : k ≤ 65 * t)
    (hs0 : 0 ≤ s) (hs : s ≤ 12288 * t ^ 2)
    (hA : 512 * t ^ 2 * l ≤ A) (hS : S ≤ 50331648 * t ^ 4 * l)
    (hB : B ≤ 2 * t * l) (hH : 0 ≤ H)
    (hcomp : 2 * k * A ≤ (k ^ 2 + s) * B + 2 * (k + s) * (k + S) * H) :
    1 / (heightGapDenominator * t ^ 3) ≤ H := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := by linarith
  have hk0 : 0 ≤ k := by linarith
  have ht2 : t ≤ t ^ 2 := le_self_pow₀ ht (by norm_num)
  have ht4 : t ≤ t ^ 4 := le_self_pow₀ ht (by norm_num)
  have hks : k + s ≤ 12353 * t ^ 2 := by nlinarith
  have hkS : k + S ≤ 50331713 * t ^ 4 * l := by
    have htl : t ^ 4 ≤ t ^ 4 * l := le_mul_of_one_le_right (by positivity) hl
    nlinarith
  have hfirst : (k ^ 2 + s) * B ≤ 33026 * t ^ 3 * l := by
    calc
      _ ≤ (k ^ 2 + s) * (2 * t * l) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ ((65 * t) ^ 2 + 12288 * t ^ 2) * (2 * t * l) := by gcongr
      _ = _ := by ring
  have hslope : 2 * (k + s) * (k + S) ≤ heightGapDenominator * t ^ 6 * l := by
    calc
      _ ≤ 2 * (k + s) * (50331713 * t ^ 4 * l) := by gcongr
      _ ≤ 2 * (12353 * t ^ 2) * (50331713 * t ^ 4 * l) := by gcongr
      _ = _ := by unfold heightGapDenominator; ring
  have hleft : 65536 * t ^ 3 * l ≤ 2 * k * A := by
    calc
      _ = 2 * (64 * t) * (512 * t ^ 2 * l) := by ring
      _ ≤ 2 * k * (512 * t ^ 2 * l) := by gcongr
      _ ≤ _ := by gcongr
  have hlast := mul_le_mul_of_nonneg_right hslope hH
  have hbudget : 32510 * t ^ 3 * l ≤ heightGapDenominator * t ^ 6 * l * H := by
    linarith
  have hmul : (t ^ 3 * l) * 1 ≤ (t ^ 3 * l) * (H * (heightGapDenominator * t ^ 3)) := by
    nlinarith [mul_nonneg (pow_nonneg ht0.le 3) hl0.le]
  exact (div_le_iff₀ (mul_pos heightGapDenominator_pos (pow_pos ht0 3))).mpr
    ((mul_le_mul_iff_right₀ (mul_pos (pow_pos ht0 3) hl0)).mp (by
      simpa only [mul_comm (t ^ 3 * l)] using hmul))

/-- The logarithm of the confluent matrix size costs at most twice `log d`. -/
theorem height_matrix_log_bound {d s : ℕ} (hd : 0 < d)
    (hl : 1 ≤ Real.log (Real.log d)) (hll : Real.log (Real.log d) ^ 2 ≤ Real.log d)
    (hbudget : 12353 * Real.log d ^ 2 ≤ d) (hs : (s : ℝ) ≤ 12288 * heightScale d ^ 2) :
    Real.log (((heightMultiplicity d : ℝ) + s) * d) ≤
      2 * heightScale d * Real.log (Real.log d) := by
  have hb := height_scale_bounds hl hll
  have ht0 : 0 < heightScale d := by linarith [hb.1]
  have hk0 : 0 < (heightMultiplicity d : ℝ) := by linarith [hb.2.2.2.1]
  have ht2 : heightScale d ≤ heightScale d ^ 2 := le_self_pow₀ hb.1 (by norm_num)
  have hks : (heightMultiplicity d : ℝ) + s ≤ d := by
    calc
      _ ≤ 12353 * heightScale d ^ 2 := by linarith [hb.2.2.2.2]
      _ ≤ 12353 * Real.log d ^ 2 := by gcongr; exact hb.2.2.1
      _ ≤ _ := hbudget
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := Real.log_le_log (by positivity :
      (0 : ℝ) < ((heightMultiplicity d : ℝ) + s) * d)
    (mul_le_mul_of_nonneg_right hks hd0.le)
  rw [Real.log_mul hd0.ne' hd0.ne'] at h
  have he : heightScale d * Real.log (Real.log d) = Real.log d :=
    div_mul_cancel₀ _ (by linarith : Real.log (Real.log (d : ℝ)) ≠ 0)
  nlinarith

/-- Uniform in the polynomial: the degree alone controls the threshold for
the quantitative height gap. -/
theorem eventually_irreducible_log_mahler_gap :
    ∀ᶠ d : ℕ in atTop, ∀ P : ℤ[X], P.natDegree = d → P.Monic →
      Irreducible (P.map (Int.castRingHom ℚ)) → HasNoncyclotomicRoot P →
      1 / (heightGapDenominator * heightScale d ^ 3) ≤
        Real.log (integerMahlerMeasure P) := by
  filter_upwards [eventually_height_log_budgets,
    tendsto_heightPrimeCutoff.eventually eventually_prime_cutoff_bounds,
    eventually_gt_atTop 0] with d hb hprime hd
  intro P hdeg hP hirr hroot
  subst d
  obtain ⟨x, hx, hx0, hnot⟩ := hroot
  have hzero : P.coeff 0 ≠ 0 := by
    intro hz
    have hz0 : (P.map (Int.castRingHom ℂ)).IsRoot 0 := by
      rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, hz, map_zero]
    exact (integer_root_non_torsion P hP hirr hx hx0 hnot hz0).1 rfl
  have hs := height_scale_bounds hb.2.1 hb.2.2.1
  have hbud := height_good_prime_budgets P hP hirr hzero hd hb.1 hb.2.1 hb.2.2.1
    hprime.1 (hprime.2 P)
  have hk : 0 < heightMultiplicity P.natDegree := by
    have hk' : (0 : ℝ) < heightMultiplicity P.natDegree := by
      linarith [hs.1, hs.2.2.2.1]
    exact_mod_cast hk'
  have hcomp := monic_integer_prime_set_log_comparison hk P hP hirr
    (goodPrimeSet P (heightPrimeCutoff P.natDegree))
    (fun _ hp ↦ goodPrimeSet_prime hp) (fun _ hp ↦ goodPrimeSet_good hp) hx hx0 hnot
  exact height_gap_of_budgets hs.1 hb.2.1 hs.2.2.2.1 hs.2.2.2.2
    (Nat.cast_nonneg _) hbud.2.1 hbud.1 hbud.2.2
    (height_matrix_log_bound hd hb.2.1 hb.2.2.1 hb.2.2.2 hbud.2.1)
    (Real.log_nonneg (one_lt_integerMahlerMeasure hP.ne_zero ⟨x, hx, hx0, hnot⟩).le) hcomp

/-- The shifted logarithmic weight in the manuscript's uniform statement. -/
noncomputable def heightGapWeight (d : ℕ) : ℝ :=
  (Real.log (Real.log ((d : ℝ) + 3)) / Real.log ((d : ℝ) + 3)) ^ 3

theorem one_lt_log_nat_add_three (d : ℕ) : 1 < Real.log ((d : ℝ) + 3) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (Real.exp_one_lt_three.trans_le (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))

theorem heightGapWeight_pos (d : ℕ) : 0 < heightGapWeight d := by
  have hl := one_lt_log_nat_add_three d
  exact pow_pos (div_pos (Real.log_pos hl) (by linarith)) _

theorem heightGapWeight_le_one (d : ℕ) : heightGapWeight d ≤ 1 := by
  have hl1 := one_lt_log_nat_add_three d
  have hl : 0 < Real.log ((d : ℝ) + 3) := by linarith
  apply pow_le_one₀ ?_ ?_
  · exact div_nonneg (Real.log_nonneg hl1.le) hl.le
  · exact (div_le_iff₀ hl).mpr (by simpa using Real.log_le_self hl.le)

/-- Increasing the degree bound decreases the weight once the factor's degree
is beyond the elementary monotonicity threshold. -/
theorem heightGapWeight_le_unshifted {e d : ℕ} (he : 0 < e) (hed : e ≤ d)
    (hlog : Real.exp 1 ≤ Real.log e) :
    heightGapWeight d ≤ (Real.log (Real.log e) / Real.log e) ^ 3 := by
  have he0 : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hmono : Real.log (e : ℝ) ≤ Real.log ((d : ℝ) + 3) :=
    Real.log_le_log he0 (by exact_mod_cast (show e ≤ d + 3 by omega))
  have hr := Real.log_div_self_antitoneOn hlog (hlog.trans hmono) hmono
  apply pow_le_pow_left₀ ?_ hr
  have hl : 1 < Real.log ((d : ℝ) + 3) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_gt_two]) (hlog.trans hmono)
  exact div_nonneg (Real.log_nonneg hl.le) (by linarith)

/-- The Mahler measure of an integer factor is at most that of a nonzero product. -/
theorem integerMahlerMeasure_le_of_dvd {P Q : ℤ[X]} (hP : P ≠ 0) (hdiv : Q ∣ P) :
    integerMahlerMeasure Q ≤ integerMahlerMeasure P := by
  obtain ⟨R, rfl⟩ := hdiv
  have hR : R ≠ 0 := by intro he; simp [he] at hP
  unfold integerMahlerMeasure
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _)
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hR)

/-- A non-torsion root supplies a monic irreducible integer factor. -/
theorem exists_irreducible_noncyclotomic_factor (P : ℤ[X]) (hP : P.Monic)
    (hroot : HasNoncyclotomicRoot P) :
    ∃ Q : ℤ[X], Q.Monic ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      Q ∣ P ∧ HasNoncyclotomicRoot Q := by
  obtain ⟨x, hx, hx0, hnot⟩ := hroot
  have he : aeval x P = 0 := by
    simpa only [IsRoot.def, eval_map, aeval_def,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _] using hx0
  have hi : IsIntegral ℤ x := ⟨P, hP, he⟩
  refine ⟨minpoly ℤ x, minpoly.monic hi, ?_, minpoly.isIntegrallyClosed_dvd hi he,
    x, hx, ?_, hnot⟩
  · exact (minpoly.monic hi).irreducible_iff_irreducible_map_fraction_map.mp
      (minpoly.irreducible hi)
  · simpa only [IsRoot.def, eval_map, aeval_def,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _] using
      (minpoly.aeval ℤ x)

/-- The full uniform height estimate used in equation `eq:voutier-height-gap` of the
manuscript. Its absolute constant is obtained from the determinant proof and
the bounded-degree Northcott gap; no external height theorem is assumed. -/
theorem uniform_log_mahler_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (P : ℤ[X]), P.Monic → P.natDegree ≤ d →
      HasNoncyclotomicRoot P → c * heightGapWeight d ≤ Real.log (integerMahlerMeasure P) := by
  have hevent : ∀ᶠ e : ℕ in atTop, 0 < e ∧ Real.exp 1 ≤ Real.log e ∧
      ∀ Q : ℤ[X], Q.natDegree = e → Q.Monic →
        Irreducible (Q.map (Int.castRingHom ℚ)) → HasNoncyclotomicRoot Q →
        1 / (heightGapDenominator * heightScale e ^ 3) ≤
          Real.log (integerMahlerMeasure Q) := by
    filter_upwards [eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (Real.exp 1)), eventually_irreducible_log_mahler_gap]
      with e he hl hgap
    exact ⟨he, hl, hgap⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  obtain ⟨b, hb, hbGap⟩ := bounded_degree_log_mahler_gap N
  let c := min b (1 / heightGapDenominator)
  have hc : 0 < c := lt_min hb (by positivity [heightGapDenominator_pos])
  refine ⟨c, hc, ?_⟩
  intro d P hP hd hroot
  obtain ⟨Q, hQ, hirr, hdiv, hQr⟩ := exists_irreducible_noncyclotomic_factor P hP hroot
  have hQd : Q.natDegree ≤ d := (natDegree_le_of_dvd hdiv hP.ne_zero).trans hd
  apply le_trans (b := Real.log (integerMahlerMeasure Q)) ?_
    (Real.log_le_log (by linarith [one_lt_integerMahlerMeasure hQ.ne_zero hQr])
      (integerMahlerMeasure_le_of_dvd hP.ne_zero hdiv))
  by_cases he : N ≤ Q.natDegree
  · have h := hN Q.natDegree he
    calc
      c * heightGapWeight d ≤ (1 / heightGapDenominator) *
          (Real.log (Real.log Q.natDegree) / Real.log Q.natDegree) ^ 3 :=
        mul_le_mul (min_le_right _ _) (heightGapWeight_le_unshifted h.1 hQd h.2.1)
          (heightGapWeight_pos d).le (by positivity [heightGapDenominator_pos])
      _ = 1 / (heightGapDenominator * heightScale Q.natDegree ^ 3) := by
        simp only [one_div, mul_inv, ← inv_pow, heightScale, inv_div]
      _ ≤ _ := h.2.2 Q rfl hQ hirr hQr
  · calc
      c * heightGapWeight d ≤ c := mul_le_of_le_one_right hc.le (heightGapWeight_le_one d)
      _ ≤ b := min_le_left _ _
      _ ≤ _ := hbGap Q (by omega) hQ.ne_zero hQr

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

theorem integerMahlerMeasure_eq_one_of_no_noncyclotomic_root (P : ℤ[X]) (hP : P.Monic)
    (hno : ¬HasNoncyclotomicRoot P) : integerMahlerMeasure P = 1 := by
  classical
  rw [integerMahlerMeasure, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    (hP.map _).leadingCoeff, norm_one, one_mul]
  apply Multiset.prod_eq_one
  intro a ha
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
  by_cases hz0 : z = 0
  · simp [hz0]
  obtain ⟨m, hm, hpow⟩ : ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
    by_contra! hc
    exact hno ⟨z, hz0, isRoot_of_mem_roots hz, hc⟩
  have hn : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hm.ne').mp (by
    rw [← norm_pow, hpow, norm_one])
  simp [hn]

/-- Kronecker's conclusion as an actual finite cyclotomic product. -/
theorem isCyclotomicProduct_of_mahlerMeasure_eq_one (P : ℤ[X]) (hP : P.Monic)
    (hzero : P.coeff 0 ≠ 0) (hM : integerMahlerMeasure P = 1) :
    IsCyclotomicProduct P := by
  classical
  generalize hd : P.natDegree = d
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hdeg : P.natDegree = 0
    · exact ⟨0, by simp, by simpa using hP.natDegree_eq_zero.mp hdeg⟩
    obtain ⟨q, hq, R, hR⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one hM
      (by simpa only [X_dvd_iff] using hzero) (by
        intro he
        exact hdeg (natDegree_eq_zero_iff_degree_le_zero.mpr he.le))
    have hRm : R.Monic := (cyclotomic.monic q ℤ).of_mul_monic_left (hR ▸ hP)
    have hRzero : R.coeff 0 ≠ 0 := by
      intro he
      apply hzero
      rw [hR, mul_coeff_zero, he, mul_zero]
    have hRM : integerMahlerMeasure R = 1 := by
      have hqM : integerMahlerMeasure (cyclotomic q ℤ) = 1 :=
        cyclotomic_mahlerMeasure_eq_one q
      rw [hR, integerMahlerMeasure, Polynomial.map_mul, mahlerMeasure_mul,
        show (Polynomial.map (Int.castRingHom ℂ) (cyclotomic q ℤ)).mahlerMeasure = 1 from hqM,
        one_mul] at hM
      exact hM
    have hdegree : R.natDegree < d := by
      have hpdeg : P.natDegree = q.totient + R.natDegree := by
        rw [hR, natDegree_mul (cyclotomic_ne_zero q ℤ) hRm.ne_zero, natDegree_cyclotomic]
      have hqpos := Nat.totient_pos.mpr hq
      omega
    obtain ⟨s, hs, he⟩ := ih R.natDegree hdegree R hRm hRzero hRM rfl
    refine ⟨q ::ₘ s, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hq
      · exact hs a ha
    · simpa only [Multiset.map_cons, Multiset.prod_cons, ← he] using hR

theorem isCyclotomicProduct_of_no_noncyclotomic_root (P : ℤ[X]) (hP : P.Monic)
    (hzero : P.coeff 0 ≠ 0) (hno : ¬HasNoncyclotomicRoot P) : IsCyclotomicProduct P :=
  isCyclotomicProduct_of_mahlerMeasure_eq_one P hP hzero
    (integerMahlerMeasure_eq_one_of_no_noncyclotomic_root P hP hno)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem sign_block_arithmetic {y : ℤ → ℚ} {P : ℚ[X]} (hP : IsMinimalPolynomial y P)
    (hd : 1 ≤ P.natDegree) (b : ℤ) {N : ℕ} (hN : 2 * P.natDegree ≤ N)
    (hsign : ∀ k : ℕ, k < N → y (b + k) = 1 ∨ y (b + k) = -1) :
    ((P.natDegree : ℝ) ^ ((P.natDegree : ℝ) / 2) < 2 ^ (N - 2 * P.natDegree + 1) →
      ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = P) ∧
    Real.log (P.map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      P.natDegree * Real.log P.natDegree / (N - 2 * P.natDegree + 1 : ℕ) := by
  classical
  set d := P.natDegree
  let x : ℕ → ℤ := fun k ↦ if y (b + k) = 1 then 1 else -1
  have hxy : ∀ k, k < N → (x k : ℚ) = y (b + k) := by
    intro k hk
    rcases hsign k hk with h | h
    · simp [x, h]
    · have : y (b + k) ≠ 1 := by rw [h]; norm_num
      simp only [x, this, ite_false]; push_cast; rw [h]
  have hx : ∀ k, k < N → x k = 1 ∨ x k = -1 := by
    intro k _; by_cases h : y (b + k) = 1 <;> simp [x, h]
  have hdeg : P.degree < (d + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  have hrec : PolynomialRecurrenceOn (fun k ↦ (x k : ℚ)) P 0 N := by
    intro k _ hk
    rw [recurrenceValue_eq_sum _ _ _ hdeg]
    have h := hP.2.1 (b + k)
    rw [← Polynomial.sum_fin (fun j a ↦ y (b + k + j) * a) (fun _ ↦ mul_zero _) hdeg] at h
    rw [← h]
    apply sum_congr rfl
    intro j _
    rw [hxy (k + j.val) (by omega)]
    push_cast; ring_nf
  have hdet : (hankel x 0 d).det ≠ 0 := by
    have h1 := twoSidedHankel_det_ne_zero hP hd b
    have hmap : twoSidedHankel y b d = (hankel x 0 d).map (Int.castRingHom ℚ) := by
      ext i j
      simp only [twoSidedHankel, hankel, Matrix.of_apply, Matrix.map_apply, eq_intCast, zero_add]
      rw [hxy (i.val + j.val) (by omega)]; push_cast; ring_nf
    rw [hmap] at h1
    intro h0; apply h1
    have := (Int.castRingHom ℚ).map_det (hankel x 0 d)
    rw [h0, map_zero] at this
    exact this.symm
  exact bounded_block_arithmetic x P hP.1 hd hP.coeff_zero_ne_zero hN hx hrec hdet

theorem heightGapWeight_ge (d : ℕ) (hd : 1 ≤ d) :
    (1 / 30) / Real.log (6 * d) ^ 3 ≤ heightGapWeight d := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ d + 3 := by linarith
  have hl4 : 1 < Real.log ((d : ℝ) + 3) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hll : 0.326 ≤ Real.log (Real.log ((d : ℝ) + 3)) := by
    have h1 : Real.log 4 ≤ Real.log ((d : ℝ) + 3) := Real.log_le_log (by norm_num) h4
    have h2 : 1.386 < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; push_cast; linarith
    have h3 : Real.log 1.386 ≤ Real.log (Real.log ((d : ℝ) + 3)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h5 : 0.326 ≤ Real.log 1.386 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_bound' (x := 0.326) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    linarith
  have h6 : Real.log ((d : ℝ) + 3) ≤ Real.log (6 * d) := Real.log_le_log (by linarith) (by linarith)
  have hpos : 0 < Real.log ((d : ℝ) + 3) := by linarith
  have hpos6 : 0 < Real.log (6 * d) := by linarith
  rw [heightGapWeight, div_pow, div_le_div_iff₀ (pow_pos hpos6 3) (pow_pos hpos 3)]
  have hc : (1 / 30 : ℝ) ≤ Real.log (Real.log ((d : ℝ) + 3)) ^ 3 := by
    have : (0.326 : ℝ) ^ 3 ≤ Real.log (Real.log ((d : ℝ) + 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hll 3
    linarith [show (1 / 30 : ℝ) ≤ 0.326 ^ 3 by norm_num]
  have hc2 : Real.log ((d : ℝ) + 3) ^ 3 ≤ Real.log (6 * d) ^ 3 := pow_le_pow_left₀ hpos.le h6 3
  nlinarith [pow_pos hpos 3]

/-- Corollary `cor:long-agreement-cyclotomic`: if `y` agrees with signs on a block of
`N ≥ C_V d log(2d) (log 6d)³` consecutive integers, then `P` is a product of cyclotomic
polynomials; in particular `P ∈ ℤ[z]` and every root of `P` is a root of unity. -/
theorem long_agreement_cyclotomic__sol :
    ∃ CV : ℝ, 0 < CV ∧ ∀ (y : ℤ → ℚ) (P : ℚ[X]), IsMinimalPolynomial y P → 1 ≤ P.natDegree →
      ∀ (b : ℤ) (N : ℕ),
        CV * P.natDegree * Real.log (2 * P.natDegree) * Real.log (6 * P.natDegree) ^ 3 ≤ N →
        (∀ i : ℕ, i < N → y (b + i) = 1 ∨ y (b + i) = -1) →
        ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = P ∧ IsCyclotomicProduct Q ∧
          ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots, ∃ q : ℕ, 0 < q ∧ z ^ q = 1 := by
  obtain ⟨c, hc, hgap⟩ := uniform_log_mahler_gap
  refine ⟨max 4 (61 / c), by positivity, ?_⟩
  intro y P hP hd b N hN hsign
  set d := P.natDegree with hdd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl2 : Real.log 2 ≤ Real.log (2 * d) := Real.log_le_log (by norm_num) (by linarith)
  have hl2pos : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl6 : Real.log 6 ≤ Real.log (6 * d) := Real.log_le_log (by norm_num) (by linarith)
  have hl6pos : 1.69 < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hcube : 4.8 ≤ Real.log (6 * d) ^ 3 := by
    have : (1.69 : ℝ) ^ 3 ≤ Real.log (6 * d) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (4.8 : ℝ) ≤ 1.69 ^ 3 by norm_num]
  have hlog2d : 0 < Real.log (2 * d) := by linarith
  have hlog6d : 0 < Real.log (6 * d) := by linarith
  set L := Real.log (2 * d) * Real.log (6 * d) ^ 3 with hL
  have hLpos : 0 < L := by rw [hL]; exact mul_pos hlog2d (pow_pos hlog6d 3)
  have hNL : 4 * (d * L) ≤ N := by
    have h0 : 0 ≤ (d : ℝ) * Real.log (2 * d) * Real.log (6 * d) ^ 3 := by positivity
    have := le_max_left 4 (61 / c)
    rw [hL]; nlinarith
  have hL1 : 4.8 * Real.log (2 * d) ≤ L := by rw [hL]; nlinarith
  have hL2 : 3.3 ≤ L := by nlinarith
  -- `N ≥ 2d + 2 d log(2d)`
  have hN2 : (2 * d : ℝ) + 2 * d * Real.log (2 * d) ≤ N := by nlinarith
  have hNd : 2 * d ≤ N := by
    have : (2 * d : ℝ) ≤ N := by nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * d)]
    exact_mod_cast this
  have hNdR : (2 * d : ℝ) ≤ N := by exact_mod_cast hNd
  have hσ : ((N - 2 * d + 1 : ℕ) : ℝ) = N - 2 * d + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hNd]; push_cast; ring
  obtain ⟨hint, hmah⟩ := sign_block_arithmetic hP hd b hNd hsign
  rw [hσ] at hmah
  -- integrality
  obtain ⟨Q, hQm, hQ⟩ := hint (by
    have hlhs : (d : ℝ) ^ ((d : ℝ) / 2) ≤ Real.exp (d * Real.log d) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.log_nonneg hdR]
    have hrhs : Real.exp (d * Real.log d) < 2 ^ (N - 2 * d + 1) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), hσ]
      apply Real.exp_lt_exp.mpr
      have : Real.log d ≤ Real.log (2 * d) := Real.log_le_log (by linarith) (by linarith)
      nlinarith [Real.log_nonneg hdR]
    exact hlhs.trans_lt hrhs)
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h; apply hP.coeff_zero_ne_zero
    rw [← hQ, coeff_map, h, map_zero]
  have hQC : Q.map (Int.castRingHom ℂ) = P.map (algebraMap ℚ ℂ) := by
    rw [← hQ, Polynomial.map_map]; congr 1
  have hQdeg : Q.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int Q, hQ]
  -- no noncyclotomic root
  have hno : ¬HasNoncyclotomicRoot Q := by
    intro hroot
    have h1 := hgap d Q hQm hQdeg.le hroot
    have h2 := heightGapWeight_ge d hd
    rw [integerMahlerMeasure, hQC] at h1
    have h3 : Real.log (P.map (algebraMap ℚ ℂ)).mahlerMeasure ≤
        2 / (max 4 (61 / c) * Real.log (6 * d) ^ 3) := by
      refine hmah.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have hNbig : max 4 (61 / c) * (d * L) ≤ N := by rw [hL]; linarith
      have hlogd : Real.log d ≤ Real.log (2 * d) := Real.log_le_log (by linarith) (by linarith)
      have : (N : ℝ) / 2 ≤ N - 2 * d + 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlogd (by linarith : (0 : ℝ) ≤ d),
        le_max_left 1 (61 / c), Real.log_nonneg hdR]
    have h4 : 2 / (max 4 (61 / c) * Real.log (6 * d) ^ 3) <
        c * ((1 / 30) / Real.log (6 * d) ^ 3) := by
      have hl : 0 < Real.log (6 * d) ^ 3 := by positivity
      rw [div_lt_iff₀ (by positivity)]
      have : 61 / c ≤ max 4 (61 / c) := le_max_right _ _
      have : 61 ≤ c * max 4 (61 / c) := by rwa [div_le_iff₀ hc, mul_comm] at this
      field_simp
      nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 hc.le]
  refine ⟨Q, hQ, isCyclotomicProduct_of_no_noncyclotomic_root Q hQm hQ0 hno, ?_⟩
  intro z hz
  rw [← hQC] at hz
  have hQne : Q.map (Int.castRingHom ℂ) ≠ 0 := (hQm.map _).ne_zero
  have hroot := (mem_roots hQne).mp hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, eq_intCast, Int.cast_eq_zero] at hroot
    exact hQ0 hroot
  by_contra hcon
  push Not at hcon
  exact hno ⟨z, hz0, hroot, fun k hk ↦ hcon k hk⟩

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.long_agreement_cyclotomic__sol := @SymBoolFunc.long_agreement_cyclotomic__sol
