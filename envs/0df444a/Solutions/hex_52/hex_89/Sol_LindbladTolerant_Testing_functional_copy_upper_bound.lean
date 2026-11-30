-- Prove2me | solution 1 for LindbladTolerant.Testing.functional_copy_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:30:02.134139+00:00
-- url     : https://prove2.me/submissions/bccf7e8a-37b8-499a-9ecc-ba501b3a60ec

import Theorems.hex_74.hex_ca.Thm_LindbladTolerant_Testing_copy_count_range_bound
import Theorems.hex_a4.hex_dd.Thm_LindbladTolerant_Testing_candidate_approximation
import Theorems.hex_31.hex_52.Thm_LindbladTolerant_Testing_conditional_variance
import Theorems.hex_12.hex_8b.Thm_LindbladTolerant_Testing_jump_state_locality_bounds
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix Kronecker
open MeasureTheory ProbabilityTheory

noncomputable section
namespace LindbladTolerant.Testing.E43
open LindbladTolerant.Testing


theorem tr_factor_nonneg {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (B : Matrix J I ℂ) :
    0 ≤ (Bᴴ * B * σ).trace.re := by
  have h := (hσ.conjTranspose_mul_mul_same Bᴴ).trace_nonneg
  rw [Matrix.conjTranspose_conjTranspose] at h
  have e : (Bᴴ * B * σ).trace = (B * σ * Bᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact (Complex.le_def.mp h).1

theorem tr_proj_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (E : Matrix I I ℂ) (hE : Eᴴ = E) (hEE : E * E = E) :
    0 ≤ (E * σ).trace.re := by
  have := tr_factor_nonneg σ hσ E
  rwa [hE, hEE] at this

theorem sum_prod_pair {n : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : Fin n → α → β → ℂ) :
    ∑ r : (Fin n → α) × (Fin n → β), ∏ i, f i (r.1 i) (r.2 i) = ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.prod_sum (fun i a => ∑ b, f i a b)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fintype.prod_sum (fun i b => f i (u i) b)]

variable {n : ℕ}

def siteEff (s : Finset (Fin n)) (a : Fin n → Fin 3) (b : Fin n → Bool) (i : Fin n) :
    Matrix Bool Bool ℂ :=
  if i ∈ s then (1/2 : ℂ) • (1 + (sign (b i) : ℂ) • onePauli ⟨(a i).val+1, by omega⟩) else 1

theorem recordEffect_eq (s : Finset (Fin n)) (r : ProductRecord n) :
    recordEffect s r = PL.prodMat (siteEff s r.1 r.2) := by
  ext x y
  simp only [recordEffect, PL.prodMat]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold siteEff
  by_cases hi : i ∈ s
  · simp only [hi, if_true]
    by_cases hxy : x i = y i
    · simp [hxy, Matrix.one_apply]; ring
    · simp [hxy, Matrix.one_apply]; ring
  · simp only [hi, if_false]
    by_cases hxy : x i = y i <;> simp [hxy, Matrix.one_apply]

theorem onePauli_sq (a : Fin 4) : onePauli a * onePauli a = 1 := by
  rw [PL.onePauli_mul, PL.mulPhase_self, PL.mulLabel_self, one_smul, PL.onePauli_zero]

theorem siteEff_herm (s : Finset (Fin n)) (a : Fin n → Fin 3) (b : Fin n → Bool) (i : Fin n) :
    (siteEff s a b i)ᴴ = siteEff s a b i := by
  unfold siteEff
  split_ifs
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (PL.onePauli_isHermitian _).eq]
    simp [sign]
  · exact Matrix.conjTranspose_one

theorem half_proj (P : Matrix Bool Bool ℂ) (hP : P * P = 1) (c : ℂ) (hc : c * c = 1) :
    ((1/2 : ℂ) • (1 + c • P)) * ((1/2 : ℂ) • (1 + c • P)) = (1/2 : ℂ) • (1 + c • P) := by
  rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, hc]
  module

theorem siteEff_idem (s : Finset (Fin n)) (a : Fin n → Fin 3) (b : Fin n → Bool) (i : Fin n) :
    siteEff s a b i * siteEff s a b i = siteEff s a b i := by
  unfold siteEff
  split_ifs
  · apply half_proj _ (onePauli_sq _)
    unfold sign; split_ifs <;> norm_num
  · exact Matrix.one_mul 1

theorem recordEffect_herm (s : Finset (Fin n)) (r : ProductRecord n) :
    (recordEffect s r)ᴴ = recordEffect s r := by
  rw [recordEffect_eq, PL.prodMat_conjTranspose]
  congr 1; funext i; exact siteEff_herm _ _ _ _

theorem recordEffect_idem (s : Finset (Fin n)) (r : ProductRecord n) :
    recordEffect s r * recordEffect s r = recordEffect s r := by
  rw [recordEffect_eq, PL.prodMat_mul]
  congr 1; funext i; exact siteEff_idem _ _ _ _

theorem traceSystem_psd {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (σ : Op (I × J)) (hσ : σ.PosSemidef) : (traceSystem σ).PosSemidef := by
  have : traceSystem σ = ∑ a : I, σ.submatrix (Prod.mk a) (Prod.mk a) := by
    ext i j; simp [traceSystem, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun a _ => hσ.submatrix _)

theorem trace_traceSystem {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (σ : Op (I × J)) : (traceSystem σ).trace = σ.trace := by
  simp only [Matrix.trace, Matrix.diag, traceSystem, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem recordWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (s : Finset (Fin n)) (r : ProductRecord n) : 0 ≤ recordWeight σ s r := by
  unfold recordWeight
  split_ifs
  · exact mul_nonneg (by positivity) (tr_proj_nonneg _ (traceSystem_psd σ hσ) _
      (recordEffect_herm s r) (recordEffect_idem s r))
  · exact le_refl 0

def coefR (s : Finset (Fin n)) (a : Fin n → Fin 3) (b : Fin n → Bool) (i : Fin n) : ℝ :=
  if i ∈ s then 1/3 else if a i = 0 ∧ b i = false then 1 else 0

theorem coefR_prod (s : Finset (Fin n)) (r : ProductRecord n) :
    (∏ i, coefR s r.1 r.2 i) =
      if ∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false then (3 : ℝ)^(-(s.card : ℤ)) else 0 := by
  split_ifs with h
  · have : ∀ i, coefR s r.1 r.2 i = if i ∈ s then 1/3 else 1 := by
      intro i; unfold coefR; split_ifs with h1 h2 <;> simp_all
    simp only [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, zpow_neg, zpow_natCast]
    rw [one_div, inv_pow]
  · push Not at h
    obtain ⟨i, hi, hr⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold coefR
    rw [if_neg hi, if_neg]
    intro hc; exact hr hc.1 hc.2

def siteH (s : Finset (Fin n)) (i : Fin n) (a : Fin 3) (b : Bool) : Matrix Bool Bool ℂ :=
  ((if i ∈ s then 1/3 else if a = 0 ∧ b = false then 1 else 0 : ℝ) : ℂ) •
    (if i ∈ s then (1/2 : ℂ) • (1 + (sign b : ℂ) • onePauli ⟨a.val+1, by omega⟩) else 1)

theorem siteH_sum (s : Finset (Fin n)) (i : Fin n) : ∑ a, ∑ b, siteH s i a b = 1 := by
  unfold siteH
  by_cases hi : i ∈ s
  · simp only [if_pos hi]
    ext x y
    simp only [Matrix.sum_apply, Fin.sum_univ_three, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, sign]
    cases x <;> cases y <;> simp [onePauli, Matrix.one_apply] <;> ring
  · simp only [if_neg hi]
    simp only [Fin.sum_univ_three, Fintype.sum_bool]
    simp

theorem recordWeight_sum (σ : Op (Qubits n × Qubits n)) (s : Finset (Fin n)) :
    ∑ r : ProductRecord n, recordWeight σ s r = (traceSystem σ).trace.re := by
  have e : ∀ r : ProductRecord n, recordWeight σ s r =
      ((((∏ i, coefR s r.1 r.2 i : ℝ) : ℂ) • recordEffect s r) * traceSystem σ).trace.re := by
    intro r
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, coefR_prod]
    unfold recordWeight
    split_ifs <;> simp
  simp only [e]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
  have key : ∑ r : ProductRecord n, (((∏ i, coefR s r.1 r.2 i : ℝ) : ℂ) • recordEffect s r) = 1 := by
    have e2 : ∀ r : ProductRecord n, (((∏ i, coefR s r.1 r.2 i : ℝ) : ℂ) • recordEffect s r) =
        PL.prodMat (fun i => siteH s i (r.1 i) (r.2 i)) := by
      intro r
      rw [recordEffect_eq, Complex.ofReal_prod, ← PL.prodMat_smul]
      rfl
    simp only [e2]
    ext x y
    rw [Matrix.sum_apply]
    simp only [PL.prodMat]
    rw [sum_prod_pair (fun i a b => siteH s i a b (x i) (y i))]
    have : ∀ i, ∑ a, ∑ b, siteH s i a b (x i) (y i) = (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
      intro i
      rw [← siteH_sum s i]
      simp [Matrix.sum_apply]
    simp only [this]
    have h1 := congrFun (congrFun (PL.prodMat_one (n := n)) x) y
    simpa [PL.prodMat] using h1
  rw [key, Matrix.one_mul]

theorem recordsWeight_nonneg {N : ℕ} (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (s : Finset (Fin n)) (r : Fin N → ProductRecord n) : 0 ≤ recordsWeight σ s r :=
  Finset.prod_nonneg (fun j _ => recordWeight_nonneg σ hσ s (r j))

theorem recordsWeight_sum {N : ℕ} (σ : Op (Qubits n × Qubits n)) (h1 : σ.trace.re = 1)
    (s : Finset (Fin n)) : ∑ r : Fin N → ProductRecord n, recordsWeight σ s r = 1 := by
  unfold recordsWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) r => recordWeight σ s r)]
  simp [recordWeight_sum, trace_traceSystem, h1]


section D

theorem half_proj' {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) (hP : P * P = 1)
    (c : ℂ) (hc : c * c = 1) :
    ((1/2 : ℂ) • (1 + c • P)) * ((1/2 : ℂ) • (1 + c • P)) = (1/2 : ℂ) • (1 + c • P) := by
  rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, hc]
  module

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem swap_herm : (swapMatrix : Op (I × I))ᴴ = swapMatrix := by
  ext i j
  simp only [Matrix.conjTranspose_apply, swapMatrix]
  by_cases h : i.1 = j.2 ∧ i.2 = j.1
  · rw [if_pos ⟨h.2.symm, h.1.symm⟩, if_pos h]; simp
  · rw [if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), if_neg h]; simp

theorem swap_sq : (swapMatrix : Op (I × I)) * swapMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, swapMatrix, Fintype.sum_prod_type, Matrix.one_apply]
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp only [ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_zero, Prod.mk.injEq]
  simp [Finset.sum_ite_eq, eq_comm]

theorem trace_swap_kron (σ : Op I) :
    ((swapMatrix : Op (I × I)) * (σ ⊗ₖ σ)).trace = (σ * σ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapMatrix, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq]
  rw [Finset.sum_comm]

theorem tr_proj_nonneg' {J : Type*} [Fintype J] [DecidableEq J]
    (σ : Matrix J J ℂ) (hσ : σ.PosSemidef) (E : Matrix J J ℂ) (hE : Eᴴ = E) (hEE : E * E = E) :
    0 ≤ (E * σ).trace.re := by
  have h := (hσ.conjTranspose_mul_mul_same E).trace_nonneg
  have e : (E * σ).trace = (Eᴴ * σ * E).trace := by
    rw [hE, Matrix.trace_mul_comm (E * σ) E, ← Matrix.mul_assoc, hEE]
  rw [e]
  exact (Complex.le_def.mp h).1

variable {n : ℕ}

theorem swapWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef) (b : Bool) :
    0 ≤ swapWeight σ b := by
  unfold swapWeight
  have hk : (σ ⊗ₖ σ).PosSemidef := hσ.kronecker hσ
  have hc : (sign b : ℂ) * (sign b : ℂ) = 1 := by unfold sign; split_ifs <;> norm_num
  refine tr_proj_nonneg' _ hk _ ?_ (half_proj' _ swap_sq _ hc)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, swap_herm]
  simp [sign]

theorem swapWeight_eq (σ : Op (Qubits n × Qubits n)) (h1 : σ.trace = 1) (b : Bool) :
    swapWeight σ b = (1 + sign b * (σ * σ).trace.re) / 2 := by
  unfold swapWeight
  have e1 : (Matrix.kronecker σ σ).trace = 1 := by
    rw [Matrix.kronecker, Matrix.trace_kronecker, h1, one_mul]
  have e2 : ((swapMatrix : Op ((Qubits n × Qubits n) × (Qubits n × Qubits n))) *
      Matrix.kronecker σ σ).trace = (σ * σ).trace := by
    rw [Matrix.kronecker]; exact trace_swap_kron σ
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, e1, e2, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.one_im]
  norm_num
  ring

theorem swapWeight_sum (σ : Op (Qubits n × Qubits n)) (h1 : σ.trace = 1) :
    ∑ b, swapWeight σ b = 1 := by
  rw [Fintype.sum_bool, swapWeight_eq σ h1, swapWeight_eq σ h1]
  simp [sign]; ring

theorem pauli_trace_real (ρ : Op (Qubits n)) (hρ : ρ.IsHermitian) (p : Pauli n) :
    (pauliMatrix p * ρ).trace = (((pauliMatrix p * ρ).trace.re : ℝ) : ℂ) := by
  have h : star ((pauliMatrix p * ρ).trace) = (pauliMatrix p * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (PL.pauliMatrix_isHermitian p).eq, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im h
    simp at this
    linarith

theorem functional_eq (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef) (h1 : σ.trace.re = 1) :
    functional σ = (σ * σ).trace.re + marginalG σ / 2 := by
  set ρ := traceSystem σ with hρdef
  have hρ : ρ.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, ρ, traceSystem, star_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have := congrFun (congrFun hσ.isHermitian (a, i)) (a, j)
    rw [Matrix.conjTranspose_apply] at this
    exact this
  have htr : ρ.trace.re = 1 := by
    rw [hρdef]
    simp only [Matrix.trace, Matrix.diag, traceSystem, Fintype.sum_prod_type] at h1 ⊢
    rw [Finset.sum_comm]; exact h1
  have key : (ρ * ρ).trace = ∑ p, ((marginalCoefficient σ p : ℝ) : ℂ)^2 / 2^n := by
    nth_rewrite 1 [PL.pauli_expansion ρ]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliCoefficient,
      pauli_trace_real ρ hρ p]
    unfold marginalCoefficient
    rw [← hρdef]
    ring
  have hre : (2:ℝ)^n * (ρ * ρ).trace.re = ∑ p, (marginalCoefficient σ p)^2 := by
    rw [key, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [show ((marginalCoefficient σ p : ℝ) : ℂ)^2 / 2^n =
      (((marginalCoefficient σ p)^2 / 2^n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    field_simp
  have h0 : marginalCoefficient σ 0 = 1 := by
    unfold marginalCoefficient; rw [PL.pauliMatrix_zero, Matrix.one_mul, ← hρdef, htr]
  have hsum : ∑ p, (marginalCoefficient σ p)^2 = 1 + marginalG σ := by
    unfold marginalG
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Pauli n)), h0]
    ring
  unfold functional
  rw [← hρdef, hre, hsum]
  ring

theorem candidateG_le (σ : Op (Qubits n × Qubits n)) (k m : ℕ) (q : Fin m → Pauli n) :
    candidateG σ (candidateSet k q) ≤ marginalG σ := by
  unfold candidateG marginalG
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [candidateSet, Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨hp.2.1, Finset.mem_univ _⟩
  · intro p _ _; positivity


end D

theorem jumpState_psd {n k : ℕ} (hn : 1 ≤ n) (g : Super (Qubits n) (Qubits n))
    (hl : LocalGenerator k g) (hp : 0 < rate g) : (jumpState g hp).PosSemidef := by
  obtain ⟨r, hr, -⟩ := hl
  have h := (canonical_jump_block hn r).2.1
  subst hr
  unfold jumpState
  rw [← h]
  apply Matrix.PosSemidef.smul
  · unfold representationC
    apply Matrix.posSemidef_sum
    intro a _
    have : outer (ket (r.jump a)) (ket (r.jump a)) =
        Matrix.vecMulVec (ket (r.jump a)) (star (ket (r.jump a))) := by
      ext i j; simp [outer, Matrix.vecMulVec_apply]
    rw [this]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · have : (0:ℝ) ≤ (rate (generator r))⁻¹ := inv_nonneg.mpr hp.le
    rw [show ((rate (generator r) : ℂ))⁻¹ = (((rate (generator r))⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr this

theorem jumpState_trace {n : ℕ} (g : Super (Qubits n) (Qubits n)) (hp : 0 < rate g) :
    (jumpState g hp).trace.re = 1 := by
  unfold jumpState
  rw [Matrix.trace_smul, smul_eq_mul,
    show ((rate g : ℂ))⁻¹ = (((rate g)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  unfold rate at hp ⊢
  field_simp

theorem trace_eq_one_of {I : Type*} [Fintype I] [DecidableEq I] (σ : Matrix I I ℂ)
    (hσ : σ.PosSemidef) (h1 : σ.trace.re = 1) : σ.trace = 1 := by
  have h := Complex.le_def.mp hσ.trace_nonneg
  apply Complex.ext
  · simpa using h1
  · simpa using h.2.symm

/-! Bell weights -/

theorem bellWeight_nonneg {n : ℕ} (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (p : Pauli n) : 0 ≤ bellWeight σ p := by
  unfold bellWeight
  let v := ket (pauliMatrix p)
  let B : Matrix Unit (Qubits n × Qubits n) ℂ := Matrix.of fun _ j => star (v j)
  have : outer v v = Bᴴ * B := by
    ext i j; rw [Matrix.mul_apply]; simp [outer, B, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [this]
  exact tr_factor_nonneg σ hσ B

theorem bellWeight_sum {n : ℕ} (σ : Op (Qubits n × Qubits n)) :
    ∑ p, bellWeight σ p = σ.trace.re := by
  unfold bellWeight
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, PL.bell_completeness, Matrix.one_mul]

theorem discoveryWeight_nonneg {n m : ℕ} (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (q : Fin m → Pauli n) : 0 ≤ discoveryWeight σ q :=
  Finset.prod_nonneg (fun j _ => bellWeight_nonneg σ hσ (q j))

theorem discoveryWeight_sum {n m : ℕ} (σ : Op (Qubits n × Qubits n)) (h1 : σ.trace.re = 1) :
    ∑ q : Fin m → Pauli n, discoveryWeight σ q = 1 := by
  unfold discoveryWeight
  rw [← Fintype.prod_sum (fun (_ : Fin m) p => bellWeight σ p)]
  simp [bellWeight_sum, h1]



theorem two_point_mgf (μ t : ℝ) (h1 : -1 ≤ μ) (h2 : μ ≤ 1) :
    (1 + μ)/2 * Real.exp (t * (1 - μ)) + (1 - μ)/2 * Real.exp (t * (-1 - μ)) ≤
      Real.exp (t^2/2) := by
  let ν : Measure Bool := ENNReal.ofReal ((1+μ)/2) • Measure.dirac false +
    ENNReal.ofReal ((1-μ)/2) • Measure.dirac true
  have hp : 0 ≤ (1+μ)/2 := by linarith
  have hq : 0 ≤ (1-μ)/2 := by linarith
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp hq]
    rw [show (1 + μ) / 2 + (1 - μ) / 2 = (1:ℝ) by ring]
    simp
  have : IsFiniteMeasure (ENNReal.ofReal ((1+μ)/2) • Measure.dirac false) :=
    ⟨by simp [Measure.smul_apply]⟩
  have : IsFiniteMeasure (ENNReal.ofReal ((1-μ)/2) • Measure.dirac true) :=
    ⟨by simp [Measure.smul_apply]⟩
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂ν = (1+μ)/2 * f false + (1-μ)/2 * f true := by
    intro f
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]
    simp [smul_eq_mul]
  let X : Bool → ℝ := fun b => if b then -1 else 1
  have hm : AEMeasurable X ν := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ b ∂ν, X b ∈ Set.Icc (-1:ℝ) 1 :=
    ae_of_all _ (fun b => by cases b <;> simp [X])
  have H := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le t
  have hEX : ν[X] = μ := by rw [hint]; simp [X]; ring
  unfold mgf at H
  rw [hint, hEX] at H
  have hc : ((‖(1:ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
    have : ‖(1:ℝ) - -1‖₊ = 2 := by
      rw [show (1:ℝ) - -1 = 2 by norm_num]; simp
    rw [this]; norm_num
  rw [hc] at H
  simp only [X] at H
  convert H using 2 <;> simp

theorem swap_mgf (s : ℕ) (μ t : ℝ) (h1 : -1 ≤ μ) (h2 : μ ≤ 1) :
    ∑ b : Fin s → Bool, (∏ j, (1 + sign (b j) * μ)/2) *
      Real.exp (t * ∑ j, (sign (b j) - μ)) ≤ Real.exp ((s:ℝ) * t^2/2) := by
  have e : ∀ b : Fin s → Bool, (∏ j, (1 + sign (b j) * μ)/2) *
      Real.exp (t * ∑ j, (sign (b j) - μ)) =
      ∏ j, ((1 + sign (b j) * μ)/2 * Real.exp (t * (sign (b j) - μ))) := by
    intro b
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  simp only [e]
  rw [← Fintype.prod_sum (fun (_ : Fin s) c => (1 + sign c * μ)/2 * Real.exp (t * (sign c - μ)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : ∑ c : Bool, (1 + sign c * μ)/2 * Real.exp (t * (sign c - μ)) ≤ Real.exp (t^2/2) := by
    rw [Fintype.sum_bool]
    have := two_point_mgf μ t h1 h2
    simp only [sign, if_true, Bool.false_eq_true, if_false]
    convert this using 1
    rw [add_comm]; ring_nf
  have h0 : 0 ≤ ∑ c : Bool, (1 + sign c * μ)/2 * Real.exp (t * (sign c - μ)) := by
    apply Finset.sum_nonneg; intro c _
    apply mul_nonneg _ (Real.exp_pos _).le
    unfold sign; split_ifs <;> linarith
  calc _ ≤ (Real.exp (t^2/2))^s := pow_le_pow_left₀ h0 hc s
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

theorem hoeffding_swap (s : ℕ) (hs : 0 < s) (μ a : ℝ) (h1 : -1 ≤ μ) (h2 : μ ≤ 1) (ha : 0 ≤ a) :
    ∑ b : Fin s → Bool, (∏ j, (1 + sign (b j) * μ)/2) *
      (if a < |(∑ j, sign (b j)) / (s:ℝ) - μ| then (1:ℝ) else 0) ≤
      2 * Real.exp (-((s:ℝ) * a^2/2)) := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hw : ∀ b : Fin s → Bool, 0 ≤ ∏ j, (1 + sign (b j) * μ)/2 := by
    intro b; apply Finset.prod_nonneg; intro j _
    unfold sign; split_ifs <;> linarith
  have hind : ∀ b : Fin s → Bool,
      (if a < |(∑ j, sign (b j)) / (s:ℝ) - μ| then (1:ℝ) else 0) ≤
      Real.exp (-((s:ℝ) * a^2)) * Real.exp (a * ∑ j, (sign (b j) - μ)) +
      Real.exp (-((s:ℝ) * a^2)) * Real.exp ((-a) * ∑ j, (sign (b j) - μ)) := by
    intro b
    set D := ∑ j, (sign (b j) - μ) with hD
    have hDs : (∑ j, sign (b j)) / (s:ℝ) - μ = D / s := by
      rw [hD, Finset.sum_sub_distrib]; simp; field_simp
    rw [hDs]
    split_ifs with h
    · rw [abs_div, abs_of_pos hsR, lt_div_iff₀ hsR] at h
      rw [← Real.exp_add, ← Real.exp_add]
      rcases le_or_gt 0 D with hD0 | hD0
      · rw [abs_of_nonneg hD0] at h
        have : 0 ≤ -((s:ℝ) * a^2) + a * D := by nlinarith
        have := Real.add_one_le_exp (-((s:ℝ) * a^2) + a * D)
        have := Real.exp_pos (-((s:ℝ) * a^2) + -a * D)
        linarith
      · rw [abs_of_neg hD0] at h
        have : 0 ≤ -((s:ℝ) * a^2) + -a * D := by nlinarith
        have := Real.add_one_le_exp (-((s:ℝ) * a^2) + -a * D)
        have := Real.exp_pos (-((s:ℝ) * a^2) + a * D)
        linarith
    · positivity
  calc _ ≤ ∑ b : Fin s → Bool, (∏ j, (1 + sign (b j) * μ)/2) *
        (Real.exp (-((s:ℝ) * a^2)) * Real.exp (a * ∑ j, (sign (b j) - μ)) +
         Real.exp (-((s:ℝ) * a^2)) * Real.exp ((-a) * ∑ j, (sign (b j) - μ))) :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hind b) (hw b))
    _ = Real.exp (-((s:ℝ) * a^2)) * (∑ b : Fin s → Bool, (∏ j, (1 + sign (b j) * μ)/2) *
          Real.exp (a * ∑ j, (sign (b j) - μ))) +
        Real.exp (-((s:ℝ) * a^2)) * (∑ b : Fin s → Bool, (∏ j, (1 + sign (b j) * μ)/2) *
          Real.exp ((-a) * ∑ j, (sign (b j) - μ))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_); ring
    _ ≤ Real.exp (-((s:ℝ) * a^2)) * Real.exp ((s:ℝ) * a^2/2) +
        Real.exp (-((s:ℝ) * a^2)) * Real.exp ((s:ℝ) * (-a)^2/2) := by
        gcongr
        · exact swap_mgf s μ a h1 h2
        · exact swap_mgf s μ (-a) h1 h2
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf



theorem approx_pos (k : ℕ) (hk : 1 ≤ k) : 0 < approximationConstant k := by
  unfold approximationConstant
  have : (4:ℝ) ≤ 4^k := by
    calc (4:ℝ) = 4^1 := by norm_num
      _ ≤ 4^k := pow_le_pow_right₀ (by norm_num) hk
  have := Real.exp_pos 1
  apply div_pos _ this
  have : (0:ℝ) < 16^k := by positivity
  nlinarith

theorem beta_pos : 0 < beta := by unfold beta; norm_num

theorem disc_ge (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    1 ≤ discoveryCount k δ ∧
    2 * approximationConstant k / (beta * δ) ≤ (discoveryCount k δ : ℝ) := by
  have hA := approx_pos k hk
  have hpos : 0 < 2 * approximationConstant k / (beta * δ) := by
    have := beta_pos; positivity
  refine ⟨?_, Nat.le_ceil _⟩
  exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hpos))

theorem markov_arith (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    2 / δ * (2 * (16 : ℝ)^k * ((4 : ℝ)^k - 1) / (Real.exp 1 * (discoveryCount k δ : ℝ))) ≤
      beta := by
  obtain ⟨h1, h2⟩ := disc_ge k hk δ hδ
  have hA := approx_pos k hk
  have hb := beta_pos
  have hm : (0:ℝ) < discoveryCount k δ := by exact_mod_cast h1
  have e : 2 * (16 : ℝ)^k * ((4 : ℝ)^k - 1) / (Real.exp 1 * (discoveryCount k δ : ℝ)) =
      approximationConstant k / discoveryCount k δ := by
    unfold approximationConstant; rw [div_div]
  rw [e]
  rw [div_le_iff₀ (mul_pos hb hδ)] at h2
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hδ hm)]
  nlinarith

theorem record_ge (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) :
    2 ≤ recordCount k δ ∧
    32 * (6 : ℝ)^k * ((2 : ℝ)^k - 1) / (beta * δ^2) ≤ (recordCount k δ : ℝ) ∧
    8 * (6 : ℝ)^k * (4 : ℝ)^k * (discoveryCount k δ : ℝ) / (Real.sqrt beta * δ) ≤
      (recordCount k δ : ℝ) := by
  have hX : 32 * (6 : ℝ)^k * ((2 : ℝ)^k - 1) / (beta * δ^2) ≤ (recordCount k δ : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hY : 8 * (6 : ℝ)^k * (4 : ℝ)^k * (discoveryCount k δ : ℝ) / (Real.sqrt beta * δ) ≤
      (recordCount k δ : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  refine ⟨?_, hX, hY⟩
  have h6 : (1:ℝ) ≤ 6^k := one_le_pow₀ (by norm_num)
  have h2 : (2:ℝ) ≤ 2^k := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have hbd : beta * δ^2 ≤ 1/300 := by
    unfold beta
    have : δ^2 ≤ 1 := by nlinarith
    nlinarith
  have hbd0 : 0 < beta * δ^2 := by have := beta_pos; positivity
  have : (2:ℝ) ≤ 32 * (6 : ℝ)^k * ((2 : ℝ)^k - 1) / (beta * δ^2) := by
    rw [le_div_iff₀ hbd0]; nlinarith
  have h3 : (2:ℝ) ≤ (recordCount k δ : ℝ) := le_trans this hX
  exact_mod_cast h3

theorem cheb_arith (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) :
    (4 * (6 : ℝ)^k * ((2 : ℝ)^k - 1) / (recordCount k δ : ℝ) +
      4 * (16 : ℝ)^k * (6 : ℝ)^(2*k) * (discoveryCount k δ : ℝ)^2 / (recordCount k δ : ℝ)^2) /
      (δ/2)^2 ≤ 3 * beta / 4 := by
  obtain ⟨hN2, hX, hY⟩ := record_ge k hk δ hδ hδ1
  have hN2' : (2:ℝ) ≤ (recordCount k δ : ℝ) := by exact_mod_cast hN2
  set N : ℝ := (recordCount k δ : ℝ) with hNdef
  set m : ℝ := (discoveryCount k δ : ℝ) with hmdef
  have hN : 0 < N := by linarith
  have hb := beta_pos
  have hsb : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hb
  have hsb2 : Real.sqrt beta ^ 2 = beta := Real.sq_sqrt hb.le
  have h6 : (0:ℝ) < 6^k := by positivity
  have h16 : (0:ℝ) < 16^k := by positivity
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hc1 : (0:ℝ) ≤ 6^k * (2^k - 1) := by
    have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    nlinarith
  -- term 1
  have t1 : 4 * (6 : ℝ)^k * ((2 : ℝ)^k - 1) / N ≤ beta * δ^2 / 8 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < beta * δ^2)] at hX
    rw [div_le_iff₀ hN]
    nlinarith
  -- term 2
  have t2 : 4 * (16 : ℝ)^k * (6 : ℝ)^(2*k) * m^2 / N^2 ≤ beta * δ^2 / 16 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt beta * δ)] at hY
    have hY0 : 0 ≤ 8 * (6 : ℝ)^k * (4 : ℝ)^k * m := by positivity
    have hsq : (8 * (6 : ℝ)^k * (4 : ℝ)^k * m)^2 ≤ (N * (Real.sqrt beta * δ))^2 :=
      pow_le_pow_left₀ hY0 hY 2
    have e1 : (8 * (6 : ℝ)^k * (4 : ℝ)^k * m)^2 = 4 * (16 : ℝ)^k * (6 : ℝ)^(2*k) * m^2 * 16 := by
      have a1 : (16:ℝ)^k = (4^k)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have a2 : (6:ℝ)^(2*k) = (6^k)^2 := by rw [← pow_mul, mul_comm]
      rw [a1, a2]; ring
    have e2 : (N * (Real.sqrt beta * δ))^2 = N^2 * (beta * δ^2) := by
      rw [mul_pow, mul_pow, hsb2]
    rw [e1, e2] at hsq
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : (δ/2)^2 = δ^2/4 := by ring
  rw [this]
  nlinarith

theorem swap_ge (δ : ℝ) (hδ : 0 < δ) :
    0 < swapCount δ ∧ 2 * Real.exp (-((swapCount δ : ℝ) * (δ/2)^2/2)) ≤ beta := by
  have hb := beta_pos
  have hL : 0 < Real.log (2/beta) := by
    apply Real.log_pos; unfold beta; norm_num
  have hpos : 0 < 8 * δ⁻¹^2 * Real.log (2/beta) := by positivity
  refine ⟨Nat.ceil_pos.mpr hpos, ?_⟩
  have hs : 8 * δ⁻¹^2 * Real.log (2/beta) ≤ (swapCount δ : ℝ) := Nat.le_ceil _
  have hs2 : Real.log (2/beta) ≤ (swapCount δ : ℝ) * (δ/2)^2/2 := by
    have e : 8 * δ⁻¹^2 * Real.log (2/beta) * ((δ/2)^2/2) = Real.log (2/beta) := by
      field_simp; ring
    have := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (δ/2)^2/2)
    rw [e] at this; linarith
  have : Real.exp (-((swapCount δ : ℝ) * (δ/2)^2/2)) ≤ Real.exp (-Real.log (2/beta)) :=
    Real.exp_le_exp.mpr (by linarith)
  have e : Real.exp (-Real.log (2/beta)) = beta/2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [e] at this
  linarith


theorem clamp_close (B h t δ : ℝ) (h0 : 0 ≤ h) (hB : h ≤ B) (ht : |t - h| ≤ δ) :
    |min B (max 0 t) - h| ≤ δ := by
  rw [abs_le] at ht ⊢
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem fact_sum {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (w1 : A → ℝ)
    (w2 : A → B → ℝ) (w3 : C → ℝ) (f : A → B → C → ℝ) :
    ∑ x : A × (B × C), w1 x.1 * w2 x.1 x.2.1 * w3 x.2.2 * f x.1 x.2.1 x.2.2 =
      ∑ a, w1 a * ∑ b, w2 a b * ∑ c, w3 c * f a b c := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

theorem inner_alg {B C : Type*} [Fintype B] [Fintype C] (RW : B → ℝ) (SW : C → ℝ) (c : ℝ)
    (f2 : B → ℝ) (f3 : C → ℝ) (hR : ∑ r, RW r = 1) (hS : ∑ b, SW b = 1) :
    ∑ r, RW r * ∑ b, SW b * (1 - (c + f2 r + f3 b)) =
      1 - c - ∑ r, RW r * f2 r - ∑ b, SW b * f3 b := by
  have e1 : ∀ r, ∑ b, SW b * (1 - (c + f2 r + f3 b)) =
      (1 - c - f2 r) - ∑ b, SW b * f3 b := by
    intro r
    have : ∀ b, SW b * (1 - (c + f2 r + f3 b)) = (1 - c - f2 r) * SW b - SW b * f3 b :=
      fun b => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hS]
    ring
  simp only [e1]
  have : ∀ r, RW r * ((1 - c - f2 r) - ∑ b, SW b * f3 b) =
      (1 - c - ∑ b, SW b * f3 b) * RW r - RW r * f2 r := fun r => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hR]
  ring

theorem assemble {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (w1 : A → ℝ)
    (w2 : A → B → ℝ) (w3 : C → ℝ) (b0 b1 : A → ℝ) (b2 : A → B → ℝ) (b3 : C → ℝ)
    (β1 β2 β3 : ℝ) (hw1 : ∀ a, 0 ≤ w1 a) (hs1 : ∑ a, w1 a = 1) (hs2 : ∀ a, ∑ b, w2 a b = 1)
    (hs3 : ∑ c, w3 c = 1) (h0 : ∑ a, w1 a * b0 a = 0) (h1 : ∑ a, w1 a * b1 a ≤ β1)
    (h2 : ∀ a, 0 < w1 a → ∑ b, w2 a b * b2 a b ≤ β2) (h3 : ∑ c, w3 c * b3 c ≤ β3) :
    1 - β1 - β2 - β3 ≤ ∑ x : A × (B × C), w1 x.1 * w2 x.1 x.2.1 * w3 x.2.2 *
      (1 - (b0 x.1 + b1 x.1 + b2 x.1 x.2.1 + b3 x.2.2)) := by
  rw [fact_sum w1 w2 w3 (fun a b c => 1 - (b0 a + b1 a + b2 a b + b3 c))]
  have hin : ∀ a, w1 a * (1 - (b0 a + b1 a) - β2 - β3) ≤
      w1 a * ∑ b, w2 a b * ∑ c, w3 c * (1 - (b0 a + b1 a + b2 a b + b3 c)) := by
    intro a
    rw [inner_alg (w2 a) w3 (b0 a + b1 a) (b2 a) b3 (hs2 a) hs3]
    rcases (hw1 a).lt_or_eq with h' | h'
    · apply mul_le_mul_of_nonneg_left _ (hw1 a)
      have := h2 a h'
      linarith
    · rw [← h', zero_mul, zero_mul]
  refine le_trans ?_ (Finset.sum_le_sum (fun a _ => hin a))
  have : ∀ a, w1 a * (1 - (b0 a + b1 a) - β2 - β3) =
      (1 - β2 - β3) * w1 a - w1 a * b0 a - w1 a * b1 a := fun a => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, h0]
  linarith

theorem main_prob {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hp : 0 < rate g) :
    99/100 ≤ estimatorProbability (jumpState g hp) k δ
      (fun h => |h - functional (jumpState g hp)| ≤ δ) := by
  set σ := jumpState g hp with hσdef
  have hσ : σ.PosSemidef := jumpState_psd hn g hl hp
  have htr : σ.trace.re = 1 := jumpState_trace g hp
  have htr1 : σ.trace = 1 := trace_eq_one_of σ hσ htr
  set μ := (σ * σ).trace.re with hμdef
  have hμ1 : -1 ≤ μ := by
    have := swapWeight_nonneg σ hσ false
    rw [swapWeight_eq σ htr1] at this; simp [sign] at this; linarith
  have hμ2 : μ ≤ 1 := by
    have := swapWeight_nonneg σ hσ true
    rw [swapWeight_eq σ htr1] at this; simp [sign] at this; linarith
  set M := marginalG σ with hMdef
  have hfun : functional σ = μ + M/2 := functional_eq σ hσ htr
  obtain ⟨-, -, -, hf0, hfB⟩ := jump_state_locality_bounds hn hk g hl hp
  rw [← hσdef, hfun] at hf0 hfB
  obtain ⟨hm1, -⟩ := disc_ge k hk δ hδ
  obtain ⟨hN2, -, -⟩ := record_ge k hk δ hδ hδ1
  obtain ⟨hs0, hs⟩ := swap_ge δ hδ
  obtain ⟨hCA1, hCA2⟩ := candidate_approximation (m := discoveryCount k δ) hn hk hm1 g hl hp
  have hCV := conditional_variance (m := discoveryCount k δ) (N := recordCount k δ)
    hn hk hm1 hN2 g hl hp
  rw [← hσdef] at hCA1 hCA2 hCV
  have hb := beta_pos
  -- weights
  have hdW0 : ∀ q : Fin (discoveryCount k δ) → Pauli n, 0 ≤ discoveryWeight σ q :=
    fun q => discoveryWeight_nonneg σ hσ q
  have hdW1 : ∑ q : Fin (discoveryCount k δ) → Pauli n, discoveryWeight σ q = 1 :=
    discoveryWeight_sum σ htr
  have hRW0 : ∀ (q : Fin (discoveryCount k δ) → Pauli n) (r : Fin (recordCount k δ) → ProductRecord n),
      0 ≤ recordsWeight σ (discoveredSupport q) r :=
    fun q r => recordsWeight_nonneg σ hσ _ r
  have hRW1 : ∀ q : Fin (discoveryCount k δ) → Pauli n,
      ∑ r : Fin (recordCount k δ) → ProductRecord n, recordsWeight σ (discoveredSupport q) r = 1 :=
    fun q => recordsWeight_sum σ htr _
  have hSW0 : ∀ b : Fin (swapCount δ) → Bool, 0 ≤ ∏ j, swapWeight σ (b j) :=
    fun b => Finset.prod_nonneg (fun j _ => swapWeight_nonneg σ hσ (b j))
  have hSW1 : ∑ b : Fin (swapCount δ) → Bool, ∏ j, swapWeight σ (b j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (swapCount δ)) c => swapWeight σ c)]
    simp only [swapWeight_sum σ htr1, Finset.prod_const_one]
  -- indicators
  set b0 : (Fin (discoveryCount k δ) → Pauli n) → ℝ :=
    fun q => if ∃ j, k < weight (q j) then 1 else 0 with hb0
  set b1 : (Fin (discoveryCount k δ) → Pauli n) → ℝ :=
    fun q => if δ/2 < M - candidateG σ (candidateSet k q) then 1 else 0 with hb1
  set b2 : (Fin (discoveryCount k δ) → Pauli n) → (Fin (recordCount k δ) → ProductRecord n) → ℝ :=
    fun q r => if δ/2 < |uStatistic (candidateSet k q) r - candidateG σ (candidateSet k q)|
      then 1 else 0 with hb2
  set b3 : (Fin (swapCount δ) → Bool) → ℝ :=
    fun b => if δ/2 < |(∑ j, sign (b j)) / (swapCount δ : ℝ) - μ| then 1 else 0 with hb3
  have hb0n : ∀ q, 0 ≤ b0 q := fun q => by simp only [hb0]; split_ifs <;> norm_num
  have hb1n : ∀ q, 0 ≤ b1 q := fun q => by simp only [hb1]; split_ifs <;> norm_num
  have hb2n : ∀ q r, 0 ≤ b2 q r := fun q r => by simp only [hb2]; split_ifs <;> norm_num
  have hb3n : ∀ b, 0 ≤ b3 b := fun b => by simp only [hb3]; split_ifs <;> norm_num
  -- pointwise
  have hpt : ∀ x : EstimatorSample n k δ,
      discoveryWeight σ x.1 * recordsWeight σ (discoveredSupport x.1) x.2.1 *
        (∏ j, swapWeight σ (x.2.2 j)) *
        (1 - (b0 x.1 + b1 x.1 + b2 x.1 x.2.1 + b3 x.2.2)) ≤
      (if |estimatorValue k δ x - (μ + M/2)| ≤ δ then estimatorWeight σ k δ x else 0) := by
    intro x
    have hW : estimatorWeight σ k δ x = discoveryWeight σ x.1 *
        recordsWeight σ (discoveredSupport x.1) x.2.1 * (∏ j, swapWeight σ (x.2.2 j)) := rfl
    have hW0 : 0 ≤ estimatorWeight σ k δ x := by
      rw [hW]; exact mul_nonneg (mul_nonneg (hdW0 _) (hRW0 _ _)) (hSW0 _)
    rw [← hW]
    have hS0 := add_nonneg (add_nonneg (add_nonneg (hb0n x.1) (hb1n x.1)) (hb2n x.1 x.2.1))
      (hb3n x.2.2)
    by_cases hgood : |estimatorValue k δ x - (μ + M/2)| ≤ δ
    · rw [if_pos hgood]; nlinarith
    · rw [if_neg hgood]
      have hsum : 1 ≤ b0 x.1 + b1 x.1 + b2 x.1 x.2.1 + b3 x.2.2 := by
        by_contra hcon
        apply hgood
        have c0 : ¬ ∃ j, k < weight (x.1 j) := by
          intro h; apply hcon; simp only [hb0, if_pos h]; linarith [hb1n x.1, hb2n x.1 x.2.1, hb3n x.2.2]
        have c1 : ¬ δ/2 < M - candidateG σ (candidateSet k x.1) := by
          intro h; apply hcon; simp only [hb1, if_pos h]; linarith [hb0n x.1, hb2n x.1 x.2.1, hb3n x.2.2]
        have c2 : ¬ δ/2 < |uStatistic (candidateSet k x.1) x.2.1 -
            candidateG σ (candidateSet k x.1)| := by
          intro h; apply hcon; simp only [hb2, if_pos h]; linarith [hb0n x.1, hb1n x.1, hb3n x.2.2]
        have c3 : ¬ δ/2 < |(∑ j, sign (x.2.2 j)) / (swapCount δ : ℝ) - μ| := by
          intro h; apply hcon; simp only [hb3, if_pos h]; linarith [hb0n x.1, hb1n x.1, hb2n x.1 x.2.1]
        push Not at c1 c2 c3
        have hGC := candidateG_le σ k (discoveryCount k δ) x.1
        unfold estimatorValue
        rw [if_neg c0]
        apply clamp_close _ _ _ _ hf0 hfB
        rw [abs_le] at c2 c3 ⊢
        constructor <;> linarith [c2.1, c2.2, c3.1, c3.2]
      nlinarith
  -- T3 (Hoeffding)
  have hT3 : ∑ b : Fin (swapCount δ) → Bool, (∏ j, swapWeight σ (b j)) * b3 b ≤ beta := by
    have e : ∀ b : Fin (swapCount δ) → Bool, ∏ j, swapWeight σ (b j) =
        ∏ j, (1 + sign (b j) * μ)/2 := fun b => by simp only [swapWeight_eq σ htr1, hμdef]
    simp only [e, hb3]
    exact le_trans (hoeffding_swap (swapCount δ) hs0 μ (δ/2) hμ1 hμ2 (by linarith)) hs
  -- T2 (Chebyshev)
  have hT2 : ∀ q : Fin (discoveryCount k δ) → Pauli n, 0 < discoveryWeight σ q →
      ∑ r, recordsWeight σ (discoveredSupport q) r * b2 q r ≤ 3 * beta / 4 := by
    intro q hq
    obtain ⟨hmean, hvar⟩ := hCV q hq
    have hpt2 : ∀ r : Fin (recordCount k δ) → ProductRecord n, recordsWeight σ (discoveredSupport q) r * b2 q r ≤
        recordsWeight σ (discoveredSupport q) r *
          (uStatistic (candidateSet k q) r - conditionalMean σ k q (recordCount k δ))^2 / (δ/2)^2 := by
      intro r
      rw [hmean, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (hRW0 q r)
      simp only [hb2]
      split_ifs with h
      · rw [le_div_iff₀ (by positivity), one_mul]
        have := pow_le_pow_left₀ (by linarith) h.le 2
        rwa [sq_abs] at this
      · positivity
    calc _ ≤ ∑ r : Fin (recordCount k δ) → ProductRecord n, recordsWeight σ (discoveredSupport q) r *
          (uStatistic (candidateSet k q) r - conditionalMean σ k q (recordCount k δ))^2 / (δ/2)^2 :=
          Finset.sum_le_sum (fun r _ => hpt2 r)
      _ = conditionalVariance σ k q (recordCount k δ) / (δ/2)^2 := by
          rw [← Finset.sum_div]; rfl
      _ ≤ _ := by
          refine le_trans ?_ (cheb_arith k hk δ hδ hδ1)
          exact div_le_div_of_nonneg_right hvar (by positivity)
  -- T1 (Markov)
  have hT1 : ∑ q, discoveryWeight σ q * b1 q ≤ beta := by
    have hpt1 : ∀ q : Fin (discoveryCount k δ) → Pauli n, discoveryWeight σ q * b1 q ≤
        2 / δ * (discoveryWeight σ q * (M - candidateG σ (candidateSet k q))) := by
      intro q
      have hGC := candidateG_le σ k (discoveryCount k δ) q
      have := hdW0 q
      simp only [hb1]
      split_ifs with h
      · have : 1 ≤ 2 / δ * (M - candidateG σ (candidateSet k q)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
        nlinarith
      · rw [mul_zero]; apply mul_nonneg (by positivity); nlinarith
    calc _ ≤ ∑ q : Fin (discoveryCount k δ) → Pauli n,
          2 / δ * (discoveryWeight σ q * (M - candidateG σ (candidateSet k q))) :=
          Finset.sum_le_sum (fun q _ => hpt1 q)
      _ = 2 / δ * ∑ q : Fin (discoveryCount k δ) → Pauli n,
          discoveryWeight σ q * (M - candidateG σ (candidateSet k q)) := by rw [Finset.mul_sum]
      _ ≤ 2 / δ * (2 * (16 : ℝ)^k * ((4 : ℝ)^k - 1) / (Real.exp 1 * (discoveryCount k δ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCA2 (by positivity)
      _ ≤ beta := markov_arith k hk δ hδ
  -- T0
  have hT0 : ∑ q, discoveryWeight σ q * b0 q = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    simp only [hb0]
    split_ifs with h
    · have : discoveryWeight σ q = 0 := by
        rcases (hdW0 q).lt_or_eq with h' | h'
        · obtain ⟨j, hj⟩ := h
          have := (hCA1 q h').1 j
          omega
        · exact h'.symm
      rw [this, zero_mul]
    · ring
  -- assemble
  have hfinal : 1 - beta - 3 * beta / 4 - beta ≤ estimatorProbability σ k δ
      (fun h => |h - functional σ| ≤ δ) := by
    unfold estimatorProbability
    rw [hfun]
    refine le_trans ?_ (Finset.sum_le_sum (fun x _ => hpt x))
    have H := assemble (fun q => discoveryWeight σ q)
      (fun q r => recordsWeight σ (discoveredSupport q) r)
      (fun b => ∏ j, swapWeight σ (b j)) b0 b1 b2 b3 beta (3 * beta / 4) beta
      hdW0 hdW1 hRW1 hSW1 hT0 hT1 hT2 hT3
    convert H using 3
  refine le_trans ?_ hfinal
  unfold beta; norm_num

end LindbladTolerant.Testing.E43

open LindbladTolerant.Testing in
theorem solution :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ copyConstant k ∧
    ∀ n : ℕ, 1 ≤ n → ∀ delta : ℝ, 0 < delta → delta ≤ 1/16 →
      copyCount k delta ≤ ⌈copyConstant k * delta⁻¹^2⌉₊ ∧
      (∀ x : EstimatorSample n k delta,
        0 ≤ estimatorValue k delta x ∧ estimatorValue k delta x ≤ functionalBound k) ∧
      ∀ g : Super (Qubits n) (Qubits n), LocalGenerator k g → ∀ hp : 0 < rate g,
        99/100 ≤ estimatorProbability (jumpState g hp) k delta
          (fun h => |h - functional (jumpState g hp)| ≤ delta) := by
  intro k hk
  obtain ⟨h1, h2⟩ := copy_count_range_bound k hk
  refine ⟨h1, fun n hn delta hd0 hd1 => ?_⟩
  obtain ⟨h3, h4⟩ := h2 n hn delta hd0 hd1
  exact ⟨h3, h4, fun g hl hp => E43.main_prob hn hk delta hd0 hd1 g hl hp⟩
