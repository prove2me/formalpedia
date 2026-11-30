-- Prove2me | solution 1 for LindbladTolerant.Testing.PROT.estimator_effect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:09:19.877136+00:00
-- url     : https://prove2.me/submissions/ebfc2a1c-f0bd-4bdc-9eee-5153c7f90456

import Definitions.hex_b1.hex_c5.Def_LindbladTolerant_Testing_estimator
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2000
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
open scoped ComplexOrder Matrix BigOperators Kronecker

noncomputable section

namespace LindbladTolerant.Testing.EST
open LindbladTolerant.Testing Matrix

/-! ## Generic product-form operators -/
section G
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]

def gprod (A : ι → Op Z) : Op (ι → Z) := fun i j => ∏ c, A c (i c) (j c)

theorem gprod_mul (A B : ι → Op Z) : gprod A * gprod B = gprod (fun c => A c * B c) := by
  ext x y
  simp only [gprod, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem trace_gprod (A : ι → Op Z) : (gprod A).trace = ∏ c, (A c).trace := by
  simp only [Matrix.trace, Matrix.diag, gprod]
  rw [Fintype.prod_sum]

theorem gprod_conjTranspose (A : ι → Op Z) : (gprod A)ᴴ = gprod (fun c => (A c)ᴴ) := by
  ext x y
  simp [gprod, Matrix.conjTranspose_apply, star_prod]

open scoped MatrixOrder in
theorem gprod_posSemidef (A : ι → Op Z) (h : ∀ c, (A c).PosSemidef) :
    (gprod A).PosSemidef := by
  have : ∀ c, ∃ B : Op Z, A c = star B * B := fun c =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h c).nonneg
  choose B hB using this
  have e : gprod A = (gprod B)ᴴ * gprod B := by
    rw [gprod_conjTranspose, gprod_mul]
    congr 1
    funext c
    rw [hB c]; rfl
  rw [e]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem gprod_sum {X : Type*} [Fintype X] [DecidableEq X] (A : ι → X → Op Z) :
    ∑ x : ι → X, gprod (fun c => A c (x c)) = gprod (fun c => ∑ a, A c a) := by
  ext i j
  simp only [gprod, Matrix.sum_apply]
  rw [Fintype.prod_sum]

theorem gprod_one : gprod (fun _ : ι => (1 : Op Z)) = 1 := by
  ext x y
  simp only [gprod, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem gprod_smul (s : ι → ℂ) (A : ι → Op Z) :
    gprod (fun c => s c • A c) = (∏ c, s c) • gprod A := by
  ext x y
  simp [gprod, Finset.prod_mul_distrib]

end G

/-! ## Small matrix facts -/

theorem trace_mul_ofReal_re {I : Type*} [Fintype I] {A B : Op I} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : (A * B).trace.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linarith
  apply Complex.ext <;> simp [him]

theorem proj_posSemidef {I : Type*} [Fintype I] [DecidableEq I] (P : Op I)
    (hP : P.IsHermitian) (hPP : P * P = 1) (b : Bool) :
    ((1/2 : ℂ) • (1 + (sign b : ℂ) • P)).PosSemidef := by
  set Q : Op I := (1/2 : ℂ) • (1 + (sign b : ℂ) • P) with hQ
  have hs : ((sign b : ℝ) : ℂ) * ((sign b : ℝ) : ℂ) = 1 := by
    cases b <;> simp [sign]
  have hsr : star ((sign b : ℝ) : ℂ) = ((sign b : ℝ) : ℂ) := Complex.conj_ofReal _
  have hH : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hP.eq, hsr]
    congr 1
    simp
  have hI : Q * Q = Q := by
    rw [hQ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one, hPP, smul_add, smul_smul]
    cases b <;> simp [sign] <;> module
  have : Q = Qᴴ * Q := by rw [hH, hI]
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem sum_kron_left {α l m n' p : Type*} [Fintype α] (f : α → Matrix l m ℂ)
    (B : Matrix n' p ℂ) : (∑ a, f a) ⊗ₖ B = ∑ a, f a ⊗ₖ B := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

theorem sum_kron_right {α l m n' p : Type*} [Fintype α] (A : Matrix l m ℂ)
    (f : α → Matrix n' p ℂ) : A ⊗ₖ (∑ a, f a) = ∑ a, A ⊗ₖ f a := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

theorem trace_one_kron_mul {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Op J) (σ : Op (I × J)) :
    (((1 : Op I) ⊗ₖ A) * σ).trace = (A * traceSystem σ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, traceSystem, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  calc _ = ∑ y, ∑ x_1, A b x_1 * σ (y, x_1) (y, b) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx, Ne.symm hx]) (by simp)]
          simp
       _ = _ := Finset.sum_comm

/-! ## Reindexing the copies -/
section Split
variable {Y : Type*} [Fintype Y] [DecidableEq Y] (D R S : ℕ)

def gEq : (Fin D ⊕ Fin R) ⊕ (Fin S × Fin 2) ≃ Fin (D + R + 2 * S) :=
  (Equiv.sumCongr finSumFinEquiv ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans
    finSumFinEquiv

def psi : (Fin (D + R + 2 * S) → Y) ≃ ((Fin D → Y) × (Fin R → Y)) × (Fin S → Y × Y) :=
  ((Equiv.arrowCongr (gEq D R S).symm (Equiv.refl Y)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _)
      ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) (piFinTwoEquiv fun _ => Y))))

theorem psi_apply (i : Fin (D + R + 2 * S) → Y) : psi D R S i =
    ((fun a => i (gEq D R S (.inl (.inl a))), fun b => i (gEq D R S (.inl (.inr b)))),
      fun s => (i (gEq D R S (.inr (s, 0))), i (gEq D R S (.inr (s, 1))))) := rfl

theorem tpow_split (σ : Op Y) :
    (Matrix.of fun (i j : Fin (D + R + 2 * S) → Y) => ∏ c, σ (i c) (j c)) =
      ((gprod (fun _ : Fin D => σ) ⊗ₖ gprod (fun _ : Fin R => σ)) ⊗ₖ
        gprod (fun _ : Fin S => Matrix.kronecker σ σ)).submatrix (psi D R S) (psi D R S) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, psi_apply, Matrix.kronecker_apply, gprod]
  rw [← (gEq D R S).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, Finset.prod_mul_distrib, Matrix.kronecker_apply]

end Split

/-! ## The physical effects -/
variable {n : ℕ}

def bellEff (p : Pauli n) : Op (Qubits n × Qubits n) :=
  outer (ket (pauliMatrix p)) (ket (pauliMatrix p))

def recScale (s : Finset (Fin n)) : ℝ := (3 : ℝ) ^ (-(s.card : ℤ))

def recSite (s : Finset (Fin n)) (i : Fin n) (a : Fin 3) (b : Bool) : Op Bool :=
  if i ∈ s then (1/2 : ℂ) • (1 + (sign b : ℂ) • onePauli ⟨a.val + 1, by omega⟩)
  else if a = 0 ∧ b = false then 1 else 0

def recOp (s : Finset (Fin n)) (r : ProductRecord n) : Op (Qubits n × Qubits n) :=
  (1 : Op (Qubits n)) ⊗ₖ (((recScale s : ℝ) : ℂ) • gprod (fun i => recSite s i (r.1 i) (r.2 i)))

def swEff (b : Bool) : Op ((Qubits n × Qubits n) × (Qubits n × Qubits n)) :=
  (1/2 : ℂ) • (1 + (sign b : ℂ) • swapMatrix)

theorem onePauli_mul_self (a : Fin 4) : onePauli a * onePauli a = 1 := by
  rw [PL.onePauli_mul, PL.mulLabel_self, PL.mulPhase_self, PL.onePauli_zero, one_smul]

theorem recSite_posSemidef (s : Finset (Fin n)) (i : Fin n) (a : Fin 3) (b : Bool) :
    (recSite s i a b).PosSemidef := by
  unfold recSite
  split_ifs
  · exact proj_posSemidef _ (PL.onePauli_isHermitian _) (onePauli_mul_self _) b
  · exact Matrix.PosSemidef.one
  · exact Matrix.PosSemidef.zero

theorem recOp_posSemidef (s : Finset (Fin n)) (r : ProductRecord n) :
    (recOp s r).PosSemidef := by
  unfold recOp
  refine Matrix.PosSemidef.kronecker Matrix.PosSemidef.one ?_
  refine Matrix.PosSemidef.smul (gprod_posSemidef _ (fun i => recSite_posSemidef _ _ _ _)) ?_
  exact Complex.zero_le_real.mpr (by unfold recScale; positivity)

theorem recSite_sum (s : Finset (Fin n)) (i : Fin n) :
    ∑ a : Fin 3, ∑ b : Bool, recSite s i a b = (if i ∈ s then (3 : ℂ) else 1) • 1 := by
  by_cases hi : i ∈ s
  · have h1 : ∀ a : Fin 3, ∑ b : Bool, recSite s i a b = 1 := by
      intro a; simp only [recSite, hi, if_true, Fintype.sum_bool, sign]; simp; module
    simp only [h1, hi, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]; norm_num
  · simp [recSite, hi, Fin.sum_univ_three, Fintype.sum_bool, Finset.filter_insert, Finset.filter_singleton]

theorem recOp_sum (s : Finset (Fin n)) : ∑ r : ProductRecord n, recOp s r = 1 := by
  unfold recOp
  rw [← sum_kron_right, ← Finset.smul_sum]
  have h1 : ∑ r : ProductRecord n, gprod (fun i => recSite s i (r.1 i) (r.2 i)) =
      gprod (fun i => ∑ a, ∑ b, recSite s i a b) := by
    rw [Fintype.sum_prod_type]
    have : ∀ r1 : Fin n → Fin 3, ∑ r2 : Fin n → Bool, gprod (fun i => recSite s i (r1 i) (r2 i)) =
        gprod (fun i => ∑ b, recSite s i (r1 i) b) := fun r1 =>
      gprod_sum (fun c b => recSite s c (r1 c) b)
    simp only [this]
    exact gprod_sum (fun c a => ∑ b, recSite s c a b)
  rw [h1]
  simp only [recSite_sum]
  rw [gprod_smul, gprod_one, smul_smul, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]
  have : ((recScale s : ℝ) : ℂ) * (3 : ℂ) ^ s.card = 1 := by
    unfold recScale
    rw [_root_.zpow_neg, zpow_natCast]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [this, one_smul, Matrix.one_kronecker_one]

theorem swapMatrix_isHermitian {I : Type*} [Fintype I] [DecidableEq I] :
    (swapMatrix : Op (I × I)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, swapMatrix]
  by_cases h : i.1 = j.2 ∧ i.2 = j.1
  · rw [if_pos ⟨h.2.symm, h.1.symm⟩, if_pos h]; simp
  · rw [if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), if_neg h]; simp

theorem swapMatrix_mul_self {I : Type*} [Fintype I] [DecidableEq I] :
    (swapMatrix : Op (I × I)) * swapMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, swapMatrix, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single i.2, Finset.sum_eq_single i.1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
    by_cases h1 : i.1 = b ∧ i.2 = a
    · by_cases h2 : a = j.2 ∧ b = j.1
      · exact absurd (Prod.ext (h1.1.trans h2.2) (h1.2.trans h2.1)) h
      · simp [h2]
    · simp [h1]

theorem swEff_posSemidef (b : Bool) : (swEff (n := n) b).PosSemidef :=
  proj_posSemidef _ swapMatrix_isHermitian swapMatrix_mul_self b

theorem swEff_sum : ∑ b : Bool, swEff (n := n) b = 1 := by
  simp only [Fintype.sum_bool, swEff, sign]
  simp
  module

theorem bellEff_posSemidef (p : Pauli n) : (bellEff p).PosSemidef := by
  have : bellEff p = vecMulVec (ket (pauliMatrix p)) (star (ket (pauliMatrix p))) := by
    ext i j; simp [bellEff, outer, vecMulVec]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

theorem bellEff_sum : ∑ p : Pauli n, bellEff p = 1 := PL.bell_completeness

/-! ## Born weights of the single effects -/
variable (σ : Op (Qubits n × Qubits n))

theorem bellEff_born (p : Pauli n) : (bellEff p * σ).trace.re = bellWeight σ p := by
  unfold bellWeight bellEff
  congr 2


theorem gprod_recSite_valid (s : Finset (Fin n)) (r : ProductRecord n)
    (hv : ∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false) :
    gprod (fun i => recSite s i (r.1 i) (r.2 i)) = recordEffect s r := by
  ext x y
  simp only [gprod, recordEffect]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s
  · simp only [recSite, hi, if_true, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  · obtain ⟨h1, h2⟩ := hv i hi
    simp [recSite, hi, h1, h2, Matrix.one_apply]

theorem gprod_recSite_invalid (s : Finset (Fin n)) (r : ProductRecord n)
    (hv : ¬ ∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false) :
    gprod (fun i => recSite s i (r.1 i) (r.2 i)) = 0 := by
  push Not at hv
  obtain ⟨i, hi, hc⟩ := hv
  ext x y
  simp only [gprod, Matrix.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [recSite, if_neg hi, if_neg (fun h => hc h.1 h.2)]
  rfl

theorem recOp_born (s : Finset (Fin n)) (r : ProductRecord n) :
    (recOp s r * σ).trace.re = recordWeight σ s r := by
  unfold recOp recordWeight
  rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.trace_smul, trace_one_kron_mul]
  split_ifs with hv
  · rw [gprod_recSite_valid s r hv, smul_eq_mul, Complex.re_ofReal_mul]
    unfold recScale
    congr 2
  · rw [gprod_recSite_invalid s r hv]
    simp

theorem swEff_born (b : Bool) : (swEff b * Matrix.kronecker σ σ).trace.re = swapWeight σ b := by
  unfold swEff swapWeight
  congr 2

theorem kron_isHermitian (hσ : σ.IsHermitian) : (Matrix.kronecker σ σ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [show Matrix.kronecker σ σ = σ ⊗ₖ σ from rfl, Matrix.conjTranspose_kronecker, hσ.eq]

theorem trace_submatrix_equiv' {I J : Type*} [Fintype I] [Fintype J] (M : Op I) (e : J ≃ I) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

/-! ## The estimator effect -/
section Main
variable (k : ℕ) (delta : ℝ)

def Ex (x : EstimatorSample n k delta) :
    Op (((Fin (discoveryCount k delta) → Qubits n × Qubits n) ×
      (Fin (recordCount k delta) → Qubits n × Qubits n)) ×
      (Fin (swapCount delta) → (Qubits n × Qubits n) × (Qubits n × Qubits n))) :=
  (gprod (fun a => bellEff (x.1 a)) ⊗ₖ
    gprod (fun b => recOp (discoveredSupport x.1) (x.2.1 b))) ⊗ₖ
    gprod (fun j => swEff (x.2.2 j))

theorem Ex_posSemidef (x : EstimatorSample n k delta) : (Ex k delta x).PosSemidef :=
  Matrix.PosSemidef.kronecker
    (Matrix.PosSemidef.kronecker (gprod_posSemidef _ fun _ => bellEff_posSemidef _)
      (gprod_posSemidef _ fun _ => recOp_posSemidef _ _))
    (gprod_posSemidef _ fun _ => swEff_posSemidef _)

theorem Ex_sum : ∑ x : EstimatorSample n k delta, Ex k delta x = 1 := by
  have hK : ∑ w : Fin (swapCount delta) → Bool, gprod (fun j => swEff (n := n) (w j)) = 1 := by
    have := gprod_sum (ι := Fin (swapCount delta)) (fun _ b => swEff (n := n) b)
    rw [this]; simp only [swEff_sum, gprod_one]
  have hH : ∀ q : Fin (discoveryCount k delta) → Pauli n,
      ∑ r : Fin (recordCount k delta) → ProductRecord n,
        gprod (fun b => recOp (discoveredSupport q) (r b)) = 1 := by
    intro q
    have := gprod_sum (ι := Fin (recordCount k delta)) (fun _ b => recOp (discoveredSupport q) b)
    rw [this]; simp only [recOp_sum, gprod_one]
  have hG : ∑ q : Fin (discoveryCount k delta) → Pauli n, gprod (fun a => bellEff (q a)) = 1 := by
    have := gprod_sum (ι := Fin (discoveryCount k delta)) (fun _ p => bellEff (n := n) p)
    rw [this]; simp only [bellEff_sum, gprod_one]
  unfold Ex
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [← sum_kron_right, hK, ← sum_kron_left, hH, hG, Matrix.one_kronecker_one]

theorem Ex_born (hσ : σ.IsHermitian) (x : EstimatorSample n k delta) :
    (Ex k delta x * ((gprod (fun _ => σ) ⊗ₖ gprod (fun _ => σ)) ⊗ₖ
      gprod (fun _ => Matrix.kronecker σ σ))).trace = ((estimatorWeight σ k delta x : ℝ) : ℂ) := by
  have h1 : ∀ p, (bellEff p * σ).trace = ((bellWeight σ p : ℝ) : ℂ) := fun p => by
    rw [← bellEff_born, trace_mul_ofReal_re (bellEff_posSemidef p).isHermitian hσ]
  have h2 : ∀ s r, (recOp s r * σ).trace = ((recordWeight σ s r : ℝ) : ℂ) := fun s r => by
    rw [← recOp_born, trace_mul_ofReal_re (recOp_posSemidef s r).isHermitian hσ]
  have h3 : ∀ b, (swEff b * Matrix.kronecker σ σ).trace = ((swapWeight σ b : ℝ) : ℂ) := fun b => by
    rw [← swEff_born, trace_mul_ofReal_re (swEff_posSemidef b).isHermitian (kron_isHermitian σ hσ)]
  unfold Ex
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Matrix.trace_kronecker, gprod_mul, gprod_mul, gprod_mul, trace_gprod, trace_gprod, trace_gprod]
  simp only [h1, h2, h3, estimatorWeight, discoveryWeight, recordsWeight]
  push_cast
  ring

def psiC : (Fin (copyCount k delta) → Qubits n × Qubits n) ≃
    ((Fin (discoveryCount k delta) → Qubits n × Qubits n) ×
      (Fin (recordCount k delta) → Qubits n × Qubits n)) ×
      (Fin (swapCount delta) → (Qubits n × Qubits n) × (Qubits n × Qubits n)) :=
  psi (discoveryCount k delta) (recordCount k delta) (swapCount delta)

theorem tpow_splitC :
    (Matrix.of fun (i j : Fin (copyCount k delta) → Qubits n × Qubits n) => ∏ c, σ (i c) (j c)) =
      ((gprod (fun _ : Fin (discoveryCount k delta) => σ) ⊗ₖ
        gprod (fun _ : Fin (recordCount k delta) => σ)) ⊗ₖ
        gprod (fun _ : Fin (swapCount delta) => Matrix.kronecker σ σ)).submatrix
          (psiC k delta) (psiC k delta) :=
  tpow_split _ _ _ σ

open Classical in
def FP (P : EstimatorSample n k delta → Prop) :
    Op (((Fin (discoveryCount k delta) → Qubits n × Qubits n) ×
      (Fin (recordCount k delta) → Qubits n × Qubits n)) ×
      (Fin (swapCount delta) → (Qubits n × Qubits n) × (Qubits n × Qubits n))) :=
  ∑ x, if P x then Ex k delta x else 0

theorem FP_posSemidef (P : EstimatorSample n k delta → Prop) : (FP k delta P).PosSemidef := by
  unfold FP
  refine Matrix.posSemidef_sum _ (fun x _ => ?_)
  split_ifs
  · exact Ex_posSemidef k delta x
  · exact Matrix.PosSemidef.zero

theorem FP_compl (P : EstimatorSample n k delta → Prop) :
    1 - FP k delta P = FP k delta (fun x => ¬ P x) := by
  unfold FP
  rw [← Ex_sum k delta, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : P x <;> simp [h]

open Classical in
theorem FP_born (hσ : σ.IsHermitian) (P : EstimatorSample n k delta → Prop) :
    ((FP k delta P).submatrix (psiC k delta) (psiC k delta) *
      Matrix.of (fun (i j : Fin (copyCount k delta) → Qubits n × Qubits n) =>
        ∏ c, σ (i c) (j c))).trace.re =
      ∑ x : EstimatorSample n k delta, if P x then estimatorWeight σ k delta x else 0 := by
  rw [tpow_splitC, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']
  unfold FP
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : P x
  · simp only [h, if_true]
    rw [Ex_born σ k delta hσ x, Complex.ofReal_re]
  · simp [h]

end Main
end LindbladTolerant.Testing.EST

open LindbladTolerant.Testing LindbladTolerant.Testing.EST in
theorem solution {n k : ℕ} (delta : ℝ) (event : ℝ → Prop) :
    ∃ E : Op (Fin (copyCount k delta) → Qubits n × Qubits n),
      E.PosSemidef ∧ (1 - E).PosSemidef ∧
      ∀ sigma : Op (Qubits n × Qubits n), sigma.IsHermitian →
        (E * Matrix.of (fun (i j : Fin (copyCount k delta) → Qubits n × Qubits n) =>
          ∏ c, sigma (i c) (j c))).trace.re =
            estimatorProbability sigma k delta event ∧
        ((1 - E) * Matrix.of (fun (i j : Fin (copyCount k delta) → Qubits n × Qubits n) =>
          ∏ c, sigma (i c) (j c))).trace.re =
            estimatorProbability sigma k delta (fun h => ¬ event h) := by
  let P : EstimatorSample n k delta → Prop := fun x => event (estimatorValue k delta x)
  have hc : (1 : Op (Fin (copyCount k delta) → Qubits n × Qubits n)) -
      (FP k delta P).submatrix (psiC k delta) (psiC k delta) =
      (FP k delta (fun x => ¬ P x)).submatrix (psiC k delta) (psiC k delta) := by
    rw [← FP_compl]
    ext i j
    simp [Matrix.one_apply, Equiv.apply_eq_iff_eq]
  refine ⟨(FP k delta P).submatrix (psiC k delta) (psiC k delta), ?_, ?_, ?_⟩
  · exact (FP_posSemidef k delta P).submatrix _
  · rw [hc]; exact (FP_posSemidef k delta _).submatrix _
  · intro sigma hs
    refine ⟨?_, ?_⟩
    · rw [FP_born sigma k delta hs P]
      unfold estimatorProbability
      congr 1
    · rw [hc, FP_born sigma k delta hs]
      unfold estimatorProbability
      congr 1
