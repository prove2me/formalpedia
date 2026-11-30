-- Prove2me | solution 1 for GL2QFT.Circuits.qftModN_sk_rot_zrot_poly
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T21:49:29.85583+00:00
-- url     : https://prove2.me/submissions/1b98d9b4-c395-49a0-bc81-3f55746cd9b3

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Theorems.hex_af.hex_08.Thm_QuantumMaxCutEnergy_tm2_of_polyprogram
import Theorems.hex_1e.hex_43.Thm_SKAlgorithm_Qudit_base_case
import Theorems.hex_94.hex_32.Thm_SKAlgorithm_Qudit_recursion_invariant
import Theorems.hex_2c.hex_30.Thm_SKAlgorithm_Qudit_eq_7_8
import Theorems.hex_e0.hex_4f.Thm_GL2QFT_Circuits_sk_cliffordT_isInstructionSet
import Theorems.hex_9a.hex_6b.Thm_GL2QFT_Circuits_sk_gc_poly_spec

set_option autoImplicit false

noncomputable section

open Classical
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT_QftModN_Aux

lemma norm_act_le_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖act A ψ‖ ≤ specNorm A * ‖ψ‖ := by
  simpa [act, specNorm] using Matrix.l2_opNorm_mulVec A ψ

lemma specNorm_le_of_act {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ : EuclideanSpace ℂ ι, ‖act A ψ‖ ≤ C * ‖ψ‖) :
    specNorm A ≤ C := by
  rw [specNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ψ => ?_
  change ‖WithLp.toLp 2 (A *ᵥ ψ.ofLp)‖ ≤ C * ‖ψ‖
  exact h ψ

lemma norm_sq_euclid {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ‖ψ‖ ^ 2 = ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 := by
  simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
    EuclideanSpace.norm_sq_eq ψ

lemma specNorm_submatrix_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι₂ ι₂ ℂ) (e : ι₁ ≃ ι₂) :
    specNorm (A.submatrix e e) ≤ specNorm A := by
  refine specNorm_le_of_act _ (norm_nonneg A) fun ψ => ?_
  let φ : EuclideanSpace ℂ ι₂ := WithLp.toLp 2 fun y => ψ.ofLp (e.symm y)
  have hact_norm : ‖act (A.submatrix e e) ψ‖ = ‖act A φ‖ := by
    have hsq : ‖act (A.submatrix e e) ψ‖ ^ 2 = ‖act A φ‖ ^ 2 := by
      simp only [norm_sq_euclid, act, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv e _ (fun k : ι₂ => ‖∑ j : ι₂, A k j * ψ.ofLp (e.symm j)‖ ^ 2)
        fun i => by
          congr 2
          exact Fintype.sum_equiv e _ (fun j : ι₂ => A (e i) j * ψ.ofLp (e.symm j))
            fun j => by simp]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hφ_norm : ‖φ‖ = ‖ψ‖ := by
    have hsq : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [norm_sq_euclid]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hact_norm, ← hφ_norm]
  exact norm_act_le_specNorm A φ

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * embedOp (instrApp g).gate.mat (instrApp g).wires := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  induction c₁ with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, circUnitary_cons, ih, circUnitary_cons, mul_assoc]

def mat1 (M : Matrix Bool Bool ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  M.submatrix (fun b => b 0) (fun b => b 0)

def zRotMat (w z : ℝ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  mat1 (Matrix.of fun r c =>
    match r, c with
    | false, false => (w : ℂ) - Complex.I * (z : ℂ)
    | false, true  => 0
    | true,  false => 0
    | true,  true  => (w : ℂ) + Complex.I * (z : ℂ))

def prepM (N : ℕ) : ℕ := if N = 1 then 0 else Nat.log 2 (N - 1) + 1

lemma prepM_bounds {N W : ℕ} (hN1 : 1 ≤ N) (hNW : N ≤ 2 ^ W) :
    prepM N ≤ W ∧ N ≤ 2 ^ prepM N ∧ (N ≠ 2 ^ prepM N → 2 ^ (prepM N - 1) < N ∧ 2 ≤ prepM N) := by
  dsimp only [prepM]
  split_ifs with h1
  · subst h1; exact ⟨Nat.zero_le W, by norm_num, fun h => absurd rfl h⟩
  · have hN2 : 2 ≤ N := by omega
    have hm1 : 1 ≤ N - 1 := by omega
    set k := Nat.log 2 (N - 1)
    have hpow_le : 2 ^ k ≤ N - 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : N - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N - 1)
    have hk_lt_W : k < W := by
      by_contra hge
      have hW_le : W ≤ k := Nat.le_of_not_lt hge
      have : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hW_le
      omega
    refine ⟨by omega, by omega, fun hne => ?_⟩
    have hltN : 2 ^ k < N := by omega
    have hm2 : 2 ≤ k + 1 := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hltN
      rw [hk0'] at hlt_pow hne
      omega
    exact ⟨by simpa using hltN, hm2⟩

lemma implements_self_of_specNorm_le {n : ℕ} (U Φ : Matrix (Qubits n) (Qubits n) ℂ) (ε : ℝ)
    (h : specNorm (U - Φ) ≤ ε) :
    Implements U (fun q => q) (fun q => q) Φ ε := by
  intro ψ
  have hemb : ∀ φ : EuclideanSpace ℂ (Qubits n), embedVec (fun q => q) φ = φ := fun φ => by
    apply WithLp.ofLp_injective
    funext y
    change (∑ x : Qubits n, if x = y then φ.ofLp x else 0) = φ.ofLp y
    simp
  rw [hemb, hemb]
  have hsub : act U ψ - WithLp.toLp 2 (Φ.mulVec ψ.ofLp) = act (U - Φ) ψ := by
    apply WithLp.ofLp_injective; funext y; simp [act, Matrix.sub_mulVec]
  rw [hsub]
  exact (norm_act_le_specNorm (U - Φ) ψ).trans (mul_le_mul_of_nonneg_right h (norm_nonneg ψ))

lemma prepM_eq_clog (N : ℕ) (hN1 : 1 ≤ N) : prepM N = Nat.clog 2 (4 * N) - 2 := by
  dsimp only [prepM]
  split_ifs with h1
  · subst h1; decide
  · have hN2 : 2 ≤ N := by omega
    set k := Nat.log 2 (N - 1)
    have hlo : 2 ^ k ≤ N - 1 := Nat.pow_log_le_self 2 (by omega : N - 1 ≠ 0)
    have hhi : N - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N - 1)
    have h4lo : 2 ^ (k + 2) < 4 * N := by
      have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; norm_num; ring
      omega
    have h4hi : 4 * N ≤ 2 ^ (k + 3) := by
      have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [pow_add]; norm_num; ring
      omega
    have hc1 : k + 2 < Nat.clog 2 (4 * N) := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr h4lo
    have hc2 : Nat.clog 2 (4 * N) ≤ k + 3 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h4hi
    omega

end GL2QFT_QftModN_Aux

section Part5_SK_Wrapper
open SKAlgorithm.Qudit
open GL2QFT_QftModN_Aux (circUnitary_append specNorm_submatrix_equiv zRotMat prepM)

namespace GL2QFT_QftModN_SK

namespace GL2QFT_SK_Sec1

/-! ### 1.1 Equivalences and Quaternions -/

def bEquiv : Fin 2 ≃ Bool where
  toFun i := i == 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def fqEquiv : Fin 2 ≃ Qubits 1 := bEquiv.trans q1Equiv.symm

def toFin2 (M : Matrix (Qubits 1) (Qubits 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix fqEquiv fqEquiv

def ofFin2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  A.submatrix fqEquiv.symm fqEquiv.symm

lemma toFin2_mul (M N : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 (M * N) = toFin2 M * toFin2 N := by
  ext i j
  simp only [toFin2, Matrix.mul_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv fqEquiv _ _ fun _ => rfl).symm

lemma toFin2_one : toFin2 (1 : Matrix (Qubits 1) (Qubits 1) ℂ) = 1 := by
  ext i j
  simp [toFin2, Matrix.one_apply, fqEquiv.apply_eq_iff_eq]

@[ext]
structure Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def quatMat (q : Quat) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.w : ℂ) - (q.z : ℂ) * Complex.I, -(q.y : ℂ) - (q.x : ℂ) * Complex.I;
     (q.y : ℂ) - (q.x : ℂ) * Complex.I, (q.w : ℂ) + (q.z : ℂ) * Complex.I]

def quatMul (a b : Quat) : Quat :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

def quatConj (a : Quat) : Quat := ⟨a.w, -a.x, -a.y, -a.z⟩
def quatSub (a b : Quat) : Quat := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def quatNormSq (a : Quat) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

lemma quatNormSq_nonneg (a : Quat) : 0 ≤ quatNormSq a := by
  unfold quatNormSq; positivity

lemma quatNormSq_mul (a b : Quat) : quatNormSq (quatMul a b) = quatNormSq a * quatNormSq b := by
  unfold quatNormSq quatMul; ring

lemma quatNormSq_conj (a : Quat) : quatNormSq (quatConj a) = quatNormSq a := by
  unfold quatNormSq quatConj; ring

lemma quatMat_sub (a b : Quat) : quatMat (quatSub a b) = quatMat a - quatMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat, quatSub] <;> ring

private lemma mat2_mul (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_eq_quatMat (a b c d : ℂ) (q : Quat)
    (h00 : a = (q.w : ℂ) - (q.z : ℂ) * Complex.I)
    (h01 : b = -(q.y : ℂ) - (q.x : ℂ) * Complex.I)
    (h10 : c = (q.y : ℂ) - (q.x : ℂ) * Complex.I)
    (h11 : d = (q.w : ℂ) + (q.z : ℂ) * Complex.I) :
    !![a, b; c, d] = quatMat q := by
  subst h00 h01 h10 h11; rfl

private lemma quatMat_real (r : ℝ) :
    quatMat ⟨r, 0, 0, 0⟩ = Matrix.diagonal (fun _ => (r : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]

lemma quatMat_mul (a b : Quat) : quatMat (quatMul a b) = quatMat a * quatMat b := by
  dsimp only [quatMat]
  rw [mat2_mul]
  symm
  apply mat2_eq_quatMat <;> dsimp only [quatMul] <;> push_cast <;> ring_nf <;> rw [Complex.I_sq] <;> ring

lemma quatMat_conj (a : Quat) : quatMat (quatConj a) = (quatMat a).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, quatConj, Matrix.conjTranspose_apply]

lemma quatMat_conj_mul_self (a : Quat) :
    (quatMat a).conjTranspose * quatMat a = Matrix.diagonal (fun _ => (quatNormSq a : ℂ)) := by
  rw [← quatMat_conj, ← quatMat_mul,
    show quatMul (quatConj a) a = ⟨quatNormSq a, 0, 0, 0⟩ by
      ext <;> dsimp only [quatMul, quatConj, quatNormSq] <;> ring,
    quatMat_real]

lemma quatMat_mul_conj (a : Quat) :
    quatMat a * (quatMat a).conjTranspose = Matrix.diagonal (fun _ => (quatNormSq a : ℂ)) := by
  rw [← quatMat_conj, ← quatMat_mul,
    show quatMul a (quatConj a) = ⟨quatNormSq a, 0, 0, 0⟩ by
      ext <;> dsimp only [quatMul, quatConj, quatNormSq] <;> ring,
    quatMat_real]

lemma quatMat_det (a : Quat) : Matrix.det (quatMat a) = (quatNormSq a : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, quatNormSq]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma quatMat_mem_su (a : Quat) (ha : quatNormSq a = 1) :
    quatMat a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change quatMat a * (quatMat a).conjTranspose = 1
    rw [quatMat_mul_conj, ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [quatMat_det, ha]; simp

def quatSU (a : Quat) (ha : quatNormSq a = 1) : SU 2 :=
  ⟨quatMat a, quatMat_mem_su a ha⟩

private lemma quatSU_congr {a b : Quat} {ha : quatNormSq a = 1} {hb : quatNormSq b = 1}
    (h : a = b) : quatSU a ha = quatSU b hb := by
  subst h; rfl

lemma quatSU_one : quatSU ⟨1, 0, 0, 0⟩ (by simp [quatNormSq]) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatSU, quatMat]

lemma quatSU_mul (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1)
    (hab : quatNormSq (quatMul a b) = 1) :
    quatSU a ha * quatSU b hb = quatSU (quatMul a b) hab := by
  ext i j; simp [quatSU, quatMat_mul]

lemma quatSU_inv (a : Quat) (ha : quatNormSq a = 1) (hac : quatNormSq (quatConj a) = 1) :
    (quatSU a ha)⁻¹ = quatSU (quatConj a) hac := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  have h : (quatSU a ha * quatSU (quatConj a) hac : SU 2) = 1 := by
    ext r c
    change (quatMat a * quatMat (quatConj a)) r c = (1 : Matrix (Fin 2) (Fin 2) ℂ) r c
    rw [quatMat_conj, quatMat_mul_conj, ha]
    fin_cases r <;> fin_cases c <;> simp
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

lemma specNorm_quatMat (a : Quat) : specNorm (quatMat a) = Real.sqrt (quatNormSq a) := by
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  have hmul : ‖quatMat a‖ * ‖quatMat a‖ = quatNormSq a := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, quatMat_conj_mul_self, Matrix.l2_opNorm_diagonal]
    have hnn : 0 ≤ quatNormSq a := quatNormSq_nonneg a
    rw [Pi.norm_def]
    simp only [Finset.sup_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)]
    change ((‖((quatNormSq a : ℝ) : ℂ)‖₊ : ℝ) : ℝ) = quatNormSq a
    simp only [coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [← Real.sqrt_sq (norm_nonneg (quatMat a)), sq, hmul]

lemma opDist_quatSU (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1) :
    opDist (quatSU a ha) (quatSU b hb) = Real.sqrt (quatNormSq (quatSub a b)) := by
  unfold opDist quatSU
  rw [← quatMat_sub, specNorm_quatMat]

lemma opDist_self (A : SU 2) : opDist A A = 0 := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [sub_self, norm_zero]

lemma opDist_symm (A B : SU 2) : opDist A B = opDist B A := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [← neg_sub, norm_neg]

lemma opDist_triangle (A B C : SU 2) : opDist A C ≤ opDist A B + opDist B C := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def suToQuat (U : SU 2) : Quat :=
  ⟨(U.1 0 0).re, -(U.1 0 1).im, -(U.1 0 1).re, -(U.1 0 0).im⟩

lemma suToQuat_mat (U : SU 2) : quatMat (suToQuat U) = U.1 := by
  have h1 : U.1.conjTranspose * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2.1
  have hdet : Matrix.det U.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have h2 : U.1 * Matrix.adjugate U.1 = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have hadj : U.1.conjTranspose = Matrix.adjugate U.1 := by
    calc U.1.conjTranspose = U.1.conjTranspose * 1 := (Matrix.mul_one _).symm
      _ = U.1.conjTranspose * (U.1 * Matrix.adjugate U.1) := by rw [h2]
      _ = (U.1.conjTranspose * U.1) * Matrix.adjugate U.1 := by rw [Matrix.mul_assoc]
      _ = 1 * Matrix.adjugate U.1 := by rw [h1]
      _ = Matrix.adjugate U.1 := Matrix.one_mul _
  have h00 : U.1 1 1 = star (U.1 0 0) := by
    have h := congrFun (congrFun hadj 0) 0
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h.symm
  have h10 : U.1 1 0 = -star (U.1 0 1) := by
    have h := congrFun (congrFun hadj 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have := congrArg star h
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMat, suToQuat, h10, h00]

lemma suToQuat_normSq (U : SU 2) : quatNormSq (suToQuat U) = 1 := by
  have hdet : Matrix.det U.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hd : (quatNormSq (suToQuat U) : ℂ) = 1 := by
    rw [← quatMat_det, suToQuat_mat, hdet]
  exact Complex.ofReal_injective (by simpa using hd)

lemma suToQuat_eq (U : SU 2) : quatSU (suToQuat U) (suToQuat_normSq U) = U := by
  ext i j; exact congrFun (congrFun (suToQuat_mat U) i) j

lemma suToQuat_quatSU (q : Quat) (hq : quatNormSq q = 1) : suToQuat (quatSU q hq) = q := by
  ext <;> simp [suToQuat, quatSU, quatMat]

lemma specNorm_su (U : SU 2) : specNorm (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← suToQuat_mat U, specNorm_quatMat, suToQuat_normSq U, Real.sqrt_one]

lemma opDist_mul_le (A B C D : SU 2) :
    opDist (A * B) (C * D) ≤ opDist A C + opDist B D := by
  unfold opDist
  have heq : ((A * B : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) - (C * D : SU 2) =
      ((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B + C * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D) := by
    change (A.1 * B.1 - C.1 * D.1) = (A.1 - C.1) * B.1 + C.1 * (B.1 - D.1)
    rw [sub_mul, mul_sub]; abel
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [heq]
  have h1 := norm_add_le
    (((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B)
    ((C : Matrix (Fin 2) (Fin 2) ℂ) * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D))
  have h2 : ‖((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B‖ ≤
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - C‖ * ‖(B : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    Matrix.l2_opNorm_mul _ _
  have h3 : ‖(C : Matrix (Fin 2) (Fin 2) ℂ) * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D)‖ ≤
      ‖(C : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - D‖ :=
    Matrix.l2_opNorm_mul _ _
  have hB : ‖(B : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := specNorm_su B
  have hC : ‖(C : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := specNorm_su C
  rw [hB, mul_one] at h2
  rw [hC, one_mul] at h3
  linarith

lemma opDist_pow_le (A B : SU 2) (m : ℕ) : opDist (A ^ m) (B ^ m) ≤ m * opDist A B := by
  induction m with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      rw [opDist_self]
  | succ m ih =>
      rw [pow_succ, pow_succ]
      have h := opDist_mul_le (A ^ m) A (B ^ m) B
      push_cast
      linarith

/-! ### 1.2 Explicit 6-gate instruction set over Clifford+T -/

def gateWord : Fin 6 → List (Instr 1)
  | 0 => [.s 0, .x 0, .s 0]
  | 1 => [.s 0, .s 0, .s 0, .x 0, .s 0, .s 0, .s 0]
  | 2 => [.s 0, .s 0, .s 0, .x 0, .s 0, .x 0]
  | 3 => [.s 0, .x 0, .s 0, .s 0, .s 0, .x 0]
  | 4 => [.h 0, .t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .h 0, .t 0]
  | 5 => [.t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .h 0, .t 0, .h 0]

def gateQuat : Fin 6 → Quat
  | 0 => ⟨0, -1, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 0, -1⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨(2 + Real.sqrt 2) / 4, -Real.sqrt 2 / 4, (Real.sqrt 2 - 2) / 4, Real.sqrt 2 / 4⟩
  | 5 => ⟨(2 + Real.sqrt 2) / 4, Real.sqrt 2 / 4, (2 - Real.sqrt 2) / 4, -Real.sqrt 2 / 4⟩

lemma gateQuat_normSq (i : Fin 6) : quatNormSq (gateQuat i) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; ring_nf; rw [h2]; norm_num
  · dsimp only [gateQuat, quatNormSq]; ring_nf; rw [h2]; norm_num

def gateSU (i : Fin 6) : SU 2 := quatSU (gateQuat i) (gateQuat_normSq i)

def G : Finset (SU 2) := Finset.image gateSU Finset.univ

lemma gateSU_mem_G (i : Fin 6) : gateSU i ∈ G :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma gateSU_inv_eq (i : Fin 6) :
    (gateSU i)⁻¹ = match i with
      | 0 => gateSU 1 | 1 => gateSU 0 | 2 => gateSU 3 | 3 => gateSU 2
      | 4 => gateSU 5 | 5 => gateSU 4 := by
  have hconj : ∀ j : Fin 6, quatConj (gateQuat j) = gateQuat (match j with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4) := by
    intro j
    fin_cases j
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · refine Quat.ext rfl (by dsimp only [quatConj, gateQuat]; ring)
        (by dsimp only [quatConj, gateQuat]; ring) (by dsimp only [quatConj, gateQuat]; ring)
    · refine Quat.ext rfl (by dsimp only [quatConj, gateQuat]; ring)
        (by dsimp only [quatConj, gateQuat]; ring) (by dsimp only [quatConj, gateQuat]; ring)
  have hc := (quatNormSq_conj (gateQuat i)).trans (gateQuat_normSq i)
  fin_cases i <;>
    exact (quatSU_inv _ (gateQuat_normSq _) hc).trans (quatSU_congr (hconj _))

lemma circUnitary_cons1 (g : Instr 1) (cs : List (Instr 1)) :
    circUnitary (g :: cs) = circUnitary cs * circUnitary [g] := by
  simp [circUnitary, Circuit.unitary, List.reverse_cons, List.prod_append]

lemma toFin2_circUnitary_nil : toFin2 (circUnitary ([] : List (Instr 1))) = 1 := by
  simp [circUnitary, Circuit.unitary, toFin2_one]

lemma toFin2_circUnitary_cons (g : Instr 1) (cs : List (Instr 1)) :
    toFin2 (circUnitary (g :: cs)) = toFin2 (circUnitary cs) * toFin2 (circUnitary [g]) := by
  rw [circUnitary_cons1, toFin2_mul]

private def h2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ);
     ((Real.sqrt 2 / 2 : ℝ) : ℂ), -((Real.sqrt 2 / 2 : ℝ) : ℂ)]

private def s2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.I]

private def t2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I]

private def x2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

lemma inv_sqrt2_eq : (Real.sqrt 2 : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  symm
  calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 := by push_cast; ring
    _ = 1 := by rw [h2]; norm_num

lemma exp_pi_div_four :
    Complex.exp (Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma range_wire1_univ : ∀ a : Fin 1, a ∈ Set.range (wire1 (0 : Fin 1)) := fun a =>
  ⟨0, Subsingleton.elim _ a⟩

lemma toFin2_h0 : toFin2 (circUnitary [.h 0]) = h2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, hadamard, h2Mat, inv_sqrt2_eq]

lemma toFin2_s0 : toFin2 (circUnitary [.s 0]) = s2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, phaseS, s2Mat]

lemma toFin2_t0 : toFin2 (circUnitary [.t 0]) = t2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, gateT, t2Mat, exp_pi_div_four]

lemma toFin2_x0 : toFin2 (circUnitary [.x 0]) = x2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, pauliX, x2Mat]

lemma toFin2_circUnitary_cons2 (a b : Instr 1) (cs : List (Instr 1)) :
    toFin2 (circUnitary (a :: b :: cs)) = toFin2 (circUnitary (b :: cs)) * toFin2 (circUnitary [a]) :=
  toFin2_circUnitary_cons a (b :: cs)

private lemma mat2_eq {a b c d e f g h : ℂ}
    (h00 : a = e) (h01 : b = f) (h10 : c = g) (h11 : d = h) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![e, f; g, h] := by
  subst h00 h01 h10 h11; rfl

private lemma c_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma t2Mat_sq : t2Mat * t2Mat = s2Mat := by
  dsimp only [t2Mat, s2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · ring
  · push_cast; ring_nf; rw [Complex.I_sq, c_sqrt2_sq]; ring

private lemma s2Mat_sq : s2Mat * s2Mat = !![1, 0; 0, -1] := by
  dsimp only [s2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]

private lemma t2Mat_pow7 :
    t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat =
      !![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I] := by
  have h4 : (t2Mat * t2Mat) * (t2Mat * t2Mat) = !![1, 0; 0, -1] := by
    rw [t2Mat_sq, s2Mat_sq]
  have h1 : t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat =
      ((t2Mat * t2Mat) * (t2Mat * t2Mat)) * (t2Mat * t2Mat) * t2Mat := by
    simp only [Matrix.mul_assoc]
  rw [h1, h4, t2Mat_sq]
  dsimp only [s2Mat, t2Mat]
  rw [mat2_mul, mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

private lemma t2Mat_mul_h2Mat :
    t2Mat * h2Mat = !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ);
      ((1 : ℂ) + Complex.I) / 2, -(((1 : ℂ) + Complex.I) / 2)] := by
  dsimp only [t2Mat, h2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring

private lemma t2Conj_mul_h2Mat :
    (!![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) * h2Mat =
      !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ);
        ((1 : ℂ) - Complex.I) / 2, -(((1 : ℂ) - Complex.I) / 2)] := by
  dsimp only [h2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring

private lemma h2Mat_mul_t2Mat_h2Mat :
    h2Mat * (t2Mat * h2Mat) =
      !![(1 / 2 : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2),
         (1 / 2 : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2);
         (1 / 2 : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2),
         (1 / 2 : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2)] := by
  rw [t2Mat_mul_h2Mat]
  dsimp only [h2Mat]
  rw [mat2_mul]
  apply mat2_eq <;> (push_cast; ring_nf; rw [c_sqrt2_sq]; ring)

lemma gateWord_mat (i : Fin 6) : toFin2 (circUnitary (gateWord i)) = quatMat (gateQuat i) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  fin_cases i
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_h0, toFin2_t0]
    rw [show t2Mat * h2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * h2Mat =
        (t2Mat * h2Mat) * ((t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat) * h2Mat) by
      simp only [Matrix.mul_assoc]]
    rw [t2Mat_pow7, t2Conj_mul_h2Mat, t2Mat_mul_h2Mat, mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [c_sqrt2_sq]
        first | done | rfl | ring
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_h0, toFin2_t0]
    rw [show h2Mat * t2Mat * h2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat =
        (h2Mat * (t2Mat * h2Mat)) * (t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat) by
      simp only [Matrix.mul_assoc]]
    rw [t2Mat_pow7, h2Mat_mul_t2Mat_h2Mat, mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [c_sqrt2_sq]
        first | done | rfl | ring


theorem isInstructionSet_G : IsInstructionSet G := by
  refine GL2QFT.Circuits.sk_cliffordT_isInstructionSet G ?_ ?_
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    rw [gateSU_inv_eq]
    fin_cases i <;> exact gateSU_mem_G _
  · intro i
    refine ⟨gateSU i, gateSU_mem_G i, ?_⟩
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [gateSU, gateQuat, quatSU, quatMat] <;> push_cast <;> ring

end GL2QFT_SK_Sec1

namespace GL2QFT_SK_Sec2

open GL2QFT_SK_Sec1

/-! ### 2.1 Exact ℤ[√2] and ℚ Quaternions -/

abbrev ZS2 := ℤ × ℤ
abbrev Q4S2 := (ZS2 × ZS2) × (ZS2 × ZS2)
abbrev QuatS2 := Q4S2 × ℕ
abbrev Q4Z := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZ := Q4Z × ℕ

def zs2Val (x : ZS2) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2
def zs2Add (a b : ZS2) : ZS2 := (a.1 + b.1, a.2 + b.2)
def zs2Sub (a b : ZS2) : ZS2 := (a.1 - b.1, a.2 - b.2)
def zs2Neg (a : ZS2) : ZS2 := (-a.1, -a.2)
def zs2Mul (a b : ZS2) : ZS2 := (a.1 * b.1 + 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zs2Scale (c : ℤ) (a : ZS2) : ZS2 := (c * a.1, c * a.2)

@[simp] lemma zs2Val_add (a b : ZS2) : zs2Val (zs2Add a b) = zs2Val a + zs2Val b := by
  simp [zs2Val, zs2Add]; ring

@[simp] lemma zs2Val_sub (a b : ZS2) : zs2Val (zs2Sub a b) = zs2Val a - zs2Val b := by
  simp [zs2Val, zs2Sub]; ring

@[simp] lemma zs2Val_neg (a : ZS2) : zs2Val (zs2Neg a) = -zs2Val a := by
  simp [zs2Val, zs2Neg]; ring

@[simp] lemma zs2Val_mul (a b : ZS2) : zs2Val (zs2Mul a b) = zs2Val a * zs2Val b := by
  simp only [zs2Val, zs2Mul]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  push_cast
  calc ((a.1 : ℝ) * b.1 + 2 * a.2 * b.2) + ((a.1 : ℝ) * b.2 + a.2 * b.1) * Real.sqrt 2
      = a.1 * b.1 + a.2 * b.2 * (Real.sqrt 2 * Real.sqrt 2) + (a.1 * b.2 + a.2 * b.1) * Real.sqrt 2 := by
        rw [h2]; ring
    _ = (a.1 + a.2 * Real.sqrt 2) * (b.1 + b.2 * Real.sqrt 2) := by ring

@[simp] lemma zs2Val_scale (c : ℤ) (a : ZS2) : zs2Val (zs2Scale c a) = (c : ℝ) * zs2Val a := by
  simp [zs2Val, zs2Scale]; ring

def nonnegZS2 (x : ZS2) : Bool :=
  if 0 ≤ x.1 then
    if 0 ≤ x.2 then true else decide (2 * x.2 * x.2 ≤ x.1 * x.1)
  else
    if 0 ≤ x.2 then decide (x.1 * x.1 ≤ 2 * x.2 * x.2) else false

lemma nonnegZS2_iff (x : ZS2) : nonnegZS2 x = true ↔ 0 ≤ zs2Val x := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold nonnegZS2 zs2Val
  rcases x with ⟨a, b⟩
  dsimp only
  split_ifs with ha hb1 hb2
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb1
    simp only [true_iff]; exact add_nonneg haR (mul_nonneg hbR hs.le)
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb1)
    have hmul : (0 : ℝ) ≤ (-b : ℝ) * Real.sqrt 2 := mul_nonneg (by linarith only [hbR]) hs.le
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hR : 2 * (b : ℝ) * b ≤ (a : ℝ) * a := by exact_mod_cast h
      have hsq : ((-b : ℝ) * Real.sqrt 2) ^ 2 ≤ (a : ℝ) ^ 2 := by
        calc ((-b : ℝ) * Real.sqrt 2) ^ 2 = (b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
          _ = 2 * (b : ℝ) * b := by rw [h2]; ring
          _ ≤ (a : ℝ) ^ 2 := by rwa [← sq] at hR
      linarith only [abs_le_of_sq_le_sq' hsq haR, abs_of_nonneg hmul]
    · intro h
      have hle : (-b : ℝ) * Real.sqrt 2 ≤ a := by linarith only [h]
      have hsq : ((-b : ℝ) * Real.sqrt 2) ^ 2 ≤ (a : ℝ) ^ 2 := sq_le_sq₀ hmul haR |>.mpr hle
      have hR : 2 * (b : ℝ) * b ≤ (a : ℝ) * a := by
        calc 2 * (b : ℝ) * b = ((-b : ℝ) * Real.sqrt 2) ^ 2 := by rw [mul_pow, h2]; ring
          _ ≤ (a : ℝ) ^ 2 := hsq
          _ = (a : ℝ) * a := sq _
      exact_mod_cast hR
  · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha)
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb2
    have hmul : (0 : ℝ) ≤ (b : ℝ) * Real.sqrt 2 := mul_nonneg hbR hs.le
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hR : (a : ℝ) * a ≤ 2 * (b : ℝ) * b := by exact_mod_cast h
      have hsq : (-a : ℝ) ^ 2 ≤ ((b : ℝ) * Real.sqrt 2) ^ 2 := by
        calc (-a : ℝ) ^ 2 = (a : ℝ) * a := by ring
          _ ≤ 2 * (b : ℝ) * b := hR
          _ = ((b : ℝ) * Real.sqrt 2) ^ 2 := by rw [mul_pow, h2]; ring
      linarith only [abs_le_of_sq_le_sq' hsq hmul, abs_of_nonneg (show (0 : ℝ) ≤ -a by linarith only [haR])]
    · intro h
      have hle : (-a : ℝ) ≤ (b : ℝ) * Real.sqrt 2 := by linarith only [h]
      have hsq : (-a : ℝ) ^ 2 ≤ ((b : ℝ) * Real.sqrt 2) ^ 2 :=
        sq_le_sq₀ (by linarith only [haR]) hmul |>.mpr hle
      have hR : (a : ℝ) * a ≤ 2 * (b : ℝ) * b := by
        calc (a : ℝ) * a = (-a : ℝ) ^ 2 := by ring
          _ ≤ ((b : ℝ) * Real.sqrt 2) ^ 2 := hsq
          _ = 2 * (b : ℝ) * b := by rw [mul_pow, h2]; ring
      exact_mod_cast hR
  · have haR : (a : ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
    have hbR : (b : ℝ) < 0 := by exact_mod_cast (not_le.mp hb2)
    simp only [false_iff, not_le]
    exact add_neg_of_neg_of_nonpos haR (mul_nonpos_of_nonpos_of_nonneg hbR.le hs.le)

def ltZS2 (x y : ZS2) : Bool := !(nonnegZS2 (zs2Sub x y))

lemma ltZS2_iff (x y : ZS2) : ltZS2 x y = true ↔ zs2Val x < zs2Val y := by
  rw [ltZS2, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, nonnegZS2_iff, zs2Val_sub, not_le, sub_neg]

def q4s2Val (q : Q4S2) (s : ℕ) : Quat :=
  ⟨zs2Val q.1.1 / 2 ^ s, zs2Val q.1.2 / 2 ^ s, zs2Val q.2.1 / 2 ^ s, zs2Val q.2.2 / 2 ^ s⟩

def quatS2Val (q : QuatS2) : Quat := q4s2Val q.1 q.2

def q4s2Mul (a b : Q4S2) : Q4S2 :=
  ((zs2Sub (zs2Sub (zs2Sub (zs2Mul a.1.1 b.1.1) (zs2Mul a.1.2 b.1.2))
      (zs2Mul a.2.1 b.2.1)) (zs2Mul a.2.2 b.2.2),
    zs2Sub (zs2Add (zs2Add (zs2Mul a.1.1 b.1.2) (zs2Mul a.1.2 b.1.1))
      (zs2Mul a.2.1 b.2.2)) (zs2Mul a.2.2 b.2.1)),
   (zs2Add (zs2Add (zs2Sub (zs2Mul a.1.1 b.2.1) (zs2Mul a.1.2 b.2.2))
      (zs2Mul a.2.1 b.1.1)) (zs2Mul a.2.2 b.1.2),
    zs2Add (zs2Sub (zs2Add (zs2Mul a.1.1 b.2.2) (zs2Mul a.1.2 b.2.1))
      (zs2Mul a.2.1 b.1.2)) (zs2Mul a.2.2 b.1.1)))

def quatS2Mul (a b : QuatS2) : QuatS2 := (q4s2Mul a.1 b.1, a.2 + b.2)

lemma quatS2Val_mul (a b : QuatS2) :
    quatS2Val (quatS2Mul a b) = quatMul (quatS2Val a) (quatS2Val b) := by
  have hp : (2 : ℝ) ^ (a.2 + b.2) = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ b.2 := pow_add 2 a.2 b.2
  have ha : (2 : ℝ) ^ a.2 ≠ 0 := by positivity
  have hb : (2 : ℝ) ^ b.2 ≠ 0 := by positivity
  ext <;> simp only [quatS2Val, q4s2Val, quatS2Mul, q4s2Mul, quatMul,
    zs2Val_add, zs2Val_sub, zs2Val_mul, hp] <;> field_simp

def quatS2One : QuatS2 := ((((1, 0), (0, 0)), ((0, 0), (0, 0))), 0)

lemma quatS2Val_one : quatS2Val quatS2One = ⟨1, 0, 0, 0⟩ := by
  simp [quatS2Val, q4s2Val, quatS2One, zs2Val]

def gateQ4S2 : Fin 6 → Q4S2
  | 0 => (((0, 0), (-4, 0)), ((0, 0), (0, 0)))
  | 1 => (((0, 0), (4, 0)), ((0, 0), (0, 0)))
  | 2 => (((0, 0), (0, 0)), ((0, 0), (-4, 0)))
  | 3 => (((0, 0), (0, 0)), ((0, 0), (4, 0)))
  | 4 => (((2, 1), (0, -1)), ((-2, 1), (0, 1)))
  | 5 => (((2, 1), (0, 1)), ((2, -1), (0, -1)))

lemma gateQ4S2_val (i : Fin 6) : q4s2Val (gateQ4S2 i) 2 = gateQuat i := by
  fin_cases i <;> ext <;> simp [q4s2Val, gateQ4S2, gateQuat, zs2Val] <;> ring

def seqQuatS2 (ws : List (Fin 6)) : QuatS2 :=
  (ws.map (fun i => (gateQ4S2 i, 2))).foldl quatS2Mul quatS2One

lemma quatMul_assoc (a b c : Quat) : quatMul (quatMul a b) c = quatMul a (quatMul b c) := by
  ext <;> simp [quatMul] <;> ring

lemma quatMul_one_right (a : Quat) : quatMul a ⟨1, 0, 0, 0⟩ = a := by
  ext <;> simp [quatMul]

lemma quatMul_one_left (a : Quat) : quatMul ⟨1, 0, 0, 0⟩ a = a := by
  ext <;> simp [quatMul]

lemma quatSU_mul (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1)
    (hab : quatNormSq (quatMul a b) = 1) :
    quatSU a ha * quatSU b hb = quatSU (quatMul a b) hab := by
  ext r c
  change (quatMat a * quatMat b) r c = quatMat (quatMul a b) r c
  rw [quatMat_mul]

lemma quatS2Val_seq (ws : List (Fin 6)) :
    (seqUnitary (ws.map gateSU) : Matrix (Fin 2) (Fin 2) ℂ) =
      quatMat (quatS2Val (seqQuatS2 ws)) := by
  have hfold : ∀ (ls : List (Fin 6)) (acc : QuatS2),
      quatMat (quatS2Val (ls.foldl (fun a i => quatS2Mul a (gateQ4S2 i, 2)) acc)) =
        quatMat (quatS2Val acc) * (seqUnitary (ls.map gateSU) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro ls
    induction ls with
    | nil =>
        intro acc
        simp [seqUnitary]
    | cons i ls ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.map_cons, seqUnitary, List.prod_cons]
        rw [quatS2Val_mul, quatMat_mul, mul_assoc]
        congr 1
        dsimp [quatS2Val]
        rw [gateQ4S2_val i]
        rfl
  dsimp [seqQuatS2]
  rw [List.foldl_map]
  have h1 := hfold ws quatS2One
  rw [quatS2Val_one] at h1
  have hone : quatMat ⟨1, 0, 0, 0⟩ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [quatMat]
  rw [hone, one_mul] at h1
  exact h1.symm

lemma quatNormSq_seqQuatS2 (ws : List (Fin 6)) : quatNormSq (quatS2Val (seqQuatS2 ws)) = 1 := by
  have hU := (seqUnitary (ws.map gateSU)).2.1
  have hdet : Matrix.det (quatMat (quatS2Val (seqQuatS2 ws))) = 1 := by
    rw [← quatS2Val_seq ws]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp (seqUnitary (ws.map gateSU)).2).2
  rw [quatMat_det] at hdet
  exact_mod_cast hdet

/-! ### 2.2 Integer Floor Division and Exact Base-Case Lookup -/

def intFloorDiv (z : ℤ) (q : ℕ) : ℤ :=
  if 0 ≤ z then (z.natAbs / q : ℤ)
  else if z.natAbs % q = 0 then -(z.natAbs / q : ℤ)
  else -((z.natAbs / q : ℤ) + 1)

lemma intFloorDiv_spec (z : ℤ) {q : ℕ} (hq : 0 < q) :
    intFloorDiv z q * (q : ℤ) ≤ z ∧ z < (intFloorDiv z q + 1) * (q : ℤ) := by
  unfold intFloorDiv
  split_ifs with hz hmod
  · have hzeq : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz).symm
    have h1 : ((z.natAbs / q : ℕ) : ℤ) * q ≤ z.natAbs := by
      exact_mod_cast Nat.div_mul_le_self z.natAbs q
    have h2 : (z.natAbs : ℤ) < ((z.natAbs / q : ℕ) + 1) * q := by
      have hN : z.natAbs < (z.natAbs / q + 1) * q := by
        have := Nat.lt_div_mul_add hq (a := z.natAbs)
        linarith
      exact_mod_cast hN
    conv_lhs => rw [hzeq]
    conv_rhs => rw [hzeq]
    exact ⟨h1, h2⟩
  · have hzeq : z = -(z.natAbs : ℤ) := by omega
    have hdam : (z.natAbs / q : ℤ) * (q : ℤ) = (z.natAbs : ℤ) := by
      exact_mod_cast (by simpa [Nat.mul_comm, hmod] using Nat.div_add_mod z.natAbs q)
    have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr hq
    constructor
    · linarith
    · have : (-(z.natAbs / q : ℤ) + 1) * (q : ℤ) = -((z.natAbs / q : ℤ) * q) + q := by ring
      linarith
  · have hzeq : z = -(z.natAbs : ℤ) := by omega
    have hdiv : (z.natAbs / q : ℤ) * (q : ℤ) + (z.natAbs % q : ℤ) = (z.natAbs : ℤ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_add_mod z.natAbs q)
    have hmod_pos : (1 : ℤ) ≤ (z.natAbs % q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hmod
    have hmod_lt : (z.natAbs % q : ℤ) < q := by exact_mod_cast Nat.mod_lt _ hq
    constructor
    · have : (-((z.natAbs / q : ℤ) + 1)) * (q : ℤ) = -((z.natAbs / q : ℤ) * q) - q := by ring
      linarith
    · have : (-((z.natAbs / q : ℤ) + 1) + 1) * (q : ℤ) = -((z.natAbs / q : ℤ) * q) := by ring
      linarith

def floorZS2Div (x : ZS2) (q : ℕ) : ℤ :=
  let s := Nat.sqrt (2 * x.2.natAbs * x.2.natAbs)
  let z0 : ℤ := if 0 ≤ x.2 then (s : ℤ) else -((s : ℤ) + 1)
  let m0 := intFloorDiv (x.1 + z0) q
  if nonnegZS2 (zs2Sub x ((m0 + 1) * (q : ℤ), 0)) then m0 + 1 else m0

private lemma sqrt2_natAbs_bounds (n : ℕ) :
    let s := Nat.sqrt (2 * n * n)
    (s : ℝ) ≤ (n : ℝ) * Real.sqrt 2 ∧ (n : ℝ) * Real.sqrt 2 < (s : ℝ) + 1 := by
  dsimp only
  have hs_le : Nat.sqrt (2 * n * n) * Nat.sqrt (2 * n * n) ≤ 2 * n * n := Nat.sqrt_le _
  have hs_lt : 2 * n * n < (Nat.sqrt (2 * n * n) + 1) * (Nat.sqrt (2 * n * n) + 1) := Nat.lt_succ_sqrt _
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm : 0 ≤ (n : ℝ) * Real.sqrt 2 := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hs1 : (0 : ℝ) ≤ (Nat.sqrt (2 * n * n) : ℝ) + 1 := by positivity
  have hsq1 : (Nat.sqrt (2 * n * n) : ℝ) ^ 2 ≤ ((n : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, h2, sq]
    have hR : (Nat.sqrt (2 * n * n) : ℝ) * Nat.sqrt (2 * n * n) ≤ 2 * (n : ℝ) * n := by exact_mod_cast hs_le
    linarith only [hR]
  have hsq2 : ((n : ℝ) * Real.sqrt 2) ^ 2 < ((Nat.sqrt (2 * n * n) : ℝ) + 1) ^ 2 := by
    rw [mul_pow, h2]
    have hR : 2 * (n : ℝ) * n < ((Nat.sqrt (2 * n * n) : ℝ) + 1) * ((Nat.sqrt (2 * n * n) : ℝ) + 1) := by
      exact_mod_cast hs_lt
    nlinarith only [hR]
  exact ⟨(sq_le_sq₀ (Nat.cast_nonneg _) hm).mp hsq1, (sq_lt_sq₀ hm hs1).mp hsq2⟩

lemma floorZS2Div_spec (x : ZS2) {q : ℕ} (hq : 0 < q) :
    (floorZS2Div x q : ℝ) * (q : ℝ) ≤ zs2Val x ∧ zs2Val x < ((floorZS2Div x q : ℝ) + 1) * (q : ℝ) := by
  dsimp only [floorZS2Div]
  obtain ⟨s, hs_def⟩ : ∃ s, s = Nat.sqrt (2 * x.2.natAbs * x.2.natAbs) := ⟨_, rfl⟩
  obtain ⟨z0, hz0_def⟩ : ∃ z0 : ℤ, z0 = if 0 ≤ x.2 then (s : ℤ) else -((s : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨m0, hm0_def⟩ : ∃ m0, m0 = intFloorDiv (x.1 + z0) q := ⟨_, rfl⟩
  rw [← hs_def, ← hz0_def, ← hm0_def]
  have hsb := hs_def ▸ sqrt2_natAbs_bounds x.2.natAbs
  dsimp only at hsb
  have hz0 : (z0 : ℝ) ≤ (x.2 : ℝ) * Real.sqrt 2 ∧ (x.2 : ℝ) * Real.sqrt 2 ≤ (z0 : ℝ) + 1 := by
    by_cases hx2 : 0 ≤ x.2
    · have hz0_eq : z0 = (s : ℤ) := hz0_def.trans (if_pos hx2)
      have hx2_eq : (x.2 : ℝ) = (x.2.natAbs : ℝ) := by
        have h1 : x.2 = (x.2.natAbs : ℤ) := (Int.natAbs_of_nonneg hx2).symm
        conv_lhs => rw [h1, Int.cast_natCast]
      rw [hz0_eq, hx2_eq]; exact ⟨by exact_mod_cast hsb.1, by exact_mod_cast hsb.2.le⟩
    · have hz0_eq : z0 = -((s : ℤ) + 1) := hz0_def.trans (if_neg hx2)
      have hx2_lt : x.2 < 0 := not_le.mp hx2
      have hx2_eq : (x.2 : ℝ) = -(x.2.natAbs : ℝ) := by
        have h1 : x.2 = -(x.2.natAbs : ℤ) := by omega
        conv_lhs => rw [h1, Int.cast_neg, Int.cast_natCast]
      rw [hz0_eq, hx2_eq]; push_cast
      exact ⟨by linarith only [hsb.2], by linarith only [hsb.1]⟩
  obtain ⟨hm1, hm2⟩ := hm0_def ▸ intFloorDiv_spec (x.1 + z0) hq
  have hm1R : (m0 : ℝ) * q ≤ (x.1 : ℝ) + z0 := by exact_mod_cast hm1
  have hm2R : (x.1 : ℝ) + z0 + 1 ≤ ((m0 : ℝ) + 1) * q := by
    have : x.1 + z0 + 1 ≤ (m0 + 1) * (q : ℤ) := Int.add_one_le_iff.mpr hm2
    exact_mod_cast this
  have hval : zs2Val x = (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2 := rfl
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  split_ifs with htest
  · have hge : ((m0 : ℝ) + 1) * q ≤ zs2Val x := by
      have hnn := (nonnegZS2_iff _).mp htest
      rw [zs2Val_sub] at hnn
      simp only [zs2Val] at hnn
      push_cast at hnn
      rw [hval]; linarith only [hnn]
    push_cast
    have hstep : ((m0 : ℝ) + 1) * q + 1 ≤ ((m0 : ℝ) + 1 + 1) * q := by
      have hadd := add_le_add_left hq_ge1 (((m0 : ℝ) + 1) * q)
      linarith only [hadd, show ((m0 : ℝ) + 1 + 1) * q = ((m0 : ℝ) + 1) * q + q by ring]
    exact ⟨hge, by linarith only [hval, hz0.2, hm2R, hstep]⟩
  · have hlt : zs2Val x < ((m0 : ℝ) + 1) * q := by
      by_contra hnot
      apply htest
      rw [nonnegZS2_iff, zs2Val_sub]
      simp only [zs2Val]
      push_cast
      linarith only [hnot, hval]
    exact ⟨by linarith only [hval, hz0.1, hm1R], hlt⟩

lemma floorZS2Div_eq_intFloor (x : ZS2) {q : ℕ} (hq : 0 < q) :
    floorZS2Div x q = Int.floor (zs2Val x / (q : ℝ)) := by
  symm
  rw [Int.floor_eq_iff]
  have h := floorZS2Div_spec x hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact ⟨(le_div_iff₀ hq_pos).mpr h.1, (div_lt_iff₀ hq_pos).mpr h.2⟩

def quatZOne : QuatZ := (((1, 0), (0, 0)), 1)
def quatZConj (q : QuatZ) : QuatZ := (((q.1.1.1, -q.1.1.2), (-q.1.2.1, -q.1.2.2)), q.2)

def quatZVal (q : QuatZ) : Quat :=
  ⟨(q.1.1.1 : ℝ) / q.2, (q.1.1.2 : ℝ) / q.2, (q.1.2.1 : ℝ) / q.2, (q.1.2.2 : ℝ) / q.2⟩

@[simp] lemma quatZVal_one : quatZVal quatZOne = ⟨1, 0, 0, 0⟩ := by
  simp [quatZVal, quatZOne]

@[simp] lemma quatZVal_conj (q : QuatZ) : quatZVal (quatZConj q) = quatConj (quatZVal q) := by
  ext <;> simp [quatZVal, quatZConj, quatConj] <;> ring

def q4s2Conj (q : Q4S2) : Q4S2 := ((q.1.1, zs2Neg q.1.2), (zs2Neg q.2.1, zs2Neg q.2.2))

def quatS2Conj (q : QuatS2) : QuatS2 := (q4s2Conj q.1, q.2)

lemma quatS2Val_conj (q : QuatS2) : quatS2Val (quatS2Conj q) = quatConj (quatS2Val q) := by
  ext <;> simp [quatS2Val, q4s2Val, quatS2Conj, q4s2Conj, quatConj, zs2Val_neg] <;> ring

def q4zToS2 (a : Q4Z) : Q4S2 :=
  (((a.1.1, 0), (a.1.2, 0)), ((a.2.1, 0), (a.2.2, 0)))

def quatZMulS2Inv (a : QuatZ) (b : QuatS2) : Q4S2 × ℕ :=
  (q4s2Mul (q4zToS2 a.1) (q4s2Conj b.1), a.2 * 2 ^ b.2)

lemma quatZMulS2Inv_val (a : QuatZ) (b : QuatS2) :
    quatMul (quatZVal a) (quatConj (quatS2Val b)) =
      let p := quatZMulS2Inv a b
      ⟨zs2Val p.1.1.1 / p.2, zs2Val p.1.1.2 / p.2, zs2Val p.1.2.1 / p.2, zs2Val p.1.2.2 / p.2⟩ := by
  dsimp only [quatZMulS2Inv]
  by_cases ha0 : (a.2 : ℝ) = 0
  · have hp0 : ((a.2 * 2 ^ b.2 : ℕ) : ℝ) = 0 := by push_cast; rw [ha0, zero_mul]
    simp [quatZVal, ha0, hp0, quatMul]
  · have hp : ((a.2 * 2 ^ b.2 : ℕ) : ℝ) = (a.2 : ℝ) * (2 : ℝ) ^ b.2 := by push_cast; rfl
    ext <;>
    · simp only [quatZVal, quatConj, quatMul, quatS2Val, q4s2Val, q4s2Mul, q4zToS2, q4s2Conj, hp]
      simp only [zs2Val_add, zs2Val_sub, zs2Val_mul, zs2Val_neg]
      simp only [zs2Val, Int.cast_zero, zero_mul, add_zero]
      field_simp

lemma recConsts_exists :
    ∃ (c εs : ℝ), 0 < c ∧ 0 < εs ∧
      ∀ (G : Finset (SU 2)), (∀ g ∈ G, g⁻¹ ∈ G) →
        ∀ (ε₀ : ℝ) (l₀ : ℕ), 0 < ε₀ → ε₀ ≤ εs →
          ∀ (basic : SU 2 → List (SU 2)) (gc : ℕ → SU 2 → SU 2 × SU 2),
            (∀ U, (∀ g ∈ basic U, g ∈ G) ∧ (basic U).length ≤ l₀ ∧ opDist U (seqUnitary (basic U)) < ε₀) →
            (∀ k Δ, opDist 1 Δ < epsSeq c ε₀ k →
              opDist ((gc k Δ).1 * (gc k Δ).2 * (gc k Δ).1⁻¹ * (gc k Δ).2⁻¹) Δ <
                200 * epsSeq c ε₀ k ^ ((3 : ℝ) / 2) ∧
              opDist 1 (gc k Δ).1 < 10 * Real.sqrt (epsSeq c ε₀ k) ∧
              opDist 1 (gc k Δ).2 < 10 * Real.sqrt (epsSeq c ε₀ k)) →
            ∀ n U, (∀ g ∈ solovayKitaev basic gc n U, g ∈ G) ∧
              (solovayKitaev basic gc n U).length ≤ 5 ^ n * l₀ ∧
              opDist U (seqUnitary (solovayKitaev basic gc n U)) < epsSeq c ε₀ n :=
  recursion_invariant 2 200 10 (by norm_num) (by norm_num)

def cSK : ℝ := Classical.choose recConsts_exists
def εsSK : ℝ := Classical.choose (Classical.choose_spec recConsts_exists)

lemma cSK_pos : 0 < cSK := (Classical.choose_spec (Classical.choose_spec recConsts_exists)).1
lemma εsSK_pos : 0 < εsSK := (Classical.choose_spec (Classical.choose_spec recConsts_exists)).2.1
lemma rec_inv_spec :
    ∀ (G : Finset (SU 2)), (∀ g ∈ G, g⁻¹ ∈ G) →
      ∀ (ε₀ : ℝ) (l₀ : ℕ), 0 < ε₀ → ε₀ ≤ εsSK →
        ∀ (basic : SU 2 → List (SU 2)) (gc : ℕ → SU 2 → SU 2 × SU 2),
          (∀ U, (∀ g ∈ basic U, g ∈ G) ∧ (basic U).length ≤ l₀ ∧ opDist U (seqUnitary (basic U)) < ε₀) →
          (∀ k Δ, opDist 1 Δ < epsSeq cSK ε₀ k →
            opDist ((gc k Δ).1 * (gc k Δ).2 * (gc k Δ).1⁻¹ * (gc k Δ).2⁻¹) Δ <
              200 * epsSeq cSK ε₀ k ^ ((3 : ℝ) / 2) ∧
            opDist 1 (gc k Δ).1 < 10 * Real.sqrt (epsSeq cSK ε₀ k) ∧
            opDist 1 (gc k Δ).2 < 10 * Real.sqrt (epsSeq cSK ε₀ k)) →
          ∀ n U, (∀ g ∈ solovayKitaev basic gc n U, g ∈ G) ∧
            (solovayKitaev basic gc n U).length ≤ 5 ^ n * l₀ ∧
            opDist U (seqUnitary (solovayKitaev basic gc n U)) < epsSeq cSK ε₀ n :=
  (Classical.choose_spec (Classical.choose_spec recConsts_exists)).2.2

lemma S0_exists : ∃ S₀ : ℕ, 7 ≤ S₀ ∧ (1 / 2 : ℝ) ^ S₀ ≤ min εsSK (min (1 / (2 * cSK ^ 2)) (1 / 100)) := by
  have hmin : 0 < min εsSK (min (1 / (2 * cSK ^ 2)) (1 / 100)) :=
    lt_min εsSK_pos (lt_min (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos cSK_pos))) (by norm_num))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hmin (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max N 7, le_max_right _ _, ?_⟩
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 7)).trans hN.le

def S₀ : ℕ := Classical.choose S0_exists
def ε₀SK : ℝ := (1 / 2 : ℝ) ^ S₀

lemma S0_ge7 : 7 ≤ S₀ := (Classical.choose_spec S0_exists).1
lemma eps0_pos : 0 < ε₀SK := by dsimp [ε₀SK]; positivity
lemma eps0_le_epsS : ε₀SK ≤ εsSK :=
  (Classical.choose_spec S0_exists).2.trans (min_le_left _ _)
lemma eps0_mul_c_sq_le : ε₀SK * cSK ^ 2 ≤ 1 / 2 := by
  have h := (Classical.choose_spec S0_exists).2.trans ((min_le_right _ _).trans (min_le_left _ _))
  calc ε₀SK * cSK ^ 2 ≤ (1 / (2 * cSK ^ 2)) * cSK ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 1 / 2 := by have := cSK_pos.ne'; field_simp
lemma eps0_le_hundredth : ε₀SK ≤ 1 / 100 :=
  (Classical.choose_spec S0_exists).2.trans ((min_le_right _ _).trans (min_le_right _ _))

lemma base_l0_exists :
    ∃ l₀ : ℕ, ∀ U : SU 2, ∃ S : List (SU 2), (∀ g ∈ S, g ∈ G) ∧ S.length ≤ l₀ ∧
      opDist U (seqUnitary S) < ε₀SK / 4 :=
  base_case G isInstructionSet_G (ε₀SK / 4) (by linarith [eps0_pos])

def l₀ : ℕ := Classical.choose base_l0_exists
lemma base_l0_spec :
    ∀ U : SU 2, ∃ S : List (SU 2), (∀ g ∈ S, g ∈ G) ∧ S.length ≤ l₀ ∧
      opDist U (seqUnitary S) < ε₀SK / 4 :=
  Classical.choose_spec base_l0_exists

def allWords : ℕ → List (List (Fin 6))
  | 0 => [[]]
  | n + 1 => allWords n ++ (List.finRange 6).flatMap (fun g => (allWords n).map (fun w => g :: w))

lemma allWords_len_le : ∀ n w, w ∈ allWords n → w.length ≤ n := by
  intro n
  induction n with
  | zero => intro w hw; simp [allWords] at hw; subst hw; simp
  | succ n ih =>
      intro w hw
      simp only [allWords, List.mem_append, List.mem_flatMap, List.mem_map] at hw
      rcases hw with hw | ⟨g, _, w', hw', rfl⟩
      · exact (ih w hw).trans (Nat.le_succ n)
      · simp [ih w' hw']

lemma mem_allWords_of_len_le : ∀ n w, w.length ≤ n → w ∈ allWords n := by
  intro n
  induction n with
  | zero => intro w hw; cases w with | nil => simp [allWords] | cons _ _ => simp at hw
  | succ n ih =>
      intro w hw
      cases w with
      | nil => simp only [allWords, List.mem_append]; exact Or.inl (ih [] (by simp))
      | cons g w' =>
          simp only [allWords, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
            true_and]
          right
          exact ⟨g, w', ih w' (by simp at hw; omega), rfl⟩

def T₀ : List (List (Fin 6)) := allWords l₀
def qNet : List (List (Fin 6) × QuatS2) := T₀.map (fun w => (w, seqQuatS2 w))

def basicPredSU (U : SU 2) (e : List (Fin 6) × QuatS2) : Bool :=
  decide (quatNormSq (quatSub (suToQuat U) (quatS2Val e.2)) < (ε₀SK / 2) ^ 2)

def basic (U : SU 2) : List (SU 2) :=
  match qNet.find? (basicPredSU U) with
  | some e => e.1.map gateSU
  | none => []

lemma basic_spec (U : SU 2) :
    (∀ g ∈ basic U, g ∈ G) ∧ (basic U).length ≤ l₀ ∧ opDist U (seqUnitary (basic U)) < ε₀SK := by
  obtain ⟨S, hSG, hSlen, hSdist⟩ := base_l0_spec U
  have hpull : ∀ T : List (SU 2), (∀ g ∈ T, g ∈ G) → ∃ w : List (Fin 6), w.length = T.length ∧ w.map gateSU = T := by
    intro T
    induction T with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons x xs ih =>
        intro hx
        rcases Finset.mem_image.mp (hx x List.mem_cons_self) with ⟨i, _, rfl⟩
        obtain ⟨w, hwl, hwm⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        exact ⟨i :: w, by simp [hwl], by simp [hwm]⟩
  obtain ⟨w0, hw0len, hw0map⟩ := hpull S hSG
  have hw0_T0 : w0 ∈ T₀ := mem_allWords_of_len_le l₀ w0 (by omega)
  have he_qNet : (w0, seqQuatS2 w0) ∈ qNet := List.mem_map.mpr ⟨w0, hw0_T0, rfl⟩
  have hpred0 : basicPredSU U (w0, seqQuatS2 w0) = true := by
    rw [basicPredSU, decide_eq_true_eq]
    have hsu_s : opDist U (seqUnitary S) =
        Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) := by
      have hm2 := quatS2Val_seq w0
      rw [hw0map] at hm2
      have hSeq : seqUnitary S = quatSU (quatS2Val (seqQuatS2 w0)) (quatNormSq_seqQuatS2 w0) := by
        ext r c; exact congrFun (congrFun hm2 r) c
      have heq := opDist_quatSU (suToQuat U) (quatS2Val (seqQuatS2 w0)) (suToQuat_normSq U) (quatNormSq_seqQuatS2 w0)
      rw [suToQuat_eq U, ← hSeq] at heq
      exact heq
    rw [hsu_s] at hSdist
    have hlt : Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) < ε₀SK / 2 :=
      hSdist.trans (by linarith [eps0_pos])
    have hsq := sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith [eps0_pos] : (0 : ℝ) ≤ ε₀SK / 2) |>.mpr hlt
    rwa [Real.sq_sqrt (quatNormSq_nonneg _)] at hsq
  have hfound : ∃ e ∈ qNet, qNet.find? (basicPredSU U) = some e ∧ basicPredSU U e = true := by
    cases hf : qNet.find? (basicPredSU U) with
    | none =>
        exfalso
        exact absurd hpred0 (List.find?_eq_none.mp hf (w0, seqQuatS2 w0) he_qNet)
    | some e =>
        exact ⟨e, List.mem_of_find?_eq_some hf, rfl, List.find?_some hf⟩
  obtain ⟨e, he_mem, hfind_eq, hpred_true⟩ := hfound
  rcases List.mem_map.mp he_mem with ⟨w, hwT0, rfl⟩
  dsimp only [basic]
  rw [hfind_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact gateSU_mem_G i
  · simp [allWords_len_le l₀ w hwT0]
  · rw [basicPredSU, decide_eq_true_eq] at hpred_true
    have hsu_eq : opDist U (seqUnitary (w.map gateSU)) =
        Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w)))) := by
      have hm2 := quatS2Val_seq w
      have hSeq : seqUnitary (w.map gateSU) =
          quatSU (quatS2Val (seqQuatS2 w)) (quatNormSq_seqQuatS2 w) := by
        ext r c; exact congrFun (congrFun hm2 r) c
      have heq := opDist_quatSU (suToQuat U) (quatS2Val (seqQuatS2 w)) (suToQuat_normSq U) (quatNormSq_seqQuatS2 w)
      rw [suToQuat_eq U, ← hSeq] at heq
      exact heq
    rw [hsu_eq]
    have hlt := Real.sqrt_lt_sqrt (quatNormSq_nonneg _) hpred_true
    rw [Real.sqrt_sq (by linarith [eps0_pos] : (0 : ℝ) ≤ ε₀SK / 2)] at hlt
    exact hlt.trans (by linarith [eps0_pos])

def basicPredQ (q : QuatZ) (e : List (Fin 6) × QuatS2) : Bool :=
  let s := e.2.2
  let D := q.2
  let p2 := (2 : ℤ) ^ s
  let d1 : ZS2 := zs2Sub (p2 * q.1.1.1, 0) (zs2Scale (D : ℤ) e.2.1.1.1)
  let d2 : ZS2 := zs2Sub (p2 * q.1.1.2, 0) (zs2Scale (D : ℤ) e.2.1.1.2)
  let d3 : ZS2 := zs2Sub (p2 * q.1.2.1, 0) (zs2Scale (D : ℤ) e.2.1.2.1)
  let d4 : ZS2 := zs2Sub (p2 * q.1.2.2, 0) (zs2Scale (D : ℤ) e.2.1.2.2)
  let sumSq := zs2Add (zs2Add (zs2Mul d1 d1) (zs2Mul d2 d2)) (zs2Add (zs2Mul d3 d3) (zs2Mul d4 d4))
  let lhs := zs2Scale ((2 : ℤ) ^ (2 * S₀ + 2)) sumSq
  let den := (D : ℤ) * p2
  ltZS2 lhs (den * den, 0)

lemma basicPredQ_agree (q : QuatZ) (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (e : List (Fin 6) × QuatS2) :
    basicPredQ q e = basicPredSU (quatSU (quatZVal q) hqnorm) e := by
  have hsu : suToQuat (quatSU (quatZVal q) hqnorm) = quatZVal q := suToQuat_quatSU _ hqnorm
  have hden_pos : (0 : ℝ) < (q.2 : ℝ) * (2 : ℝ) ^ e.2.2 :=
    mul_pos (Nat.cast_pos.mpr hqD) (by positivity)
  have hden2_pos : 0 < ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := sq_pos_of_pos hden_pos
  have heps_eq : (ε₀SK / 2) ^ 2 = 1 / ((2 : ℝ) ^ (2 * S₀ + 2)) := by
    dsimp [ε₀SK]
    calc (((1 / 2 : ℝ) ^ S₀) / 2) ^ 2
        = ((1 / 2 : ℝ) ^ S₀) ^ 2 / 4 := by rw [div_pow]; norm_num
      _ = 1 / ((2 : ℝ) ^ (S₀ * 2) * 2 ^ 2) := by
          rw [div_pow, one_pow, div_pow, one_pow, div_div, ← pow_mul]; norm_num
      _ = 1 / (2 : ℝ) ^ (2 * S₀ + 2) := by
          rw [← pow_add, show S₀ * 2 + 2 = 2 * S₀ + 2 by ring]
  have hlhs_val : zs2Val (zs2Scale ((2 : ℤ) ^ (2 * S₀ + 2))
      (zs2Add (zs2Add
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1)))
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))))
        (zs2Add
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1)))
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2)))))) =
      (2 : ℝ) ^ (2 * S₀ + 2) * (((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 *
        quatNormSq (quatSub (quatZVal q) (quatS2Val e.2))) := by
    simp only [zs2Val_scale, zs2Val_add, zs2Val_mul, zs2Val_sub]
    simp only [zs2Val, Int.cast_zero, zero_mul, add_zero, quatNormSq, quatSub, quatZVal, quatS2Val, q4s2Val]
    have h2S : ((2 : ℤ) ^ (2 * S₀ + 2) : ℝ) = (2 : ℝ) ^ (2 * S₀ + 2) := by norm_cast
    have h2E : ((2 : ℤ) ^ e.2.2 : ℝ) = (2 : ℝ) ^ e.2.2 := by norm_cast
    push_cast
    have hqR : (q.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqD).ne'
    have h2R : (2 : ℝ) ^ e.2.2 ≠ 0 := by positivity
    field_simp
    ring
  have hrhs_val : zs2Val (((q.2 : ℤ) * (2 : ℤ) ^ e.2.2) * ((q.2 : ℤ) * (2 : ℤ) ^ e.2.2), 0) =
      ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := by
    simp [zs2Val]; ring
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (2 * S₀ + 2) := by positivity
  have hiff :
      ltZS2 (zs2Scale ((2 : ℤ) ^ (2 * S₀ + 2))
        (zs2Add (zs2Add
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1)))
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))))
          (zs2Add
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1)))
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2))))))
        (((q.2 : ℤ) * (2 : ℤ) ^ e.2.2) * ((q.2 : ℤ) * (2 : ℤ) ^ e.2.2), 0) = true ↔
      quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)) < 1 / (2 : ℝ) ^ (2 * S₀ + 2) := by
    rw [ltZS2_iff, hlhs_val, hrhs_val]
    constructor <;> intro h
    · rw [lt_div_iff₀ hpow2]
      have hdiv : (quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)) * (2 : ℝ) ^ (2 * S₀ + 2)) *
          ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 < 1 * ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := by
        linarith
      exact lt_of_mul_lt_mul_right hdiv hden2_pos.le
    · rw [lt_div_iff₀ hpow2] at h
      calc (2 : ℝ) ^ (2 * S₀ + 2) * (((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 *
            quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)))
          = (quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)) * (2 : ℝ) ^ (2 * S₀ + 2)) *
              ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := by ring
        _ < 1 * ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := mul_lt_mul_of_pos_right h hden2_pos
        _ = ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := one_mul _
  rw [Bool.eq_iff_iff]
  dsimp only [basicPredQ, basicPredSU]
  rw [hiff, hsu, heps_eq, decide_eq_true_eq]

/-! ### 2.3 Group Commutator Decomposer gc and Recursion Depth n_of_k -/

lemma B0_exists :
    ∃ B₀ : ℕ, 14 ≤ B₀ ∧
      (1 / 2 : ℝ) ^ B₀ ≤ 1 / (10000 * cSK ^ 8 + 1) ∧
      (1 / 2 : ℝ) ^ B₀ ≤ (ε₀SK * cSK ^ 2) ^ 4 := by
  have hmin : 0 < min (1 / (10000 * cSK ^ 8 + 1)) ((ε₀SK * cSK ^ 2) ^ 4) :=
    lt_min (div_pos one_pos (by have := cSK_pos; positivity))
      (pow_pos (mul_pos eps0_pos (sq_pos_of_pos cSK_pos)) 4)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hmin (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max N 14, le_max_right _ _, ?_, ?_⟩
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 14)).trans
      (hN.le.trans (min_le_left _ _))
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 14)).trans
      (hN.le.trans (min_le_right _ _))

def B₀ : ℕ := Classical.choose B0_exists
lemma B0_ge14 : 14 ≤ B₀ := (Classical.choose_spec B0_exists).1
lemma B0_le_inv : (1 / 2 : ℝ) ^ B₀ ≤ 1 / (10000 * cSK ^ 8 + 1) := (Classical.choose_spec B0_exists).2.1
lemma B0_le_r4 : (1 / 2 : ℝ) ^ B₀ ≤ (ε₀SK * cSK ^ 2) ^ 4 := (Classical.choose_spec B0_exists).2.2

def M_of_level (k : ℕ) : ℕ := B₀ * (2 ^ k + 1)

lemma epsSeq_pos (k : ℕ) : 0 < epsSeq cSK ε₀SK k := by
  induction k with
  | zero => exact eps0_pos
  | succ k ih =>
      simp only [epsSeq, Function.iterate_succ_apply']
      exact mul_pos cSK_pos (Real.rpow_pos_of_pos ih _)

lemma epsSeq_le_eps0 (k : ℕ) : epsSeq cSK ε₀SK k ≤ ε₀SK := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      simp only [epsSeq, Function.iterate_succ_apply']
      have hpk := epsSeq_pos k
      have hsq : cSK * Real.sqrt (epsSeq cSK ε₀SK k) ≤ 1 := by
        have h1 : cSK ^ 2 * epsSeq cSK ε₀SK k ≤ 1 / 2 := by
          nlinarith [eps0_mul_c_sq_le, sq_nonneg cSK]
        have hsq' : (cSK * Real.sqrt (epsSeq cSK ε₀SK k)) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt hpk.le]; linarith
        exact (Real.le_sqrt_of_sq_le hsq').trans (by norm_num)
      have hrpow : epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) = epsSeq cSK ε₀SK k * Real.sqrt (epsSeq cSK ε₀SK k) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpk, Real.rpow_one, Real.sqrt_eq_rpow]
      change cSK * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) ≤ ε₀SK
      rw [hrpow]
      calc cSK * (epsSeq cSK ε₀SK k * Real.sqrt (epsSeq cSK ε₀SK k))
          = (cSK * Real.sqrt (epsSeq cSK ε₀SK k)) * epsSeq cSK ε₀SK k := by ring
        _ ≤ 1 * epsSeq cSK ε₀SK k := mul_le_mul_of_nonneg_right hsq hpk.le
        _ ≤ ε₀SK := by linarith

lemma c2_epsSeq_eq (k : ℕ) :
    cSK ^ 2 * epsSeq cSK ε₀SK k = (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp [epsSeq]; ring
  | succ k ih =>
      have hstep : epsSeq cSK ε₀SK (k + 1) = cSK * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep]
      have hpk := epsSeq_pos k
      have hc := cSK_pos
      have hr := mul_pos eps0_pos (sq_pos_of_pos hc)
      calc cSK ^ 2 * (cSK * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2))
          = (cSK ^ 2) ^ ((3 : ℝ) / 2) * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) := by
            have hc3 : (cSK ^ 2) ^ ((3 : ℝ) / 2) = cSK ^ 3 := by
              rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (sq_pos_of_pos hc),
                Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
              ring
            rw [hc3]; ring
        _ = (cSK ^ 2 * epsSeq cSK ε₀SK k) ^ ((3 : ℝ) / 2) := by
            rw [← Real.mul_rpow (sq_nonneg cSK) hpk.le]
        _ = ((ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ k)) ^ ((3 : ℝ) / 2) := by rw [ih]
        _ = (ε₀SK * cSK ^ 2) ^ (((3 / 2 : ℝ) ^ k) * ((3 : ℝ) / 2)) := by
            rw [← Real.rpow_mul hr.le]
        _ = (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; congr 1

lemma pow_M_le_epsSeq4 (k : ℕ) :
    (1 / 2 : ℝ) ^ M_of_level k ≤ 1 / 10000 * epsSeq cSK ε₀SK k ^ 4 := by
  have hc := cSK_pos
  have hc8 : 0 < cSK ^ 8 := pow_pos hc 8
  have hr : 0 < ε₀SK * cSK ^ 2 := mul_pos eps0_pos (sq_pos_of_pos hc)
  have hr1 : ε₀SK * cSK ^ 2 ≤ 1 := eps0_mul_c_sq_le.trans (by norm_num)
  have hpow2 : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2) k
  have hr_pow : ((ε₀SK * cSK ^ 2) ^ 4) ^ ((2 : ℕ) ^ k) ≤ (cSK ^ 2 * epsSeq cSK ε₀SK k) ^ 4 := by
    rw [c2_epsSeq_eq, ← Real.rpow_natCast ((ε₀SK * cSK ^ 2) ^ 4),
      ← Real.rpow_natCast (ε₀SK * cSK ^ 2) 4, ← Real.rpow_mul hr.le,
      ← Real.rpow_natCast ((ε₀SK * cSK ^ 2) ^ _) 4, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1
    rw [show (((2 : ℕ) ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by norm_cast]
    rw [mul_comm ((3 / 2 : ℝ) ^ k)]
    exact mul_le_mul_of_nonneg_left hpow2 (by norm_num)
  have hB1 := B0_le_inv
  have hB2 := pow_le_pow_left₀ (by positivity) B0_le_r4 ((2 : ℕ) ^ k)
  calc (1 / 2 : ℝ) ^ M_of_level k
      = (1 / 2 : ℝ) ^ B₀ * ((1 / 2 : ℝ) ^ B₀) ^ ((2 : ℕ) ^ k) := by
        dsimp [M_of_level]; rw [mul_add, mul_one, pow_add, pow_mul, mul_comm _ ((1 / 2 : ℝ) ^ B₀)]
    _ ≤ (1 / (10000 * cSK ^ 8 + 1)) * ((ε₀SK * cSK ^ 2) ^ 4) ^ ((2 : ℕ) ^ k) := by
        gcongr
    _ ≤ (1 / (10000 * cSK ^ 8)) * (cSK ^ 2 * epsSeq cSK ε₀SK k) ^ 4 := by
        have hinv : 1 / (10000 * cSK ^ 8 + 1) ≤ 1 / (10000 * cSK ^ 8) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact mul_le_mul hinv hr_pow (by positivity) (by positivity)
    _ = 1 / 10000 * epsSeq cSK ε₀SK k ^ 4 := by
        rw [mul_pow, show (cSK ^ 2) ^ 4 = cSK ^ 8 by ring]
        field_simp


noncomputable def gcCoreFn : ℕ × (ℤ × (ℤ × ℤ)) → QuatZ × QuatZ :=
  Classical.choose GL2QFT.Circuits.sk_gc_poly_spec

noncomputable def gcCoreFn_spec := Classical.choose_spec GL2QFT.Circuits.sk_gc_poly_spec

def gcCore (P : ℕ) (iq1 iq2 iq3 : ℤ) : QuatZ × QuatZ :=
  gcCoreFn (P, (iq1, (iq2, iq3)))

lemma gcCore_denom_pos {P : ℕ} (hP : 0 < P) (iq1 iq2 iq3 : ℤ) :
    0 < (gcCore P iq1 iq2 iq3).1.2 ∧ 0 < (gcCore P iq1 iq2 iq3).2.2 :=
  ⟨(gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).1, (gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).2.1⟩

lemma gcCore_normSq {P : ℕ} (hP : 0 < P) (iq1 iq2 iq3 : ℤ) :
    quatNormSq (quatZVal (gcCore P iq1 iq2 iq3).1) = 1 ∧
    quatNormSq (quatZVal (gcCore P iq1 iq2 iq3).2) = 1 :=
  ⟨(gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).2.2.1, (gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).2.2.2⟩

def gc (k : ℕ) (Δ : SU 2) : SU 2 × SU 2 :=
  let P : ℕ := 2 ^ M_of_level k
  let q := suToQuat Δ
  let iq1 := Int.floor ((P : ℝ) * q.x)
  let iq2 := Int.floor ((P : ℝ) * q.y)
  let iq3 := Int.floor ((P : ℝ) * q.z)
  let VW := gcCore P iq1 iq2 iq3
  have hnorm := gcCore_normSq (by positivity : 0 < P) iq1 iq2 iq3
  (quatSU (quatZVal VW.1) hnorm.1, quatSU (quatZVal VW.2) hnorm.2)

lemma gc_spec (k : ℕ) (Δ : SU 2) (hΔ : opDist 1 Δ < epsSeq cSK ε₀SK k) :
    opDist ((gc k Δ).1 * (gc k Δ).2 * (gc k Δ).1⁻¹ * (gc k Δ).2⁻¹) Δ <
      200 * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) ∧
    opDist 1 (gc k Δ).1 < 10 * Real.sqrt (epsSeq cSK ε₀SK k) ∧
    opDist 1 (gc k Δ).2 < 10 * Real.sqrt (epsSeq cSK ε₀SK k) := by
  obtain ⟨ε, hε_def⟩ : ∃ ε, ε = epsSeq cSK ε₀SK k := ⟨_, rfl⟩
  rw [← hε_def] at hΔ ⊢
  have hε_pos : 0 < ε := hε_def ▸ epsSeq_pos k
  have hε_le : ε ≤ 1 / 100 := hε_def ▸ ((epsSeq_le_eps0 k).trans eps0_le_hundredth)
  have hM_ge14 : 14 ≤ M_of_level k := by
    dsimp only [M_of_level]
    exact B0_ge14.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hpowM : (1 / 2 : ℝ) ^ M_of_level k ≤ 1 / 10000 * ε ^ 4 := by
    rw [hε_def]; exact pow_M_le_epsSeq4 k
  have hspec := gcCoreFn_spec.2.2.2 (M_of_level k) ε Δ hM_ge14 hε_pos hε_le hpowM hΔ
  dsimp only at hspec
  obtain ⟨V, W, hV, hW, hcomm, hV1, hW1⟩ := hspec
  have hgc1 : (gc k Δ).1 = V := by
    ext r c
    change (quatMat (quatZVal (gcCore (2 ^ M_of_level k)
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).x))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).y))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).z))).1)) r c = V.1 r c
    rw [hV]
    rfl
  have hgc2 : (gc k Δ).2 = W := by
    ext r c
    change (quatMat (quatZVal (gcCore (2 ^ M_of_level k)
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).x))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).y))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).z))).2)) r c = W.1 r c
    rw [hW]
    rfl
  rw [hgc1, hgc2]
  exact ⟨hcomm, hV1, hW1⟩

/-! ### 2.4 Recursion Depth n_of_k and Final SK Bound -/

def C₀ : ℕ := Nat.ceil (1 / cSK ^ 2) + 1

lemma C0_ge1 : 1 ≤ C₀ := by dsimp [C₀]; omega
lemma inv_c2_le_C0 : 1 / cSK ^ 2 ≤ C₀ := by
  dsimp [C₀]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)

def nStep (M : ℕ) (st : ℕ × ℕ × ℕ) (_ : Bool) : ℕ × ℕ × ℕ :=
  if st.2.1 < M * st.2.2 then (st.1 + 1, 3 * st.2.1, 2 * st.2.2) else st

def n_of_k (k : ℕ) : ℕ :=
  let M := k + 4 + C₀
  ((List.replicate (2 * M) true).foldl (nStep M) (0, 1, 1)).1

lemma two_pow3_ge (n : ℕ) : (n + 2) * 2 ^ n ≤ 2 * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have : (n + 3) * 2 ^ (n + 1) = (2 * n + 6) * 2 ^ n := by rw [pow_succ]; ring
      have h3 : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ]; ring
      have hn : (2 * n + 6) * 2 ^ n ≤ 3 * ((n + 2) * 2 ^ n) := by
        have : 2 * n + 6 ≤ 3 * (n + 2) := by omega
        calc (2 * n + 6) * 2 ^ n ≤ (3 * (n + 2)) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) this
          _ = 3 * ((n + 2) * 2 ^ n) := by ring
      linarith

private lemma foldl_nStep_fixed (M : ℕ) :
    ∀ (L : List Bool) (s : ℕ × ℕ × ℕ), ¬ s.2.1 < M * s.2.2 → L.foldl (nStep M) s = s := by
  intro L
  induction L with
  | nil => intro s _; rfl
  | cons b L ih =>
      intro s hs
      simp only [List.foldl_cons]
      have h1 : nStep M s b = s := by simp [nStep, hs]
      rw [h1]
      exact ih s hs

lemma n_of_k_spec (k : ℕ) :
    let M := k + 4 + C₀
    let n := n_of_k k
    M * 2 ^ n ≤ 3 ^ n ∧
    5 ^ n ≤ 5 * M ^ 4 ∧
    2 ^ n ≤ 5 * M ^ 4 ∧
    epsSeq cSK ε₀SK n < (1 / 2 : ℝ) ^ (k + 4) := by
  set M := k + 4 + C₀
  have hM_pos : 1 ≤ M := by omega
  have hinv : ∀ (L : List Bool) (n : ℕ),
      (∀ m < n, 3 ^ m < M * 2 ^ m) →
      let res := L.foldl (nStep M) (n, 3 ^ n, 2 ^ n)
      res.2.1 = 3 ^ res.1 ∧ res.2.2 = 2 ^ res.1 ∧
      (∀ m < res.1, 3 ^ m < M * 2 ^ m) ∧
      (3 ^ res.1 < M * 2 ^ res.1 → res.1 = n + L.length) := by
    intro L
    induction L with
    | nil =>
        intro n hn
        exact ⟨rfl, rfl, hn, fun _ => by simp⟩
    | cons b L ih =>
        intro n hn
        simp only [List.foldl_cons, List.length_cons]
        by_cases hlt : 3 ^ n < M * 2 ^ n
        · have hs : nStep M (n, 3 ^ n, 2 ^ n) b = (n + 1, 3 ^ (n + 1), 2 ^ (n + 1)) := by
            simp only [nStep, hlt, ↓reduceIte, pow_succ']
          rw [hs]
          have hn' : ∀ m < n + 1, 3 ^ m < M * 2 ^ m := fun m hm => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
            · exact hn m h
            · exact hlt
          obtain ⟨r1, r2, r3, h4⟩ := ih (n + 1) hn'
          refine ⟨r1, r2, r3, fun h => by rw [h4 h]; omega⟩
        · have hs : nStep M (n, 3 ^ n, 2 ^ n) b = (n, 3 ^ n, 2 ^ n) := by
            simp only [nStep, hlt, ↓reduceIte]
          rw [hs]
          obtain ⟨r1, r2, r3, h4⟩ := ih n hn
          refine ⟨r1, r2, r3, fun h => absurd h ?_⟩
          rw [foldl_nStep_fixed M L (n, 3 ^ n, 2 ^ n) hlt]
          exact hlt
  obtain ⟨r1, r2, hmin, hdone⟩ := hinv (List.replicate (2 * M) true) 0 (fun _ h => absurd h (Nat.not_lt_zero _))
  set n := n_of_k k
  have hn_def : n = (List.foldl (nStep M) (0, 3 ^ 0, 2 ^ 0) (List.replicate (2 * M) true)).1 := rfl
  have hge : M * 2 ^ n ≤ 3 ^ n := by
    by_contra hlt
    have hlt' : 3 ^ n < M * 2 ^ n := not_le.mp hlt
    have hdone' := hdone (by rw [← hn_def]; exact hlt')
    have hn_eq : n = 2 * M := by rw [hn_def, hdone']; simp only [Nat.zero_add, List.length_replicate]
    have h2M := two_pow3_ge (2 * M)
    have hge2M : M * 2 ^ (2 * M) ≤ 3 ^ (2 * M) := by
      have hmul : 2 * (M * 2 ^ (2 * M)) ≤ (2 * M + 2) * 2 ^ (2 * M) := by
        have hle : 2 * M ≤ 2 * M + 2 := by omega
        calc 2 * (M * 2 ^ (2 * M)) = (2 * M) * 2 ^ (2 * M) := by ring
          _ ≤ (2 * M + 2) * 2 ^ (2 * M) := Nat.mul_le_mul_right _ hle
      omega
    rw [hn_eq] at hlt'
    omega
  have h5_le : 5 ^ n ≤ 5 * M ^ 4 := by
    cases hn_val : n with
    | zero =>
        have hM4 := Nat.one_le_pow 4 M hM_pos
        simp only [pow_zero]; omega
    | succ m =>
        have hm_lt : 3 ^ m < M * 2 ^ m := hmin m (by rw [← hn_def, hn_val]; exact Nat.lt_succ_self m)
        have h4 : (3 ^ m) ^ 4 < (M * 2 ^ m) ^ 4 := Nat.pow_lt_pow_left hm_lt (by norm_num)
        have h80 : 5 ^ m * (2 ^ m) ^ 4 ≤ (3 ^ m) ^ 4 := by
          calc 5 ^ m * (2 ^ m) ^ 4 = 5 ^ m * (2 ^ 4) ^ m := by rw [← pow_mul, mul_comm m 4, pow_mul]
            _ = (5 * 2 ^ 4) ^ m := (mul_pow 5 (2 ^ 4) m).symm
            _ = 80 ^ m := by norm_num
            _ ≤ 81 ^ m := Nat.pow_le_pow_left (by norm_num) m
            _ = (3 ^ 4) ^ m := by norm_num
            _ = (3 ^ m) ^ 4 := by rw [← pow_mul, mul_comm 4 m, pow_mul]
        have hlt2 : 5 ^ m * (2 ^ m) ^ 4 < M ^ 4 * (2 ^ m) ^ 4 := by
          calc 5 ^ m * (2 ^ m) ^ 4 ≤ (3 ^ m) ^ 4 := h80
            _ < (M * 2 ^ m) ^ 4 := h4
            _ = M ^ 4 * (2 ^ m) ^ 4 := by rw [mul_pow]
        have h5m : 5 ^ m ≤ M ^ 4 := (Nat.lt_of_mul_lt_mul_right hlt2).le
        calc 5 ^ (m + 1) = 5 * 5 ^ m := by rw [pow_succ']
          _ ≤ 5 * M ^ 4 := Nat.mul_le_mul_left 5 h5m
  have h2_le : 2 ^ n ≤ 5 * M ^ 4 := (Nat.pow_le_pow_left (by norm_num) n).trans h5_le
  have herr : epsSeq cSK ε₀SK n < (1 / 2 : ℝ) ^ (k + 4) := by
    have hc2 := c2_epsSeq_eq n
    have hr_le : ε₀SK * cSK ^ 2 ≤ 1 / 2 := eps0_mul_c_sq_le
    have hM_le : (M : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
      have : (M : ℝ) * (2 : ℝ) ^ n ≤ (3 : ℝ) ^ n := by exact_mod_cast hge
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact this
    have hpow_le : (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ M := by
      have hr_pos : 0 < ε₀SK * cSK ^ 2 := mul_pos eps0_pos (sq_pos_of_pos cSK_pos)
      calc (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ n)
          ≤ (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ n) := Real.rpow_le_rpow hr_pos.le hr_le (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hM_le
        _ = (1 / 2 : ℝ) ^ M := Real.rpow_natCast _ M
    have hC0_lt : (C₀ : ℝ) < (2 : ℝ) ^ C₀ := by
      exact_mod_cast Nat.lt_two_pow_self (n := C₀)
    have hstep1 : cSK ^ 2 * epsSeq cSK ε₀SK n ≤ (1 / 2 : ℝ) ^ M := hc2.symm ▸ hpow_le
    calc epsSeq cSK ε₀SK n
        = (1 / cSK ^ 2) * (cSK ^ 2 * epsSeq cSK ε₀SK n) := by have := cSK_pos.ne'; field_simp
      _ ≤ (C₀ : ℝ) * (1 / 2 : ℝ) ^ M :=
          mul_le_mul inv_c2_le_C0 hstep1 (mul_pos (sq_pos_of_pos cSK_pos) (epsSeq_pos n)).le (by positivity)
      _ < (2 : ℝ) ^ C₀ * (1 / 2 : ℝ) ^ (k + 4 + C₀) := by
          exact mul_lt_mul_of_pos_right hC0_lt (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 4) := by
          rw [pow_add, show (1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ C₀ = (1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ C₀ by rfl]
          calc (2 : ℝ) ^ C₀ * ((1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ C₀)
              = (1 / 2 : ℝ) ^ (k + 4) * ((2 : ℝ) ^ C₀ * (1 / 2 : ℝ) ^ C₀) := by ring
            _ = (1 / 2 : ℝ) ^ (k + 4) * ((2 * (1 / 2 : ℝ)) ^ C₀) := by rw [← mul_pow]
            _ = (1 / 2 : ℝ) ^ (k + 4) := by norm_num
  exact ⟨hge, h5_le, h2_le, herr⟩

end GL2QFT_SK_Sec2

namespace GL2QFT_SK_Sec3

open scoped BigOperators
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

@[fun_prop] theorem int_add : Poly (fun x : ℤ × ℤ => x.1 + x.2) := ⟨PolyProgram.intAdd⟩
@[fun_prop] theorem int_sub : Poly (fun x : ℤ × ℤ => x.1 - x.2) := ⟨PolyProgram.intSub⟩
@[fun_prop] theorem int_mul : Poly (fun x : ℤ × ℤ => x.1 * x.2) := ⟨PolyProgram.intMul⟩
@[fun_prop] theorem int_neg : Poly (fun x : ℤ => -x) := ⟨PolyProgram.intNeg⟩
@[fun_prop] theorem int_abs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
@[fun_prop] theorem int_ofNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] theorem int_lt : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := ⟨PolyProgram.intLT⟩
@[fun_prop] theorem int_eq : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := ⟨PolyProgram.intEQ⟩
@[fun_prop] theorem int_lt_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp int_lt (Poly.pair hf hg)
@[fun_prop] theorem int_le_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (int_lt_comp hg hf)
@[fun_prop] theorem int_eq_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp int_eq (Poly.pair hf hg)
@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩

lemma enc_pair_len {α β : Type} [Coding α] [Coding β] (a : α) (b : β) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length :=
  encodePair_length enc enc (a, b)

lemma enc_bool_len (b : Bool) : (enc b).length = 1 := rfl

lemma enc_nat_len (n : ℕ) : (enc n).length = n.bits.length := rfl

lemma enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.bits.length :=
  Signed.encode_length z

/-! ### splitFun -/
/-! ### sqrtNat -/

def sqrtStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 + 1 < st.2.2 then
    let mid := (st.2.1 + st.2.2) / 2
    if mid * mid ≤ st.1 then (st.1, (mid, st.2.2)) else (st.1, (st.2.1, mid))
  else st

@[fun_prop] theorem sqrtStep_poly :
    Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => sqrtStep x.1 x.2) := by
  unfold sqrtStep
  fun_prop

noncomputable def sqrtFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × ℕ))))
      (enc (α := ℕ × (ℕ × ℕ)))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) := by
  refine PolyProgram.listFold sqrtStep_poly.program false (10 * X + 20) (fun as st pre suf _ => ?_)
  have hinv : ∀ (ls : List Bool) (s : ℕ × (ℕ × ℕ)),
      (ls.foldl sqrtStep s).1 = s.1 ∧
      (ls.foldl sqrtStep s).2.1 ≤ max s.2.1 s.2.2 ∧
      (ls.foldl sqrtStep s).2.2 ≤ max s.2.1 s.2.2 := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons b ls ih =>
        intro s
        simp only [List.foldl_cons]
        have hstep : (sqrtStep s b).1 = s.1 ∧
            (sqrtStep s b).2.1 ≤ max s.2.1 s.2.2 ∧
            (sqrtStep s b).2.2 ≤ max s.2.1 s.2.2 := by
          dsimp only [sqrtStep]
          split_ifs with h1 h2
          · exact ⟨rfl, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _), le_max_right _ _⟩
          · exact ⟨rfl, le_max_left _ _, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _)⟩
          · exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
        have hrec := ih (sqrtStep s b)
        refine ⟨hrec.1.trans hstep.1, hrec.2.1.trans (max_le hstep.2.1 hstep.2.2),
          hrec.2.2.trans (max_le hstep.2.1 hstep.2.2)⟩
  rcases st with ⟨k, ⟨lo, hi⟩⟩
  obtain ⟨h1, h2, h3⟩ := hinv pre (k, (lo, hi))
  dsimp only at h1 h2 h3
  change (enc (pre.foldl sqrtStep (k, (lo, hi)))).length ≤
    (10 * X + 20).eval (enc (as, (k, (lo, hi)))).length
  have henc_st : ∀ s : ℕ × (ℕ × ℕ),
      (enc s).length = 2 * s.1.bits.length + 1 + (2 * s.2.1.bits.length + 1 + s.2.2.bits.length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hm1 := NatBinary.length_mono h2
  have hm2 := NatBinary.length_mono h3
  have hmmax : (max lo hi).bits.length ≤ lo.bits.length + hi.bits.length := by
    rcases le_total lo hi with h | h <;> simp [h]
  rw [henc_st (pre.foldl sqrtStep (k, (lo, hi))), enc_pair_len, henc_st (k, (lo, hi)), h1]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem sqrtFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) :=
  ⟨sqrtFoldProg⟩

@[fun_prop] theorem sqrtFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × ℕ)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl sqrtStep (init x)) :=
  Poly.comp sqrtFold_poly (Poly.pair hxs hinit)

def sqrtNat (K : ℕ) : ℕ :=
  ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1

@[fun_prop] theorem sqrtNat_poly : Poly sqrtNat := by
  unfold sqrtNat; fun_prop

lemma sqrtNat_eq (K : ℕ) : sqrtNat K = Nat.sqrt K := by
  have hinv : ∀ (ls : List Bool) (lo hi : ℕ),
      lo ^ 2 ≤ K → K < hi ^ 2 → lo < hi →
      let res := ls.foldl sqrtStep (K, (lo, hi))
      res.1 = K ∧ res.2.1 ^ 2 ≤ K ∧ K < res.2.2 ^ 2 ∧ res.2.1 < res.2.2 ∧
        res.2.2 - res.2.1 - 1 ≤ (hi - lo - 1) / 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro lo hi h1 h2 h3; simp [h1, h2, h3]
    | cons b ls ih =>
        intro lo hi h1 h2 h3
        simp only [List.foldl_cons, List.length_cons]
        by_cases hgap : lo + 1 < hi
        · set mid := (lo + hi) / 2
          have hlo_lt_mid : lo < mid := by omega
          have hmid_lt_hi : mid < hi := by omega
          by_cases hsq : mid * mid ≤ K
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (mid, hi)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih mid hi (by simpa [sq] using hsq) h2 hmid_lt_hi
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, mid)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            have hmid_gt : K < mid ^ 2 := by rw [sq]; omega
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo mid h1 hmid_gt hlo_lt_mid
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
        · have heq : hi = lo + 1 := by omega
          have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, hi)) := by simp [sqrtStep, hgap]
          rw [hs]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo hi h1 h2 h3
          refine ⟨r1, r2, r3, r4, ?_⟩
          have : hi - lo - 1 = 0 := by omega
          rw [this, Nat.zero_div] at r5 ⊢
          exact r5
  obtain ⟨_, h1, h2, h3, h4⟩ := hinv (true :: K.bits) 0 (K + 1) (by simp) (by nlinarith) (by omega)
  simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h4
  have hpow : K < 2 ^ (K.size + 1) := (Nat.lt_size_self K).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hzero : K / 2 ^ (K.bits.length + 1) = 0 :=
    Nat.div_eq_of_lt (by simpa only [Nat.size_eq_bits_len] using hpow)
  rw [hzero] at h4
  have hgap : ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.2 =
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1 := by omega
  rw [Nat.eq_sqrt]
  change ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 *
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 ≤ K ∧
    K < (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1) *
      (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1)
  refine ⟨by simpa only [sq] using h1, ?_⟩
  rw [← hgap]
  simpa only [sq] using h2

/-! ### Additional Poly @[fun_prop] helpers & List utilities -/

@[fun_prop] theorem nat_add : Poly (fun x : ℕ × ℕ => x.1 + x.2) := ⟨PolyProgram.natAdd⟩
@[fun_prop] theorem nat_sub : Poly (fun x : ℕ × ℕ => x.1 - x.2) := ⟨PolyProgram.natSub⟩
@[fun_prop] theorem nat_mul : Poly (fun x : ℕ × ℕ => x.1 * x.2) := ⟨PolyProgram.natMul⟩
@[fun_prop] theorem nat_lt : Poly (fun x : ℕ × ℕ => decide (x.1 < x.2)) := ⟨PolyProgram.natLT⟩
@[fun_prop] theorem nat_eq : Poly (fun x : ℕ × ℕ => decide (x.1 = x.2)) := ⟨PolyProgram.natEQ⟩

@[fun_prop] theorem nat_lt_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp nat_lt (Poly.pair hf hg)

@[fun_prop] theorem nat_le_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (nat_lt_comp hg hf)

@[fun_prop] theorem nat_eq_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp nat_eq (Poly.pair hf hg)

@[fun_prop] theorem list_cons {α : Type} [Coding α] :
    Poly (fun x : α × List α => x.1 :: x.2) := ⟨PolyProgram.listCons enc⟩

@[fun_prop] theorem list_headD {α : Type} [Coding α] [Inhabited α] :
    Poly (fun xs : List α => xs.head?.getD default) := ⟨PolyProgram.listHead enc default⟩

@[fun_prop] theorem list_isEmpty {α : Type} [Coding α] :
    Poly (fun xs : List α => xs.isEmpty) := ⟨PolyProgram.listIsEmpty enc⟩

@[fun_prop] theorem bool_and : Poly (fun x : Bool × Bool => x.1 && x.2) := ⟨PolyProgram.boolAnd⟩
@[fun_prop] theorem bool_or : Poly (fun x : Bool × Bool => x.1 || x.2) := ⟨PolyProgram.boolOr⟩

@[fun_prop] theorem list_cons_comp {α β : Type} [Coding α] [Coding β] {a : α → β} {xs : α → List β}
    (ha : Poly a) (hxs : Poly xs) : Poly (fun x => a x :: xs x) :=
  Poly.comp list_cons (Poly.pair ha hxs)

@[fun_prop] theorem list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).take (n x)) :=
  Poly.comp list_take (Poly.pair hxs hn)

@[fun_prop] theorem list_drop_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).drop (n x)) :=
  Poly.comp list_drop (Poly.pair hxs hn)

@[fun_prop] theorem list_reverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun x => (xs x).reverse) :=
  Poly.comp list_reverse hxs

@[fun_prop] theorem nat_add_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp nat_add (Poly.pair hf hg)

@[fun_prop] theorem nat_sub_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp nat_sub (Poly.pair hf hg)

@[fun_prop] theorem nat_mul_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp nat_mul (Poly.pair hf hg)

def pow2Cap (capList : List Bool) (m : ℕ) : ℕ :=
  (capList.take m).foldl (fun acc _ => 2 * acc) 1

noncomputable def pow2FoldProg :
    PolyProgram (encodePair (encodeList encodeBool) Nat.bits) Nat.bits
      (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
  have hstep : Poly (fun x : ℕ × Bool => 2 * x.1) := by fun_prop
  refine PolyProgram.listFoldLinear hstep.program false 5 (fun n b => ?_)
  change (2 * n).bits.length ≤ n.bits.length + 5 * (2 * (enc b).length + 1)
  have hle : (2 * n).bits.length ≤ n.bits.length + 1 := by
    have : 2 * n = n + n := by omega
    rw [this]; have := NatBinary.add_length n n; omega
  have hb : (enc b).length = 1 := rfl
  omega

@[fun_prop] theorem pow2Fold_poly :
    Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) :=
  ⟨pow2FoldProg⟩

@[fun_prop] theorem pow2Fold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun acc _ => 2 * acc) (init x)) :=
  Poly.comp pow2Fold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem pow2Cap_poly : Poly (fun x : List Bool × ℕ => pow2Cap x.1 x.2) := by
  unfold pow2Cap; fun_prop

lemma pow2Cap_eq {capList : List Bool} {m : ℕ} (hm : m ≤ capList.length) :
    pow2Cap capList m = 2 ^ m := by
  have hlen : (capList.take m).length = m := List.length_take_of_le hm
  have hfold : ∀ ls : List Bool, ∀ acc : ℕ,
      ls.foldl (fun a _ => 2 * a) acc = acc * 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons _ ls ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih, pow_succ']
        ring
  unfold pow2Cap
  rw [hfold, hlen, one_mul]

def nStepFull (st : ℕ × (ℕ × (ℕ × ℕ))) (_ : Bool) : ℕ × (ℕ × (ℕ × ℕ)) :=
  if st.2.2.1 < st.1 * st.2.2.2 then (st.1, (st.2.1 + 1, (3 * st.2.2.1, 2 * st.2.2.2))) else st

@[fun_prop] theorem nStepFull_poly :
    Poly (fun x : (ℕ × (ℕ × (ℕ × ℕ))) × Bool => nStepFull x.1 x.2) := by
  unfold nStepFull; fun_prop

noncomputable def nFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × (ℕ × ℕ)))))
      (enc (α := ℕ × (ℕ × (ℕ × ℕ))))
      (fun x : List Bool × (ℕ × (ℕ × (ℕ × ℕ))) => x.1.foldl nStepFull x.2) := by
  refine PolyProgram.listFoldLinear nStepFull_poly.program false 30 (fun st b => ?_)
  rcases st with ⟨M, ⟨n, ⟨p3, p2⟩⟩⟩
  have henc_st : ∀ a0 a1 a2 a3 : ℕ,
      (enc (a0, (a1, (a2, a3)))).length =
        2 * a0.bits.length + 1 + (2 * a1.bits.length + 1 + (2 * a2.bits.length + 1 + a3.bits.length)) := by
    intro a0 a1 a2 a3; simp only [enc, Coding.encode, encodePair_length]
  change (enc (nStepFull (M, (n, (p3, p2))) b)).length ≤
    (enc (M, (n, (p3, p2)))).length + 30 * (2 * (enc b).length + 1)
  have hadd1 := NatBinary.add_length n 1
  have h1len : (1 : ℕ).bits.length = 1 := rfl
  have h3len : (3 * p3).bits.length ≤ p3.bits.length + 2 := by
    have hA := NatBinary.add_length p3 p3
    have hB := NatBinary.add_length (p3 + p3) p3
    have : 3 * p3 = p3 + p3 + p3 := by omega
    rw [this]; omega
  have h2len : (2 * p2).bits.length ≤ p2.bits.length + 1 := by
    have hA := NatBinary.add_length p2 p2
    have : 2 * p2 = p2 + p2 := by omega
    rw [this]; omega
  have hb : (enc b).length = 1 := rfl
  by_cases hlt : p3 < M * p2
  · simp only [nStepFull, hlt, ↓reduceIte, henc_st, hb]
    omega
  · simp only [nStepFull, hlt, ↓reduceIte]; omega

@[fun_prop] theorem nFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × (ℕ × ℕ))) => x.1.foldl nStepFull x.2) :=
  ⟨nFoldProg⟩

@[fun_prop] theorem nFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × (ℕ × ℕ))} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl nStepFull (init x)) :=
  Poly.comp nFold_poly (Poly.pair hxs hinit)

def nOfM (capList : List Bool) (M : ℕ) : ℕ :=
  ((capList.take (2 * M)).foldl nStepFull (M, (0, (1, 1)))).2.1

@[fun_prop] theorem nOfM_poly : Poly (fun x : List Bool × ℕ => nOfM x.1 x.2) := by
  unfold nOfM; fun_prop

/-! ### Additional _comp @[fun_prop] Combinators -/

@[fun_prop] theorem int_add_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp int_add (Poly.pair hf hg)
@[fun_prop] theorem int_sub_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp int_sub (Poly.pair hf hg)
@[fun_prop] theorem int_mul_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp int_mul (Poly.pair hf hg)
@[fun_prop] theorem int_neg_comp {α : Type} [Coding α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun x => -f x) := Poly.comp int_neg hf
@[fun_prop] theorem int_abs_comp {α : Type} [Coding α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun x => (f x).natAbs) := Poly.comp int_abs hf
@[fun_prop] theorem int_ofNat_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x : ℤ)) := Poly.comp int_ofNat hf
@[fun_prop] theorem nat_div_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) := Poly.comp nat_div (Poly.pair hf hg)
@[fun_prop] theorem nat_mod_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := Poly.comp nat_mod (Poly.pair hf hg)
@[fun_prop] theorem nat_asList_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x).bits) := Poly.comp nat_asList_poly hf
@[fun_prop] theorem bool_and_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp bool_and (Poly.pair hf hg)
@[fun_prop] theorem bool_or_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp bool_or (Poly.pair hf hg)
@[fun_prop] theorem bool_not_comp {α : Type} [Coding α] {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !(f x)) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem list_tail_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).tail) :=
  Poly.comp (Poly.list_tail (α := β)) hxs
@[fun_prop] theorem list_isEmpty_comp {α β : Type} [Coding α] [Coding β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).isEmpty) :=
  Poly.comp (list_isEmpty (α := β)) hxs
@[fun_prop] theorem list_length_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).length) :=
  Poly.comp (Poly.list_length (α := β)) hxs
@[fun_prop] theorem list_append_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs ys : α → List β} (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => xs x ++ ys x) :=
  Poly.comp (Poly.list_append (α := β)) (Poly.pair hxs hys)
@[fun_prop] theorem list_headD_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).head?.getD default) :=
  Poly.comp (list_headD (α := β)) hxs
@[fun_prop] theorem nat_max_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have h : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, Nat.le_of_not_ge hle]
  rw [h]
  exact Poly.ite (nat_le_comp hf hg) hg hf
@[fun_prop] theorem pow2Cap_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {m : α → ℕ} (hcs : Poly cs) (hm : Poly m) :
    Poly (fun x => pow2Cap (cs x) (m x)) := by
  change Poly (fun x => (fun p : List Bool × ℕ => pow2Cap p.1 p.2) (cs x, m x))
  exact Automatic.Poly.comp (f := fun p : List Bool × ℕ => pow2Cap p.1 p.2) pow2Cap_poly (Automatic.Poly.pair hcs hm)
@[fun_prop] theorem nOfM_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {m : α → ℕ} (hcs : Poly cs) (hm : Poly m) :
    Poly (fun x => nOfM (cs x) (m x)) := by
  change Poly (fun x => (fun p : List Bool × ℕ => nOfM p.1 p.2) (cs x, m x))
  exact Automatic.Poly.comp (f := fun p : List Bool × ℕ => nOfM p.1 p.2) nOfM_poly (Automatic.Poly.pair hcs hm)
@[fun_prop] theorem sqrtNat_poly_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => sqrtNat (f x)) :=
  Poly.comp sqrtNat_poly hf
/-! ### Exact Quaternion and Z[√2] Poly Ops -/

abbrev ZS2P := ℤ × ℤ
abbrev Q4S2P := (ZS2P × ZS2P) × (ZS2P × ZS2P)
abbrev QuatS2P := Q4S2P × ℕ
abbrev Q4ZP := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZP := Q4ZP × ℕ

def quatS2OneP : QuatS2P := ((((1, 0), (0, 0)), ((0, 0), (0, 0))), 0)
def quatZOneP : QuatZP := (((1, 0), (0, 0)), 1)

def zs2AddP (x : ZS2P × ZS2P) : ZS2P := (x.1.1 + x.2.1, x.1.2 + x.2.2)
def zs2SubP (x : ZS2P × ZS2P) : ZS2P := (x.1.1 - x.2.1, x.1.2 - x.2.2)
def zs2NegP (x : ZS2P) : ZS2P := (-x.1, -x.2)
def zs2ScaleP (x : ℤ × ZS2P) : ZS2P := (x.1 * x.2.1, x.1 * x.2.2)
def zs2MulP (x : ZS2P × ZS2P) : ZS2P :=
  (x.1.1 * x.2.1 + 2 * x.1.2 * x.2.2, x.1.1 * x.2.2 + x.1.2 * x.2.1)

@[fun_prop] theorem zs2AddP_poly : Poly zs2AddP := by unfold zs2AddP; fun_prop
@[fun_prop] theorem zs2SubP_poly : Poly zs2SubP := by unfold zs2SubP; fun_prop
@[fun_prop] theorem zs2NegP_poly : Poly zs2NegP := by unfold zs2NegP; fun_prop
@[fun_prop] theorem zs2ScaleP_poly : Poly zs2ScaleP := by unfold zs2ScaleP; fun_prop
@[fun_prop] theorem zs2MulP_poly : Poly zs2MulP := by unfold zs2MulP; fun_prop

@[fun_prop] theorem zs2AddP_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => zs2AddP (a x, b x)) := Poly.comp zs2AddP_poly (Poly.pair ha hb)
@[fun_prop] theorem zs2SubP_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => zs2SubP (a x, b x)) := Poly.comp zs2SubP_poly (Poly.pair ha hb)
@[fun_prop] theorem zs2NegP_poly_comp {α : Type} [Coding α] {a : α → ZS2P} (ha : Poly a) :
    Poly (fun x => zs2NegP (a x)) := Poly.comp zs2NegP_poly ha
@[fun_prop] theorem zs2ScaleP_poly_comp {α : Type} [Coding α] {c : α → ℤ} {a : α → ZS2P} (hc : Poly c) (ha : Poly a) :
    Poly (fun x => zs2ScaleP (c x, a x)) := Poly.comp zs2ScaleP_poly (Poly.pair hc ha)
@[fun_prop] theorem zs2MulP_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => zs2MulP (a x, b x)) := Poly.comp zs2MulP_poly (Poly.pair ha hb)

def nonnegZS2P (x : ZS2P) : Bool :=
  if 0 ≤ x.1 then
    if 0 ≤ x.2 then true else decide (2 * x.2 * x.2 ≤ x.1 * x.1)
  else
    if 0 ≤ x.2 then decide (x.1 * x.1 ≤ 2 * x.2 * x.2) else false

@[fun_prop] theorem nonnegZS2P_poly : Poly nonnegZS2P := by unfold nonnegZS2P; fun_prop
@[fun_prop] theorem nonnegZS2P_poly_comp {α : Type} [Coding α] {f : α → ZS2P} (hf : Poly f) :
    Poly (fun x => nonnegZS2P (f x)) := Poly.comp nonnegZS2P_poly hf

def ltZS2P (x : ZS2P × ZS2P) : Bool := !(nonnegZS2P (zs2SubP x))

@[fun_prop] theorem ltZS2P_poly : Poly ltZS2P := by unfold ltZS2P; fun_prop
@[fun_prop] theorem ltZS2P_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => ltZS2P (a x, b x)) := Poly.comp ltZS2P_poly (Poly.pair ha hb)

def intFloorDivP (x : ℤ × ℕ) : ℤ :=
  if 0 ≤ x.1 then ((x.1.natAbs / x.2 : ℕ) : ℤ)
  else if x.1.natAbs % x.2 = 0 then -((x.1.natAbs / x.2 : ℕ) : ℤ)
  else -(((x.1.natAbs / x.2 : ℕ) : ℤ) + 1)

@[fun_prop] theorem intFloorDivP_poly : Poly intFloorDivP := by unfold intFloorDivP; fun_prop
@[fun_prop] theorem intFloorDivP_poly_comp {α : Type} [Coding α] {z : α → ℤ} {q : α → ℕ}
    (hz : Poly z) (hq : Poly q) : Poly (fun x => intFloorDivP (z x, q x)) :=
  Poly.comp intFloorDivP_poly (Poly.pair hz hq)

def floorZS2DivP (x : ZS2P × ℕ) : ℤ :=
  let s := sqrtNat (2 * x.1.2.natAbs * x.1.2.natAbs)
  let z0 : ℤ := if 0 ≤ x.1.2 then (s : ℤ) else -((s : ℤ) + 1)
  let m0 := intFloorDivP (x.1.1 + z0, x.2)
  if nonnegZS2P (zs2SubP (x.1, ((m0 + 1) * (x.2 : ℤ), 0))) then m0 + 1 else m0

@[fun_prop] theorem floorZS2DivP_poly : Poly floorZS2DivP := by unfold floorZS2DivP; fun_prop
@[fun_prop] theorem floorZS2DivP_poly_comp {α : Type} [Coding α] {x : α → ZS2P} {q : α → ℕ}
    (hx : Poly x) (hq : Poly q) : Poly (fun a => floorZS2DivP (x a, q a)) :=
  Poly.comp floorZS2DivP_poly (Poly.pair hx hq)

def q4s2ConjP (q : Q4S2P) : Q4S2P := ((q.1.1, zs2NegP q.1.2), (zs2NegP q.2.1, zs2NegP q.2.2))
def q4zToS2P (a : Q4ZP) : Q4S2P := (((a.1.1, 0), (a.1.2, 0)), ((a.2.1, 0), (a.2.2, 0)))

@[fun_prop] theorem q4s2ConjP_poly : Poly q4s2ConjP := by unfold q4s2ConjP; fun_prop
@[fun_prop] theorem q4s2ConjP_poly_comp {α : Type} [Coding α] {q : α → Q4S2P} (hq : Poly q) :
    Poly (fun x => q4s2ConjP (q x)) := Poly.comp q4s2ConjP_poly hq
@[fun_prop] theorem q4zToS2P_poly : Poly q4zToS2P := by unfold q4zToS2P; fun_prop
@[fun_prop] theorem q4zToS2P_poly_comp {α : Type} [Coding α] {a : α → Q4ZP} (ha : Poly a) :
    Poly (fun x => q4zToS2P (a x)) := Poly.comp q4zToS2P_poly ha

def q4s2MulP (x : Q4S2P × Q4S2P) : Q4S2P :=
  let a := x.1
  let b := x.2
  ((zs2SubP (zs2SubP (zs2SubP (zs2MulP (a.1.1, b.1.1), zs2MulP (a.1.2, b.1.2)),
      zs2MulP (a.2.1, b.2.1)), zs2MulP (a.2.2, b.2.2)),
    zs2SubP (zs2AddP (zs2AddP (zs2MulP (a.1.1, b.1.2), zs2MulP (a.1.2, b.1.1)),
      zs2MulP (a.2.1, b.2.2)), zs2MulP (a.2.2, b.2.1))),
   (zs2AddP (zs2AddP (zs2SubP (zs2MulP (a.1.1, b.2.1), zs2MulP (a.1.2, b.2.2)),
      zs2MulP (a.2.1, b.1.1)), zs2MulP (a.2.2, b.1.2)),
    zs2AddP (zs2SubP (zs2AddP (zs2MulP (a.1.1, b.2.2), zs2MulP (a.1.2, b.2.1)),
      zs2MulP (a.2.1, b.1.2)), zs2MulP (a.2.2, b.1.1))))

@[fun_prop] theorem q4s2MulP_poly : Poly q4s2MulP := by unfold q4s2MulP; fun_prop
@[fun_prop] theorem q4s2MulP_poly_comp {α : Type} [Coding α] {a b : α → Q4S2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => q4s2MulP (a x, b x)) := Poly.comp q4s2MulP_poly (Poly.pair ha hb)

def quatZMulS2InvCap (x : List Bool × (QuatZP × QuatS2P)) : Q4S2P × ℕ :=
  (q4s2MulP (q4zToS2P x.2.1.1, q4s2ConjP x.2.2.1), x.2.1.2 * pow2Cap x.1 x.2.2.2)

@[fun_prop] theorem quatZMulS2InvCap_poly : Poly quatZMulS2InvCap := by unfold quatZMulS2InvCap; fun_prop
@[fun_prop] theorem quatZMulS2InvCap_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {a : α → QuatZP} {b : α → QuatS2P}
    (hcs : Poly cs) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => quatZMulS2InvCap (cs x, (a x, b x))) :=
  Poly.comp quatZMulS2InvCap_poly (Poly.pair hcs (Poly.pair ha hb))

/-! ### seqQuatS2P via PolyProgram.listFold & invSeqP -/

def gateQ4S2P (g : ℕ) : Q4S2P :=
  if g = 0 then (((0, 0), (-4, 0)), ((0, 0), (0, 0)))
  else if g = 1 then (((0, 0), (4, 0)), ((0, 0), (0, 0)))
  else if g = 2 then (((0, 0), (0, 0)), ((0, 0), (-4, 0)))
  else if g = 3 then (((0, 0), (0, 0)), ((0, 0), (4, 0)))
  else if g = 4 then (((2, 1), (0, -1)), ((-2, 1), (0, 1)))
  else (((2, 1), (0, 1)), ((2, -1), (0, -1)))

@[fun_prop] theorem gateQ4S2P_poly : Poly gateQ4S2P := by unfold gateQ4S2P; fun_prop
@[fun_prop] theorem gateQ4S2P_poly_comp {α : Type} [Coding α] {g : α → ℕ} (hg : Poly g) :
    Poly (fun x => gateQ4S2P (g x)) := Poly.comp gateQ4S2P_poly hg

def seqQuatStep (st : QuatS2P) (g : ℕ) : QuatS2P :=
  (q4s2MulP (st.1, gateQ4S2P g), st.2 + 2)

@[fun_prop] theorem seqQuatStep_poly : Poly (fun x : QuatS2P × ℕ => seqQuatStep x.1 x.2) := by
  unfold seqQuatStep; fun_prop

def q4s2Bound (q : Q4S2P) : ℕ :=
  max (max (max q.1.1.1.natAbs q.1.1.2.natAbs) (max q.1.2.1.natAbs q.1.2.2.natAbs))
      (max (max q.2.1.1.natAbs q.2.1.2.natAbs) (max q.2.2.1.natAbs q.2.2.2.natAbs))

private lemma q4s2Bound_gate (g : ℕ) : q4s2Bound (gateQ4S2P g) ≤ 4 := by
  unfold gateQ4S2P q4s2Bound
  split_ifs <;> decide

private lemma natAbs_four_le (a b c d : ℤ) (K : ℕ)
    (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K) (hc : c.natAbs ≤ K) (hd : d.natAbs ≤ K) :
    (a - b - c - d).natAbs ≤ 4 * K ∧
    (a + b + c - d).natAbs ≤ 4 * K ∧
    (a - b + c + d).natAbs ≤ 4 * K ∧
    (a + b - c + d).natAbs ≤ 4 * K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := Int.natAbs_sub_le (a - b - c) d
    have h2 := Int.natAbs_sub_le (a - b) c
    have h3 := Int.natAbs_sub_le a b
    omega
  · have h1 := Int.natAbs_sub_le (a + b + c) d
    have h2 := Int.natAbs_add_le (a + b) c
    have h3 := Int.natAbs_add_le a b
    omega
  · have h1 := Int.natAbs_add_le (a - b + c) d
    have h2 := Int.natAbs_add_le (a - b) c
    have h3 := Int.natAbs_sub_le a b
    omega
  · have h1 := Int.natAbs_add_le (a + b - c) d
    have h2 := Int.natAbs_sub_le (a + b) c
    have h3 := Int.natAbs_add_le a b
    omega

private lemma q4s2Bound_mul_le (a b : Q4S2P) (hb : q4s2Bound b ≤ 4) :
    q4s2Bound (q4s2MulP (a, b)) ≤ 64 * q4s2Bound a := by
  set M := q4s2Bound a
  have ha :
      a.1.1.1.natAbs ≤ M ∧ a.1.1.2.natAbs ≤ M ∧
      a.1.2.1.natAbs ≤ M ∧ a.1.2.2.natAbs ≤ M ∧
      a.2.1.1.natAbs ≤ M ∧ a.2.1.2.natAbs ≤ M ∧
      a.2.2.1.natAbs ≤ M ∧ a.2.2.2.natAbs ≤ M := by
    dsimp [M, q4s2Bound]
    exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ := ha
  have hbm' :
      b.1.1.1.natAbs ≤ q4s2Bound b ∧ b.1.1.2.natAbs ≤ q4s2Bound b ∧
      b.1.2.1.natAbs ≤ q4s2Bound b ∧ b.1.2.2.natAbs ≤ q4s2Bound b ∧
      b.2.1.1.natAbs ≤ q4s2Bound b ∧ b.2.1.2.natAbs ≤ q4s2Bound b ∧
      b.2.2.1.natAbs ≤ q4s2Bound b ∧ b.2.2.2.natAbs ≤ q4s2Bound b := by
    dsimp [q4s2Bound]
    exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hb1 : b.1.1.1.natAbs ≤ 4 := le_trans hbm'.1 hb
  have hb2 : b.1.1.2.natAbs ≤ 4 := le_trans hbm'.2.1 hb
  have hb3 : b.1.2.1.natAbs ≤ 4 := le_trans hbm'.2.2.1 hb
  have hb4 : b.1.2.2.natAbs ≤ 4 := le_trans hbm'.2.2.2.1 hb
  have hb5 : b.2.1.1.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.1 hb
  have hb6 : b.2.1.2.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.2.1 hb
  have hb7 : b.2.2.1.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.2.2.1 hb
  have hb8 : b.2.2.2.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.2.2.2 hb
  have hzm : ∀ x y : ZS2P,
      x.1.natAbs ≤ M → x.2.natAbs ≤ M → y.1.natAbs ≤ 4 → y.2.natAbs ≤ 4 →
      (zs2MulP (x, y)).1.natAbs ≤ 12 * M ∧ (zs2MulP (x, y)).2.natAbs ≤ 8 * M := by
    intro x y hx1 hx2 hy1 hy2
    dsimp [zs2MulP]
    constructor
    · calc (x.1 * y.1 + 2 * x.2 * y.2).natAbs
          ≤ (x.1 * y.1).natAbs + (2 * x.2 * y.2).natAbs := Int.natAbs_add_le _ _
        _ = x.1.natAbs * y.1.natAbs + 2 * x.2.natAbs * y.2.natAbs := by
            simp only [Int.natAbs_mul]; norm_num
        _ ≤ M * 4 + 2 * M * 4 := by gcongr
        _ = 12 * M := by ring
    · calc (x.1 * y.2 + x.2 * y.1).natAbs
          ≤ (x.1 * y.2).natAbs + (x.2 * y.1).natAbs := Int.natAbs_add_le _ _
        _ = x.1.natAbs * y.2.natAbs + x.2.natAbs * y.1.natAbs := by simp only [Int.natAbs_mul]
        _ ≤ M * 4 + M * 4 := by gcongr
        _ = 8 * M := by ring
  have hm1 := hzm a.1.1 b.1.1 ha1 ha2 hb1 hb2
  have hm2 := hzm a.1.2 b.1.2 ha3 ha4 hb3 hb4
  have hm3 := hzm a.2.1 b.2.1 ha5 ha6 hb5 hb6
  have hm4 := hzm a.2.2 b.2.2 ha7 ha8 hb7 hb8
  have hm5 := hzm a.1.1 b.1.2 ha1 ha2 hb3 hb4
  have hm6 := hzm a.1.2 b.1.1 ha3 ha4 hb1 hb2
  have hm7 := hzm a.2.1 b.2.2 ha5 ha6 hb7 hb8
  have hm8 := hzm a.2.2 b.2.1 ha7 ha8 hb5 hb6
  have hm9 := hzm a.1.1 b.2.1 ha1 ha2 hb5 hb6
  have hm10 := hzm a.1.2 b.2.2 ha3 ha4 hb7 hb8
  have hm11 := hzm a.2.1 b.1.1 ha5 ha6 hb1 hb2
  have hm12 := hzm a.2.2 b.1.2 ha7 ha8 hb3 hb4
  have hm13 := hzm a.1.1 b.2.2 ha1 ha2 hb7 hb8
  have hm14 := hzm a.1.2 b.2.1 ha3 ha4 hb5 hb6
  have hm15 := hzm a.2.1 b.1.2 ha5 ha6 hb3 hb4
  have hm16 := hzm a.2.2 b.1.1 ha7 ha8 hb1 hb2
  have c1 := natAbs_four_le _ _ _ _ (12 * M) hm1.1 hm2.1 hm3.1 hm4.1
  have c2 := natAbs_four_le _ _ _ _ (8 * M) hm1.2 hm2.2 hm3.2 hm4.2
  have c3 := natAbs_four_le _ _ _ _ (12 * M) hm5.1 hm6.1 hm7.1 hm8.1
  have c4 := natAbs_four_le _ _ _ _ (8 * M) hm5.2 hm6.2 hm7.2 hm8.2
  have c5 := natAbs_four_le _ _ _ _ (12 * M) hm9.1 hm10.1 hm11.1 hm12.1
  have c6 := natAbs_four_le _ _ _ _ (8 * M) hm9.2 hm10.2 hm11.2 hm12.2
  have c7 := natAbs_four_le _ _ _ _ (12 * M) hm13.1 hm14.1 hm15.1 hm16.1
  have c8 := natAbs_four_le _ _ _ _ (8 * M) hm13.2 hm14.2 hm15.2 hm16.2
  dsimp only [q4s2Bound]
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;>
  · dsimp only [q4s2MulP, zs2AddP, zs2SubP]; omega

private lemma bits_len_of_lt_pow (m k : ℕ) (h : m < 2 ^ k) : m.bits.length ≤ k := by
  simpa only [← Nat.size_eq_bits_len] using Nat.size_le.mpr h

private lemma nat_lt_two_pow_bits_len (n : ℕ) : n < 2 ^ n.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self n

private lemma bits_len_le_add_self (a b : ℕ) : (a + b).bits.length ≤ a.bits.length + b := by
  have ha : a < 2 ^ a.bits.length := nat_lt_two_pow_bits_len a
  have hb : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ a.bits.length := Nat.one_le_pow _ _ (by decide)
  have hlt : a + b < 2 ^ (a.bits.length + b) := by rw [pow_add]; nlinarith only [ha, hb, hp1]
  exact bits_len_of_lt_pow (a + b) (a.bits.length + b) hlt

private lemma q4s2Bound_entries_le (q : Q4S2P) :
    q.1.1.1.natAbs ≤ q4s2Bound q ∧ q.1.1.2.natAbs ≤ q4s2Bound q ∧
    q.1.2.1.natAbs ≤ q4s2Bound q ∧ q.1.2.2.natAbs ≤ q4s2Bound q ∧
    q.2.1.1.natAbs ≤ q4s2Bound q ∧ q.2.1.2.natAbs ≤ q4s2Bound q ∧
    q.2.2.1.natAbs ≤ q4s2Bound q ∧ q.2.2.2.natAbs ≤ q4s2Bound q := by
  dsimp only [q4s2Bound]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma enc_quats2_of_bits (q : QuatS2P) (B Bs : ℕ)
    (hb1 : q.1.1.1.1.natAbs.bits.length ≤ B) (hb2 : q.1.1.1.2.natAbs.bits.length ≤ B)
    (hb3 : q.1.1.2.1.natAbs.bits.length ≤ B) (hb4 : q.1.1.2.2.natAbs.bits.length ≤ B)
    (hb5 : q.1.2.1.1.natAbs.bits.length ≤ B) (hb6 : q.1.2.1.2.natAbs.bits.length ≤ B)
    (hb7 : q.1.2.2.1.natAbs.bits.length ≤ B) (hb8 : q.1.2.2.2.natAbs.bits.length ≤ B)
    (hs : q.2.bits.length ≤ Bs) :
    (enc q).length ≤ 60 * B + Bs + 200 := by
  have henc_zs2 : ∀ z : ZS2P, (enc z).length = 2 * (3 + z.1.natAbs.bits.length) + 1 + (3 + z.2.natAbs.bits.length) := by
    intro z; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]
  have henc_q4 : ∀ a : Q4S2P,
      (enc a).length =
        2 * (2 * (enc a.1.1).length + 1 + (enc a.1.2).length) + 1 +
          (2 * (enc a.2.1).length + 1 + (enc a.2.2).length) := by
    intro a; simp only [enc, Coding.encode, encodePair_length]
  have henc_st : (enc q).length = 2 * (enc q.1).length + 1 + q.2.bits.length := by
    simp only [enc, Coding.encode, encodePair_length]
  rw [henc_st, henc_q4, henc_zs2, henc_zs2, henc_zs2, henc_zs2]
  omega

noncomputable def seqQuatFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := QuatS2P)))
      (enc (α := QuatS2P))
      (fun x : List ℕ × QuatS2P => x.1.foldl seqQuatStep x.2) := by
  refine PolyProgram.listFold seqQuatStep_poly.program 0 (1000 * X + 1000) (fun as st pre _ he => ?_)
  have hfold : ∀ (ls : List ℕ) (s : QuatS2P),
      q4s2Bound (ls.foldl seqQuatStep s).1 ≤ 64 ^ ls.length * q4s2Bound s.1 ∧
      (ls.foldl seqQuatStep s).2 = s.2 + 2 * ls.length := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons g ls ih =>
        intro s
        simp only [List.foldl_cons, List.length_cons]
        have hstep : q4s2Bound (seqQuatStep s g).1 ≤ 64 * q4s2Bound s.1 ∧ (seqQuatStep s g).2 = s.2 + 2 := by
          exact ⟨q4s2Bound_mul_le s.1 (gateQ4S2P g) (q4s2Bound_gate g), rfl⟩
        have ih' := ih (seqQuatStep s g)
        constructor
        · calc q4s2Bound (ls.foldl seqQuatStep (seqQuatStep s g)).1
              ≤ 64 ^ ls.length * q4s2Bound (seqQuatStep s g).1 := ih'.1
            _ ≤ 64 ^ ls.length * (64 * q4s2Bound s.1) := Nat.mul_le_mul_left _ hstep.1
            _ = 64 ^ (ls.length + 1) * q4s2Bound s.1 := by rw [pow_succ']; ring
        · omega
  obtain ⟨hb1, hb2⟩ := hfold pre st
  have henc_zs2 : ∀ z : ZS2P, (enc z).length = 2 * (3 + z.1.natAbs.bits.length) + 1 + (3 + z.2.natAbs.bits.length) := by
    intro z; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]
  have henc_q4 : ∀ q : Q4S2P,
      (enc q).length =
        2 * (2 * (enc q.1.1).length + 1 + (enc q.1.2).length) + 1 +
          (2 * (enc q.2.1).length + 1 + (enc q.2.2).length) := by
    intro q; simp only [enc, Coding.encode, encodePair_length]
  have henc_st : ∀ s : QuatS2P, (enc s).length = 2 * (enc s.1).length + 1 + s.2.bits.length := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hL_pre : pre.length ≤ (enc (as, st)).length := by
    have hp : pre.length ≤ (encodeList Nat.bits pre).length := EncodedList.length_le Nat.bits pre
    have ha : (encodeList Nat.bits pre).length ≤ (encodeList Nat.bits as).length := by
      rw [he, EncodedList.append, List.length_append]; omega
    have htop : (encodeList Nat.bits as).length ≤ (enc (as, st)).length := by
      simp only [enc, Coding.encode, encodePair_length]; omega
    omega
  have hL_st : (enc st).length ≤ (enc (as, st)).length := by
    simp only [enc, Coding.encode, encodePair_length]; omega
  have hst_bound : q4s2Bound st.1 < 2 ^ (enc st).length := by
    have h0 : st.1.1.1.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.1.1.2.natAbs.bits.length ≤ (enc st).length ∧
              st.1.1.2.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.1.2.2.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.1.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.1.2.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.2.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.2.2.natAbs.bits.length ≤ (enc st).length := by
      rw [henc_st, henc_q4, henc_zs2, henc_zs2, henc_zs2, henc_zs2]; omega
    have m0 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.1.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.1)
    have m1 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.1.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.1)
    have m2 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.2.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.1)
    have m3 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.2.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.1)
    have m4 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.1.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.1)
    have m5 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.1.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.2.1)
    have m6 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.2.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.2.2.1)
    have m7 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.2.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.2.2.2)
    dsimp [q4s2Bound]; omega
  set res := pre.foldl seqQuatStep st
  have hpow64 : 64 ^ pre.length * q4s2Bound st.1 < 2 ^ (6 * pre.length + (enc st).length) := by
    calc 64 ^ pre.length * q4s2Bound st.1
        = (2 ^ 6) ^ pre.length * q4s2Bound st.1 := by norm_num
      _ = 2 ^ (6 * pre.length) * q4s2Bound st.1 := by rw [← pow_mul]
      _ < 2 ^ (6 * pre.length) * 2 ^ (enc st).length := Nat.mul_lt_mul_of_pos_left hst_bound (by positivity)
      _ = 2 ^ (6 * pre.length + (enc st).length) := (pow_add 2 _ _).symm
  have hres_lt : q4s2Bound res.1 < 2 ^ (6 * pre.length + (enc st).length) := lt_of_le_of_lt hb1 hpow64
  have hcomp_bits : ∀ x : ℤ, x.natAbs ≤ q4s2Bound res.1 →
      x.natAbs.bits.length ≤ 6 * pre.length + (enc st).length := fun x hx =>
    bits_len_of_lt_pow x.natAbs _ (lt_of_le_of_lt hx hres_lt)
  have hEs := q4s2Bound_entries_le res.1
  have hs_bits : res.2.bits.length ≤ st.2.bits.length + 2 * pre.length := by
    rw [show res.2 = st.2 + 2 * pre.length from hb2]
    exact bits_len_le_add_self st.2 (2 * pre.length)
  have hst2_le : st.2.bits.length ≤ (enc st).length := by rw [henc_st]; omega
  have hres_enc := enc_quats2_of_bits res (6 * pre.length + (enc st).length) (st.2.bits.length + 2 * pre.length)
    (hcomp_bits _ hEs.1) (hcomp_bits _ hEs.2.1) (hcomp_bits _ hEs.2.2.1) (hcomp_bits _ hEs.2.2.2.1)
    (hcomp_bits _ hEs.2.2.2.2.1) (hcomp_bits _ hEs.2.2.2.2.2.1)
    (hcomp_bits _ hEs.2.2.2.2.2.2.1) (hcomp_bits _ hEs.2.2.2.2.2.2.2) hs_bits
  change (enc res).length ≤ (1000 * X + 1000).eval (enc (as, st)).length
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem seqQuatFold_poly :
    Poly (fun x : List ℕ × QuatS2P => x.1.foldl seqQuatStep x.2) :=
  ⟨seqQuatFoldProg⟩

@[fun_prop] theorem seqQuatFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → QuatS2P} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl seqQuatStep (init x)) :=
  Poly.comp seqQuatFold_poly (Poly.pair hxs hinit)

def seqQuatS2P (ws : List ℕ) : QuatS2P :=
  ws.foldl seqQuatStep quatS2OneP

@[fun_prop] theorem seqQuatS2P_poly : Poly seqQuatS2P := by
  unfold seqQuatS2P; fun_prop
@[fun_prop] theorem seqQuatS2P_poly_comp {α : Type} [Coding α] {ws : α → List ℕ} (hws : Poly ws) :
    Poly (fun x => seqQuatS2P (ws x)) := Poly.comp seqQuatS2P_poly hws

def gateInvN (g : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then 0 else if g = 2 then 3 else if g = 3 then 2 else if g = 4 then 5 else 4

@[fun_prop] theorem gateInvN_poly : Poly gateInvN := by unfold gateInvN; fun_prop

def invSeqP (ws : List ℕ) : List ℕ :=
  ws.reverse.map gateInvN

@[fun_prop] theorem invSeqP_poly : Poly invSeqP := by
  unfold invSeqP; fun_prop

noncomputable def gcCoreP (x : ℕ × (ℤ × (ℤ × ℤ))) : QuatZP × QuatZP :=
  GL2QFT_SK_Sec2.gcCoreFn x

@[fun_prop] theorem gcCoreP_poly : Poly gcCoreP := GL2QFT_SK_Sec2.gcCoreFn_spec.1

def gcCoreCap (B0 : ℕ) (x : List Bool × (ℕ × (QuatZP × List ℕ))) : QuatZP × QuatZP :=
  let capList := x.1; let j := x.2.1; let q := x.2.2.1; let uPrev := x.2.2.2
  let uS2 := seqQuatS2P uPrev
  let delta := quatZMulS2InvCap (capList, (q, uS2))
  let Mj := B0 * (pow2Cap capList j + 1)
  let Pj := pow2Cap capList Mj
  let iq1 := floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.1.2), delta.2)
  let iq2 := floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.1), delta.2)
  let iq3 := floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.2), delta.2)
  gcCoreP (Pj, (iq1, (iq2, iq3)))

@[fun_prop] theorem gcCoreCap_poly (B0 : ℕ) : Poly (gcCoreCap B0) := by
  unfold gcCoreCap; fun_prop

@[fun_prop] theorem gcCoreCap_poly_comp {α : Type} [Coding α] (B0 : ℕ)
    {cs : α → List Bool} {j : α → ℕ} {q : α → QuatZP} {u : α → List ℕ}
    (hcs : Poly cs) (hj : Poly j) (hq : Poly q) (hu : Poly u) :
    Poly (fun x => gcCoreCap B0 (cs x, (j x, (q x, u x)))) :=
  Poly.comp (gcCoreCap_poly B0) (Poly.pair hcs (Poly.pair hj (Poly.pair hq hu)))

def basicPredQP (pow2S0 : ℕ) (x : (List Bool × QuatZP) × (List ℕ × QuatS2P)) : Bool :=
  let capList := x.1.1; let q := x.1.2; let e := x.2
  let p2 : ℤ := (pow2Cap capList e.2.2 : ℤ)
  let d1 := zs2SubP ((p2 * q.1.1.1, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.1.1))
  let d2 := zs2SubP ((p2 * q.1.1.2, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.1.2))
  let d3 := zs2SubP ((p2 * q.1.2.1, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.2.1))
  let d4 := zs2SubP ((p2 * q.1.2.2, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.2.2))
  let sumSq := zs2AddP (zs2AddP (zs2MulP (d1, d1), zs2MulP (d2, d2)),
                       zs2AddP (zs2MulP (d3, d3), zs2MulP (d4, d4)))
  let lhs := zs2ScaleP ((pow2S0 : ℤ), sumSq)
  let den := (q.2 : ℤ) * p2
  ltZS2P (lhs, (den * den, 0))

@[fun_prop] theorem basicPredQP_poly (pow2S0 : ℕ) : Poly (basicPredQP pow2S0) := by
  unfold basicPredQP; fun_prop

def basicQP (pow2S0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (x : List Bool × QuatZP) : List ℕ :=
  ((qNetP.filter (fun e => basicPredQP pow2S0 (x, e))).head?.getD default).1

@[fun_prop] theorem basicQP_poly (pow2S0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (basicQP pow2S0 qNetP) := by
  unfold basicQP
  have hf : Poly (fun x : List Bool × QuatZP => qNetP.filter (fun e => basicPredQP pow2S0 (x, e))) :=
    Poly.list_filter (basicPredQP_poly pow2S0) (Automatic.Poly.const (α := List Bool × QuatZP) qNetP)
  exact Automatic.Poly.comp Poly.fst (Automatic.Poly.comp (list_headD (α := List ℕ × QuatS2P)) hf)

@[fun_prop] theorem basicQP_poly_comp {α : Type} [Coding α] (pow2S0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {cs : α → List Bool} {q : α → QuatZP}
    (hcs : Poly cs) (hq : Poly q) : Poly (fun x => basicQP pow2S0 qNetP (cs x, q x)) :=
  Poly.comp (basicQP_poly pow2S0 qNetP) (Poly.pair hcs hq)

/-! ### SK Stack Machine via PolyProgram.listFold -/

abbrev SKTask := ℕ × (ℕ × QuatZP)
abbrev SKState := List Bool × (List SKTask × List (List ℕ))

def quatZBitsOk (x : ℕ × QuatZP) : Bool :=
  let lim := x.1; let q := x.2
  decide (q.1.1.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.1.2.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.2.natAbs.bits.length ≤ lim) &&
  decide (q.2.bits.length ≤ lim)

@[fun_prop] theorem quatZBitsOk_poly : Poly quatZBitsOk := by unfold quatZBitsOk; fun_prop

def taskOk (x : (ℕ × ℕ) × SKTask) : Bool :=
  decide (x.2.1 ≤ 2) && decide (x.2.2.1 ≤ x.1.1) && quatZBitsOk (x.1.2, x.2.2.2)

@[fun_prop] theorem taskOk_poly : Poly taskOk := by
  unfold taskOk
  have h1 : Poly (fun x : (ℕ × ℕ) × SKTask => decide (x.2.1 ≤ 2)) := by fun_prop
  have h2 : Poly (fun x : (ℕ × ℕ) × SKTask => decide (x.2.2.1 ≤ x.1.1)) := by fun_prop
  have h3 : Poly (fun x : (ℕ × ℕ) × SKTask => quatZBitsOk (x.1.2, x.2.2.2)) :=
    Poly.comp quatZBitsOk_poly (by fun_prop)
  exact bool_and_comp (bool_and_comp h1 h2) h3

def valItemOk (x : ℕ × List ℕ) : Bool :=
  decide (x.2.length ≤ x.1) && (x.2.filter (fun g => !(decide (g < 6)))).isEmpty

@[fun_prop] theorem valItemOk_poly : Poly valItemOk := by
  unfold valItemOk
  have h1 : Poly (fun x : ℕ × List ℕ => decide (x.2.length ≤ x.1)) := by fun_prop
  have hp : Poly (fun p : (ℕ × List ℕ) × ℕ => !(decide (p.2 < 6))) := by fun_prop
  have hf : Poly (fun x : ℕ × List ℕ => x.2.filter (fun g => !(decide (g < 6)))) :=
    Poly.list_filter hp Poly.snd
  exact bool_and_comp h1 (list_isEmpty_comp hf)

def workOk (x : (ℕ × ℕ) × List SKTask) : Bool :=
  decide (x.2.length ≤ x.1.1) && (x.2.filter (fun t => !(taskOk (x.1, t)))).isEmpty

@[fun_prop] theorem workOk_poly : Poly workOk := by
  unfold workOk
  have h1 : Poly (fun x : (ℕ × ℕ) × List SKTask => decide (x.2.length ≤ x.1.1)) := by fun_prop
  have hp : Poly (fun p : ((ℕ × ℕ) × List SKTask) × SKTask => !(taskOk (p.1.1, p.2))) :=
    bool_not_comp (Poly.comp taskOk_poly (Poly.pair (Poly.comp Poly.fst Poly.fst) Poly.snd))
  have hf : Poly (fun x : (ℕ × ℕ) × List SKTask => x.2.filter (fun t => !(taskOk (x.1, t)))) :=
    Poly.list_filter hp Poly.snd
  exact bool_and_comp h1 (list_isEmpty_comp hf)

def valsOk (x : ℕ × List (List ℕ)) : Bool :=
  decide (x.2.length ≤ x.1) && (x.2.filter (fun w => !(valItemOk (x.1, w)))).isEmpty

@[fun_prop] theorem valsOk_poly : Poly valsOk := by
  unfold valsOk
  have h1 : Poly (fun x : ℕ × List (List ℕ) => decide (x.2.length ≤ x.1)) := by fun_prop
  have hp : Poly (fun p : (ℕ × List (List ℕ)) × List ℕ => !(valItemOk (p.1.1, p.2))) :=
    bool_not_comp (Poly.comp valItemOk_poly (Poly.pair (Poly.comp Poly.fst Poly.fst) Poly.snd))
  have hf : Poly (fun x : ℕ × List (List ℕ) => x.2.filter (fun w => !(valItemOk (x.1, w)))) :=
    Poly.list_filter hp Poly.snd
  exact bool_and_comp h1 (list_isEmpty_comp hf)

def stateOk (st : SKState) : Bool :=
  let cap := st.1.length
  let lim := 10 * cap + 1000
  workOk ((cap, lim), st.2.1) && valsOk (cap, st.2.2)

@[fun_prop] theorem stateOk_poly : Poly stateOk := by
  unfold stateOk
  have hc : Poly (fun st : SKState => st.1.length) := by fun_prop
  have hl : Poly (fun st : SKState => 10 * st.1.length + 1000) := by fun_prop
  have hw : Poly (fun st : SKState => workOk ((st.1.length, 10 * st.1.length + 1000), st.2.1)) :=
    Poly.comp workOk_poly (Poly.pair (Poly.pair hc hl) (by fun_prop))
  have hv : Poly (fun st : SKState => valsOk (st.1.length, st.2.2)) :=
    Poly.comp valsOk_poly (Poly.pair hc (by fun_prop))
  exact bool_and_comp hw hv

def skRawStep (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (st : SKState) : SKState :=
  let top := st.2.1.head?.getD default
  let rest := st.2.1.tail
  let tag := top.1
  let j := top.2.1
  let q := top.2.2
  if tag = 0 then
    if j = 0 then (st.1, (rest, basicQP pow2S0 qNetP (st.1, q) :: st.2.2))
    else let j' := j - 1; (st.1, ((0, (j', q)) :: (1, (j', q)) :: rest, st.2.2))
  else if tag = 1 then
    let uPrev := st.2.2.head?.getD []
    let vw := gcCoreCap B0 (st.1, (j, (q, uPrev)))
    (st.1, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, st.2.2))
  else
    let wSeq := st.2.2.head?.getD []
    let t1 := st.2.2.tail
    let vSeq := t1.head?.getD []
    let t2 := t1.tail
    let uPrev := t2.head?.getD []
    let t3 := t2.tail
    let comb := vSeq ++ wSeq ++ invSeqP vSeq ++ invSeqP wSeq ++ uPrev
    (st.1, (rest, comb :: t3))

@[fun_prop] theorem skRawStep_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (skRawStep pow2S0 B0 qNetP) := by
  unfold skRawStep; fun_prop

def skStep (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (st : SKState) (_ : Bool) : SKState :=
  if stateOk st then
    if st.2.1.isEmpty then st
    else
      let nxt := skRawStep pow2S0 B0 qNetP st
      if stateOk nxt then nxt else (st.1, ([], st.2.2))
  else st

@[fun_prop] theorem skStep_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (fun x : SKState × Bool => skStep pow2S0 B0 qNetP x.1 x.2) := by
  unfold skStep
  have h1 : Poly (fun x : SKState × Bool => stateOk x.1) := Poly.comp stateOk_poly Poly.fst
  have h2 : Poly (fun x : SKState × Bool => x.1.2.1.isEmpty) := by fun_prop
  have h3 : Poly (fun x : SKState × Bool => skRawStep pow2S0 B0 qNetP x.1) :=
    Poly.comp (skRawStep_poly pow2S0 B0 qNetP) Poly.fst
  have h4 : Poly (fun x : SKState × Bool => stateOk (skRawStep pow2S0 B0 qNetP x.1)) :=
    Poly.comp stateOk_poly h3
  have h5 : Poly (fun x : SKState × Bool => (x.1.1, (([] : List SKTask), x.1.2.2))) := by fun_prop
  exact Poly.ite h1 (Poly.ite h2 Poly.fst (Poly.ite h4 h3 h5)) Poly.fst

private lemma skRawStep_fst (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (st : SKState) :
    (skRawStep pow2S0 B0 qNetP st).1 = st.1 := by
  dsimp only [skRawStep]; split_ifs <;> rfl

noncomputable def skFoldProg (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := SKState)))
      (enc (α := SKState))
      (fun x : List Bool × SKState => x.1.foldl (skStep pow2S0 B0 qNetP) x.2) := by
  refine PolyProgram.listFold (skStep_poly pow2S0 B0 qNetP).program false
    (20000 * X ^ 2 + 2000000 * X + 20000) (fun as st pre _ _ => ?_)
  have henc_q4z : ∀ q : QuatZP,
      (enc q).length =
        2 * (2 * (2 * (3 + q.1.1.1.natAbs.bits.length) + 1 + (3 + q.1.1.2.natAbs.bits.length)) + 1 +
          (2 * (3 + q.1.2.1.natAbs.bits.length) + 1 + (3 + q.1.2.2.natAbs.bits.length))) + 1 +
            q.2.bits.length := by
    intro q; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]
  have henc_task : ∀ t : SKTask,
      (enc t).length = 2 * t.1.bits.length + 1 + (2 * t.2.1.bits.length + 1 + (enc t.2.2).length) := by
    intro t; simp only [enc, Coding.encode, encodePair_length]
  have henc_state : ∀ s : SKState,
      (enc s).length =
        2 * (encodeList encodeBool s.1).length + 1 +
          (2 * (encodeList enc s.2.1).length + 1 + (encodeList enc s.2.2).length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  by_cases hinit : stateOk st = true
  · have hstep_ok : ∀ s : SKState, ∀ b : Bool, stateOk s = true →
        stateOk (skStep pow2S0 B0 qNetP s b) = true ∧ (skStep pow2S0 B0 qNetP s b).1 = s.1 := by
      intro s b hs
      dsimp only [skStep]
      rw [if_pos hs]
      split_ifs with he hn
      · exact ⟨hs, rfl⟩
      · exact ⟨hn, skRawStep_fst _ _ _ s⟩
      · have hnil : stateOk (s.1, ([], s.2.2)) = true := by
          dsimp only [stateOk] at hs ⊢
          rw [Bool.and_eq_true] at hs ⊢
          refine ⟨?_, hs.2⟩
          dsimp only [workOk]
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (Nat.zero_le _), rfl⟩
        exact ⟨hnil, rfl⟩
    have hfold_ok : ∀ (ls : List Bool) (s : SKState), stateOk s = true →
        stateOk (ls.foldl (skStep pow2S0 B0 qNetP) s) = true ∧ (ls.foldl (skStep pow2S0 B0 qNetP) s).1 = s.1 := by
      intro ls
      induction ls with
      | nil => intro s hs; exact ⟨hs, rfl⟩
      | cons b ls ih =>
          intro s hs
          obtain ⟨h1, h2⟩ := hstep_ok s b hs
          obtain ⟨h3, h4⟩ := ih _ h1
          exact ⟨h3, h4.trans h2⟩
    obtain ⟨hres_ok, hres_c⟩ := hfold_ok pre st hinit
    set res := pre.foldl (skStep pow2S0 B0 qNetP) st
    set L := (enc (as, st)).length
    set cap := st.1.length
    have hcap_le_L : cap ≤ L := by
      have h1 : st.1.length ≤ (encodeList encodeBool st.1).length := EncodedList.length_le encodeBool st.1
      have h2 : (encodeList encodeBool st.1).length ≤ (enc st).length := by
        rw [henc_state]; omega
      have h3 : (enc st).length ≤ L := by
        simp only [L, enc, Coding.encode, encodePair_length]; omega
      omega
    have henc1_le : (encodeList encodeBool res.1).length ≤ L := by
      have : res.1 = st.1 := hres_c
      rw [this]
      have h2 : (encodeList encodeBool st.1).length ≤ (enc st).length := by
        rw [henc_state]; omega
      have h3 : (enc st).length ≤ L := by
        simp only [L, enc, Coding.encode, encodePair_length]; omega
      omega
    dsimp only [stateOk] at hres_ok
    rw [hres_c] at hres_ok
    rw [Bool.and_eq_true] at hres_ok
    have hw_ok := hres_ok.1
    have hv_ok := hres_ok.2
    dsimp only [workOk] at hw_ok
    rw [Bool.and_eq_true] at hw_ok
    have hw_len : res.2.1.length ≤ cap := decide_eq_true_iff.mp hw_ok.1
    have hw_mem : ∀ t ∈ res.2.1, taskOk ((cap, 10 * cap + 1000), t) = true := by
      intro t ht
      have hfil : (res.2.1.filter (fun u => !(taskOk ((cap, 10 * cap + 1000), u)))).isEmpty = true := hw_ok.2
      by_contra hnot
      have htrue : (!(taskOk ((cap, 10 * cap + 1000), t))) = true := by
        rw [Bool.eq_false_iff.mpr hnot]; rfl
      have hmem : t ∈ res.2.1.filter (fun u => !(taskOk ((cap, 10 * cap + 1000), u))) :=
        List.mem_filter.mpr ⟨ht, htrue⟩
      rw [List.isEmpty_iff] at hfil
      rw [hfil] at hmem
      simp at hmem
    have htask_bnd : ∀ t ∈ res.2.1, (enc t).length ≤ 300 * cap + 30000 := by
      intro t ht
      have htok := hw_mem t ht
      dsimp only [taskOk, quatZBitsOk] at htok
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true] at htok
      have ht1 : t.1 ≤ 2 := decide_eq_true_iff.mp htok.1.1
      have ht2 : t.2.1 ≤ cap := decide_eq_true_iff.mp htok.1.2
      have hb1 : t.2.2.1.1.1.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.1.1.1
      have hb2 : t.2.2.1.1.2.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.1.1.2
      have hb3 : t.2.2.1.2.1.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.1.2
      have hb4 : t.2.2.1.2.2.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.2
      have hb5 : t.2.2.2.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.2
      have hbl1 : t.1.bits.length ≤ 2 := bits_len_of_lt_pow t.1 2 (by omega)
      have hbl2 : t.2.1.bits.length ≤ cap := bits_len_of_lt_pow t.2.1 cap (lt_of_le_of_lt ht2 Nat.lt_two_pow_self)
      rw [henc_task, henc_q4z]
      omega
    have hw_enc_le : (encodeList enc res.2.1).length ≤ cap * (2 * (300 * cap + 30000) + 1) := by
      have h1 := EncodedList.length_bound enc res.2.1 (300 * cap + 30000) htask_bnd
      exact h1.trans (Nat.mul_le_mul_right _ hw_len)
    dsimp only [valsOk] at hv_ok
    rw [Bool.and_eq_true] at hv_ok
    have hv_len : res.2.2.length ≤ cap := decide_eq_true_iff.mp hv_ok.1
    have hv_mem : ∀ w ∈ res.2.2, valItemOk (cap, w) = true := by
      intro w hw
      have hfil : (res.2.2.filter (fun u => !(valItemOk (cap, u)))).isEmpty = true := hv_ok.2
      by_contra hnot
      have htrue : (!(valItemOk (cap, w))) = true := by
        rw [Bool.eq_false_iff.mpr hnot]; rfl
      have hmem : w ∈ res.2.2.filter (fun u => !(valItemOk (cap, u))) := List.mem_filter.mpr ⟨hw, htrue⟩
      rw [List.isEmpty_iff] at hfil
      rw [hfil] at hmem
      simp at hmem
    have hval_bnd : ∀ w ∈ res.2.2, (enc w).length ≤ 7 * cap := by
      intro w hw
      have hvok := hv_mem w hw
      dsimp only [valItemOk] at hvok
      rw [Bool.and_eq_true] at hvok
      have hwlen : w.length ≤ cap := decide_eq_true_iff.mp hvok.1
      have hg_bnd : ∀ g ∈ w, (enc g).length ≤ 3 := by
        intro g hg
        have hfil : (w.filter (fun u => !(decide (u < 6)))).isEmpty = true := hvok.2
        have hlt6 : g < 6 := by
          by_contra hnot
          have htrue : (!(decide (g < 6))) = true := by
            simp [hnot]
          have hmem : g ∈ w.filter (fun u => !(decide (u < 6))) := List.mem_filter.mpr ⟨hg, htrue⟩
          rw [List.isEmpty_iff] at hfil
          rw [hfil] at hmem
          simp at hmem
        exact bits_len_of_lt_pow g 3 (by omega)
      have hwb := EncodedList.length_bound Nat.bits w 3 hg_bnd
      have h7 : w.length * (2 * 3 + 1) ≤ 7 * cap := by omega
      exact hwb.trans h7
    have hv_enc_le : (encodeList enc res.2.2).length ≤ cap * (2 * (7 * cap) + 1) := by
      have h1 := EncodedList.length_bound enc res.2.2 (7 * cap) hval_bnd
      exact h1.trans (Nat.mul_le_mul_right _ hv_len)
    change (enc res).length ≤ (20000 * X ^ 2 + 2000000 * X + 20000).eval L
    rw [henc_state]
    simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
    nlinarith [hcap_le_L, henc1_le, hw_enc_le, hv_enc_le]
  · have hfix : ∀ ls : List Bool, ls.foldl (skStep pow2S0 B0 qNetP) st = st := by
      intro ls
      induction ls with
      | nil => rfl
      | cons b ls ih =>
          simp only [List.foldl_cons]
          have hs : skStep pow2S0 B0 qNetP st b = st := by simp [skStep, hinit]
          rw [hs, ih]
    rw [hfix pre]
    change (enc st).length ≤ (20000 * X ^ 2 + 2000000 * X + 20000).eval (enc (as, st)).length
    have hL : (enc st).length ≤ (enc (as, st)).length := by
      simp only [enc, Coding.encode, encodePair_length]; omega
    simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
    omega

@[fun_prop] theorem skFold_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (fun x : List Bool × SKState => x.1.foldl (skStep pow2S0 B0 qNetP) x.2) :=
  ⟨skFoldProg pow2S0 B0 qNetP⟩

@[fun_prop] theorem skFold_poly_comp {α : Type} [Coding α] (pow2S0 B0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {xs : α → List Bool} {init : α → SKState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (skStep pow2S0 B0 qNetP) (init x)) :=
  Poly.comp (skFold_poly pow2S0 B0 qNetP) (Poly.pair hxs hinit)

def skCompileOne (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P))
    (capList : List Bool) (n : ℕ) (q : QuatZP) : List ℕ :=
  (capList.foldl (skStep pow2S0 B0 qNetP) (capList, ([(0, (n, q))], []))).2.2.head?.getD []

@[fun_prop] theorem skCompileOne_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (fun x : List Bool × (ℕ × QuatZP) => skCompileOne pow2S0 B0 qNetP x.1 x.2.1 x.2.2) := by
  unfold skCompileOne; fun_prop

@[fun_prop] theorem skCompileOne_poly_comp {α : Type} [Coding α] (pow2S0 B0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {cs : α → List Bool} {n : α → ℕ} {q : α → QuatZP}
    (hcs : Poly cs) (hn : Poly n) (hq : Poly q) :
    Poly (fun x => skCompileOne pow2S0 B0 qNetP (cs x) (n x) (q x)) :=
  Poly.comp (skCompileOne_poly pow2S0 B0 qNetP) (Poly.pair hcs (Poly.pair hn hq))

/-! ### Circuit Encoding & Complete SK Poly Compiler (f3Fun) -/

def gateWordTags (g : ℕ) : List ℕ :=
  if g = 0 then [1, 3, 1]
  else if g = 1 then [1, 1, 1, 3, 1, 1, 1]
  else if g = 2 then [1, 1, 1, 3, 1, 3]
  else if g = 3 then [1, 3, 1, 1, 1, 3]
  else if g = 4 then [0, 2, 2, 2, 2, 2, 2, 2, 0, 2]
  else [2, 2, 2, 2, 2, 2, 2, 0, 2, 0]

@[fun_prop] theorem gateWordTags_poly : Poly gateWordTags := by unfold gateWordTags; fun_prop

def tagWireEnc (w : ℕ) (t : ℕ) : List Bool :=
  (if t = 0 then [false] else if t = 1 then [true, false] else if t = 2 then [true, true, false]
    else [true, true, true, false]) ++
  (if w = 0 then [false] else [true, false])

@[fun_prop] theorem tagWireEnc_poly : Poly (fun x : ℕ × ℕ => tagWireEnc x.1 x.2) := by
  unfold tagWireEnc; fun_prop

@[fun_prop] theorem tagWireEnc_0_poly : Poly (fun t : ℕ => tagWireEnc 0 t) := by
  change Poly (fun t : ℕ => (fun x : ℕ × ℕ => tagWireEnc x.1 x.2) (0, t))
  exact Poly.comp tagWireEnc_poly (Poly.pair (Automatic.Poly.const 0) Poly.identity)

@[fun_prop] theorem tagWireEnc_1_poly : Poly (fun t : ℕ => tagWireEnc 1 t) := by
  change Poly (fun t : ℕ => (fun x : ℕ × ℕ => tagWireEnc x.1 x.2) (1, t))
  exact Poly.comp tagWireEnc_poly (Poly.pair (Automatic.Poly.const 1) Poly.identity)

def circEncode (ws0 ws1 : List ℕ) : List Bool :=
  let tags0 := ws0.reverse.flatMap (fun g => gateWordTags g)
  let tags1 := ws1.reverse.flatMap (fun g => gateWordTags g)
  let enc0 := tags0.flatMap (fun t => tagWireEnc 0 t)
  let enc1 := tags1.flatMap (fun t => tagWireEnc 1 t)
  let lenU := tags0.map (fun _ => true) ++ tags1.map (fun _ => true) ++ [false]
  [true, true, false] ++ lenU ++ enc0 ++ enc1

@[fun_prop] theorem circEncode_poly : Poly (fun x : List ℕ × List ℕ => circEncode x.1 x.2) := by
  unfold circEncode
  have h1 : Poly (fun x : List ℕ × List ℕ => x.1.reverse.flatMap (fun g => gateWordTags g)) :=
    Poly.list_flatMap (Poly.comp gateWordTags_poly Poly.snd) (list_reverse_comp Poly.fst)
  have h2 : Poly (fun x : List ℕ × List ℕ => x.2.reverse.flatMap (fun g => gateWordTags g)) :=
    Poly.list_flatMap (Poly.comp gateWordTags_poly Poly.snd) (list_reverse_comp Poly.snd)
  have he0 : Poly (fun x : List ℕ × List ℕ => (x.1.reverse.flatMap gateWordTags).flatMap (fun t => tagWireEnc 0 t)) :=
    Poly.list_flatMap (Poly.comp tagWireEnc_0_poly Poly.snd) h1
  have he1 : Poly (fun x : List ℕ × List ℕ => (x.2.reverse.flatMap gateWordTags).flatMap (fun t => tagWireEnc 1 t)) :=
    Poly.list_flatMap (Poly.comp tagWireEnc_1_poly Poly.snd) h2
  have hm0 : Poly (fun x : List ℕ × List ℕ => (x.1.reverse.flatMap gateWordTags).map (fun _ => true)) :=
    Poly.list_map (Automatic.Poly.const true) h1
  have hm1 : Poly (fun x : List ℕ × List ℕ => (x.2.reverse.flatMap gateWordTags).map (fun _ => true)) :=
    Poly.list_map (Automatic.Poly.const true) h2
  have hlen : Poly (fun x : List ℕ × List ℕ =>
      (x.1.reverse.flatMap gateWordTags).map (fun _ => true) ++
      (x.2.reverse.flatMap gateWordTags).map (fun _ => true) ++ [false]) :=
    list_append_comp (list_append_comp hm0 hm1) (Automatic.Poly.const [false])
  exact list_append_comp (list_append_comp (list_append_comp (Automatic.Poly.const [true, true, false]) hlen) he0) he1

def makeCap1 (C0 l0 : ℕ) (s : List Bool) : List Bool :=
  s ++ List.replicate (C0 + l0 + 20) true

@[fun_prop] theorem makeCap1_poly (C0 l0 : ℕ) : Poly (makeCap1 C0 l0) := by
  unfold makeCap1
  exact list_append_comp Poly.identity
    (Automatic.Poly.const (α := List Bool) (List.replicate (C0 + l0 + 20) true))

private def makeCapSq (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  (f s).flatMap (fun _ => f s)

private lemma makeCapSq_poly {f : List Bool → List Bool} (hf : Poly f) : Poly (makeCapSq f) := by
  unfold makeCapSq
  exact Poly.list_flatMap (Automatic.Poly.comp (f := f) hf (Poly.fst (α := List Bool) (β := Bool))) hf

private def repMulList (k : ℕ) (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  (List.replicate k true).flatMap (fun _ => f s)

private lemma repMulList_poly (k : ℕ) {f : List Bool → List Bool} (hf : Poly f) :
    Poly (repMulList k f) := by
  unfold repMulList
  exact Poly.list_flatMap (Automatic.Poly.comp (f := f) hf (Poly.fst (α := List Bool) (β := Bool)))
    (Automatic.Poly.const (α := List Bool) (List.replicate k true))

def makeCap4 (B0 C0 l0 : ℕ) (s : List Bool) : List Bool :=
  repMulList (20 * B0 + 20 * l0 + 1000) (makeCapSq (makeCapSq (makeCap1 C0 l0))) s

@[fun_prop] theorem makeCap4_poly (B0 C0 l0 : ℕ) : Poly (makeCap4 B0 C0 l0) := by
  unfold makeCap4
  exact repMulList_poly _ (makeCapSq_poly (makeCapSq_poly (makeCap1_poly C0 l0)))


end GL2QFT_SK_Sec3

namespace GL2QFT_SK_Sec4

open GL2QFT_SK_Sec1 GL2QFT_SK_Sec2 GL2QFT_SK_Sec3

/-! ### 4.1 Bitlength Bounds, Approximation Recovery, Capacity & n_of_k -/

def pow2S0 : ℕ := 2 ^ (2 * S₀ + 2)

def qNetP : List (List ℕ × QuatS2P) := qNet.map (fun e => (e.1.map Fin.val, e.2))

def toFin6 (g : ℕ) : Fin 6 := ⟨g % 6, Nat.mod_lt g (by decide)⟩

def toSUList (ws : List ℕ) : List (SU 2) := ws.map (fun g => gateSU (toFin6 g))

lemma toFin6_val {g : ℕ} (hg : g < 6) : (toFin6 g).val = g := Nat.mod_eq_of_lt hg

lemma toFin6_eq {g : ℕ} (hg : g < 6) : toFin6 g = ⟨g, hg⟩ := Fin.ext (toFin6_val hg)

lemma bits_len_le_of_lt (m K : ℕ) (h : m < 2 ^ K) : m.bits.length ≤ K := by
  have : m.size ≤ K := Nat.size_le.mpr h
  rw [← Nat.size_eq_bits_len] at this
  exact this

lemma lt_two_pow_bits_len (m : ℕ) : m < 2 ^ m.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self m

lemma bits_len_ge_of_pow_lt (m K : ℕ) (h : 2 ^ K < m) : K + 1 ≤ m.bits.length := by
  by_contra hlt
  have h1 : m.bits.length ≤ K := by omega
  have h2 : m < 2 ^ m.bits.length := lt_two_pow_bits_len m
  have h3 : 2 ^ m.bits.length ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h1
  omega

lemma encBin_length_eq (m : ℕ) : (LocalHamiltonian.encBin m).length = 2 * m.bits.length + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp [ih]; omega
  simp [LocalHamiltonian.encBin, hfm]

lemma encSignedNat_length_eq (z : ℤ) :
    (encSignedNat z).length = 2 * z.natAbs.bits.length + 3 := by
  unfold encSignedNat
  have hb : (if z < 0 then [true] else [false]).length = 1 := by split_ifs <;> rfl
  rw [List.length_append, hb, encBin_length_eq]
  omega

lemma nOfM_eq_n_of_k (cap : List Bool) (k : ℕ) (hcap : 2 * (k + 8 + C₀) ≤ cap.length) :
    nOfM cap (k + 8 + C₀) = n_of_k (k + 4) := by
  set M := k + 8 + C₀
  have hbridge : ∀ (L : List Bool) (st : ℕ × ℕ × ℕ),
      (L.foldl nStepFull (M, st)).2 = L.foldl (nStep M) st ∧
      (L.foldl nStepFull (M, st)).1 = M := by
    intro L
    induction L with
    | nil => intro st; exact ⟨rfl, rfl⟩
    | cons b L ih =>
        intro st
        simp only [List.foldl_cons]
        have hstep : nStepFull (M, st) b = (M, nStep M st b) := by
          dsimp [nStepFull, nStep]
          split_ifs <;> rfl
        rw [hstep]
        exact ih (nStep M st b)
  have hrep : ∀ (L1 L2 : List Bool) (st : ℕ × ℕ × ℕ), L1.length = L2.length →
      L1.foldl (nStep M) st = L2.foldl (nStep M) st := by
    intro L1
    induction L1 with
    | nil =>
        intro L2 st hlen
        cases L2 with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons b1 L1 ih =>
        intro L2 st hlen
        cases L2 with
        | nil => simp at hlen
        | cons b2 L2 =>
            simp only [List.foldl_cons]
            have hstep : nStep M st b1 = nStep M st b2 := rfl
            rw [hstep]
            exact ih L2 (nStep M st b2) (by simp at hlen; omega)
  dsimp [nOfM, n_of_k]
  have h1 := (hbridge (cap.take (2 * M)) (0, (1, 1))).1
  have hlen : (cap.take (2 * M)).length = (List.replicate (2 * M) true).length := by
    rw [List.length_take_of_le hcap, List.length_replicate]
  have h2 := hrep (cap.take (2 * M)) (List.replicate (2 * M) true) (0, (1, 1)) hlen
  have hMeq : k + 4 + 4 + C₀ = M := by omega
  rw [show k + 4 + 4 + C₀ = M by omega]
  exact congrArg Prod.fst (h1.trans h2)

/-! ### 4.2 Poly-vs-Math Equivalence and Stack Machine Simulation -/

lemma floorZS2DivP_eq (x : ZS2) (q : ℕ) : floorZS2DivP (x, q) = floorZS2Div x q := by
  dsimp [floorZS2DivP, floorZS2Div]
  rw [sqrtNat_eq]
  rfl

lemma quatZMulS2InvCap_eq (cap : List Bool) (a : QuatZ) (b : QuatS2) (hb : b.2 ≤ cap.length) :
    quatZMulS2InvCap (cap, (a, b)) = quatZMulS2Inv a b := by
  dsimp [quatZMulS2InvCap, quatZMulS2Inv]
  rw [pow2Cap_eq hb]
  rfl

lemma gateQ4S2P_eq {g : ℕ} (hg : g < 6) : gateQ4S2P g = gateQ4S2 ⟨g, hg⟩ := by
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma seqQuatS2P_eq (ws : List ℕ) (hws : ∀ g ∈ ws, g < 6) :
    seqQuatS2P ws = seqQuatS2 (ws.map toFin6) := by
  have hfold : ∀ (ls : List ℕ) (hls : ∀ g ∈ ls, g < 6) (acc : QuatS2),
      ls.foldl seqQuatStep acc = ((ls.map toFin6).map (fun i => (gateQ4S2 i, 2))).foldl quatS2Mul acc := by
    intro ls
    induction ls with
    | nil => intro _ acc; rfl
    | cons g ls ih =>
        intro hls acc
        have hg : g < 6 := hls g List.mem_cons_self
        have hls' : ∀ x ∈ ls, x < 6 := fun x hx => hls x (List.mem_cons_of_mem _ hx)
        simp only [List.foldl_cons, List.map_cons]
        have hs : seqQuatStep acc g = quatS2Mul acc (gateQ4S2 (toFin6 g), 2) := by
          dsimp [seqQuatStep, quatS2Mul]
          rw [gateQ4S2P_eq hg, toFin6_eq hg]
          rfl
        rw [hs]
        exact ih hls' _
  exact hfold ws hws quatS2One

lemma seqQuatS2_snd (ws : List (Fin 6)) : (seqQuatS2 ws).2 = 2 * ws.length := by
  have hfold : ∀ (ls : List (Fin 6)) (acc : QuatS2),
      ((ls.map (fun i => (gateQ4S2 i, 2))).foldl quatS2Mul acc).2 = acc.2 + 2 * ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons g ls ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, List.length_cons, ih]
        dsimp [quatS2Mul]
        omega
  simpa [seqQuatS2, quatS2One] using hfold ws quatS2One

lemma invSeqP_lt6 (ws : List ℕ) (hws : ∀ g ∈ ws, g < 6) : ∀ g ∈ invSeqP ws, g < 6 := by
  intro g hg
  dsimp [invSeqP] at hg
  rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
  dsimp [gateInvN]
  split_ifs <;> omega

lemma invSeqP_length (ws : List ℕ) : (invSeqP ws).length = ws.length := by
  dsimp [invSeqP]; simp

lemma invSeqP_toSUList (ws : List ℕ) (hws : ∀ g ∈ ws, g < 6) :
    toSUList (invSeqP ws) = invSeq (toSUList ws) := by
  dsimp [toSUList, invSeqP, invSeq]
  rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  have hg6 : g < 6 := hws g hg
  dsimp only [Function.comp_apply]
  rw [gateSU_inv_eq]
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma basicPredQP_eq (cap : List Bool) (q : QuatZ) (e : List (Fin 6) × QuatS2)
    (he : e.2.2 ≤ cap.length) :
    basicPredQP pow2S0 ((cap, q), (e.1.map Fin.val, e.2)) = basicPredQ q e := by
  dsimp [basicPredQP, basicPredQ]
  rw [pow2Cap_eq he]
  rfl

private lemma list_head?_filter_eq_find? {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).head? = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x <;> simp [List.find?, hp, ih]

private lemma basic_find?_some (U : SU 2) :
    ∃ e ∈ qNet, qNet.find? (basicPredSU U) = some e := by
  obtain ⟨S, hSG, hSlen, hSdist⟩ := base_l0_spec U
  have hpull : ∀ T : List (SU 2), (∀ g ∈ T, g ∈ G) → ∃ w : List (Fin 6), w.length = T.length ∧ w.map gateSU = T := by
    intro T
    induction T with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons x xs ih =>
        intro hx
        rcases Finset.mem_image.mp (hx x List.mem_cons_self) with ⟨i, _, rfl⟩
        obtain ⟨w, hwl, hwm⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        exact ⟨i :: w, by simp [hwl], by simp [hwm]⟩
  obtain ⟨w0, hw0len, hw0map⟩ := hpull S hSG
  have hw0_T0 : w0 ∈ T₀ := mem_allWords_of_len_le l₀ w0 (by omega)
  have he_qNet : (w0, seqQuatS2 w0) ∈ qNet := List.mem_map.mpr ⟨w0, hw0_T0, rfl⟩
  have hpred0 : basicPredSU U (w0, seqQuatS2 w0) = true := by
    rw [basicPredSU, decide_eq_true_eq]
    have hsu_s : opDist U (seqUnitary S) =
        Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) := by
      have hm2 := quatS2Val_seq w0
      rw [hw0map] at hm2
      have hSeq : seqUnitary S = quatSU (quatS2Val (seqQuatS2 w0)) (quatNormSq_seqQuatS2 w0) := by
        ext r c; exact congrFun (congrFun hm2 r) c
      have heq := opDist_quatSU (suToQuat U) (quatS2Val (seqQuatS2 w0)) (suToQuat_normSq U) (quatNormSq_seqQuatS2 w0)
      rw [suToQuat_eq U, ← hSeq] at heq
      exact heq
    rw [hsu_s] at hSdist
    have hlt : Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) < ε₀SK / 2 :=
      hSdist.trans (by linarith [eps0_pos])
    have hsq := sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith [eps0_pos] : (0 : ℝ) ≤ ε₀SK / 2) |>.mpr hlt
    rwa [Real.sq_sqrt (quatNormSq_nonneg _)] at hsq
  cases hf : qNet.find? (basicPredSU U) with
  | none => exact absurd hpred0 (List.find?_eq_none.mp hf _ he_qNet)
  | some e => exact ⟨e, List.mem_of_find?_eq_some hf, rfl⟩

lemma basicQP_spec (cap : List Bool) (hlen : 2 * l₀ ≤ cap.length) (q : QuatZ)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1) :
    let ws := basicQP pow2S0 qNetP (cap, q)
    ws.length ≤ l₀ ∧ (∀ g ∈ ws, g < 6) ∧
    toSUList ws = basic (quatSU (quatZVal q) hqnorm) := by
  set U := quatSU (quatZVal q) hqnorm
  have hagree : ∀ e ∈ qNet, basicPredQP pow2S0 ((cap, q), (e.1.map Fin.val, e.2)) = basicPredSU U e := by
    intro e he
    rcases List.mem_map.mp he with ⟨w, hwT0, rfl⟩
    have hw_len : w.length ≤ l₀ := allWords_len_le l₀ w hwT0
    have he_len : (seqQuatS2 w).2 ≤ cap.length := by rw [seqQuatS2_snd]; omega
    rw [basicPredQP_eq cap q _ he_len, basicPredQ_agree q hqD hqnorm]
  have hfilter : (qNetP.filter (fun e => basicPredQP pow2S0 ((cap, q), e))) =
      (qNet.filter (basicPredSU U)).map (fun e => (e.1.map Fin.val, e.2)) := by
    dsimp [qNetP]
    suffices hgen : ∀ xs : List (List (Fin 6) × QuatS2),
        (∀ x ∈ xs, basicPredQP pow2S0 ((cap, q), (x.1.map Fin.val, x.2)) = basicPredSU U x) →
        (xs.map (fun e => (e.1.map Fin.val, e.2)) |>.filter (fun e => basicPredQP pow2S0 ((cap, q), e))) =
        (xs.filter (basicPredSU U)).map (fun e => (e.1.map Fin.val, e.2)) from
      hgen qNet hagree
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons e es ih =>
        have hhd := hxs e List.mem_cons_self
        have hes := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.filter_cons]
        rw [hhd]
        cases basicPredSU U e <;> simp [hes]
  obtain ⟨e, he_mem, he_find⟩ := basic_find?_some U
  have hhead : (qNet.filter (basicPredSU U)).head? = some e := by
    rw [list_head?_filter_eq_find?, he_find]
  have hheadP : (qNetP.filter (fun e => basicPredQP pow2S0 ((cap, q), e))).head? =
      some (e.1.map Fin.val, e.2) := by
    rw [hfilter, List.head?_map, hhead]; rfl
  have hws : basicQP pow2S0 qNetP (cap, q) = e.1.map Fin.val := by
    dsimp [basicQP]; rw [hheadP]; rfl
  rcases List.mem_map.mp he_mem with ⟨w, hwT0, rfl⟩
  dsimp only at hws ⊢
  rw [hws]
  refine ⟨?_, ?_, ?_⟩
  · simpa using allWords_len_le l₀ w hwT0
  · intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact i.isLt
  · dsimp [basic, toSUList]
    rw [he_find, List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    rw [toFin6_eq i.isLt]

lemma gcCore_bits_bound (P M : ℕ) (hP : P = 2 ^ M) (iq1 iq2 iq3 : ℤ)
    (hiq : iq1.natAbs ≤ P ∧ iq2.natAbs ≤ P ∧ iq3.natAbs ≤ P) :
    quatZBitsOk (4 * M + 12, (gcCore P iq1 iq2 iq3).1) = true ∧
    quatZBitsOk (4 * M + 12, (gcCore P iq1 iq2 iq3).2) = true := by
  have hb := GL2QFT_SK_Sec2.gcCoreFn_spec.2.2.1 P M iq1 iq2 iq3 hP hiq
  dsimp only at hb
  change quatZBitsOk (4 * M + 12, (gcCoreFn (P, (iq1, (iq2, iq3)))).1) = true ∧
         quatZBitsOk (4 * M + 12, (gcCoreFn (P, (iq1, (iq2, iq3)))).2) = true
  simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hb.1.1, hb.1.2.1⟩, hb.1.2.2.1⟩, hb.1.2.2.2.1⟩, hb.1.2.2.2.2⟩,
         ⟨⟨⟨⟨hb.2.1, hb.2.2.1⟩, hb.2.2.2.1⟩, hb.2.2.2.2.1⟩, hb.2.2.2.2.2⟩⟩

private lemma zs2ScaleP_val (c : ℤ) (z : ZS2) :
    zs2Val (zs2ScaleP (c, z)) = (c : ℝ) * zs2Val z := by
  dsimp only [zs2ScaleP, zs2Val]; push_cast; ring

lemma gcCoreCap_eq (cap : List Bool) (j : ℕ) (q : QuatZ) (uPrev : List ℕ)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (hu_lt : ∀ g ∈ uPrev, g < 6)
    (hu_cap : 2 * uPrev.length ≤ cap.length)
    (hj_cap : M_of_level j ≤ cap.length) :
    let hU := suToQuat_normSq (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList uPrev))⁻¹)
    let vw := gcCoreCap B₀ (cap, (j, (q, uPrev)))
    0 < vw.1.2 ∧ 0 < vw.2.2 ∧
    quatNormSq (quatZVal vw.1) = 1 ∧ quatNormSq (quatZVal vw.2) = 1 ∧
    quatZBitsOk (4 * M_of_level j + 12, vw.1) = true ∧
    quatZBitsOk (4 * M_of_level j + 12, vw.2) = true ∧
    (∃ (h1 : quatNormSq (quatZVal vw.1) = 1) (h2 : quatNormSq (quatZVal vw.2) = 1),
      (quatSU (quatZVal vw.1) h1, quatSU (quatZVal vw.2) h2) = gc j (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList uPrev))⁻¹)) := by
  set U := quatSU (quatZVal q) hqnorm
  set Un := seqUnitary (toSUList uPrev)
  set Δ := U * Un⁻¹
  set qΔ := suToQuat Δ
  set Mj := M_of_level j
  set Pj := 2 ^ Mj
  have hB0 : 14 ≤ B₀ := B0_ge14
  have hj_le_M : j ≤ Mj := by
    have hj_pow : j < 2 ^ j := Nat.lt_two_pow_self
    dsimp only [Mj, M_of_level]
    exact Nat.le_trans (hj_pow.le.trans (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (by omega))
  have h2j_le_M : 2 ^ j ≤ Mj := by
    dsimp only [Mj, M_of_level]
    have h1 : 1 * 2 ^ j ≤ B₀ * (2 ^ j + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
    omega
  have huS2_eq : seqQuatS2P uPrev = seqQuatS2 (uPrev.map toFin6) := seqQuatS2P_eq uPrev hu_lt
  set uS2 := seqQuatS2 (uPrev.map toFin6)
  have huS2_snd : uS2.2 = 2 * uPrev.length := by
    dsimp only [uS2]; rw [seqQuatS2_snd, List.length_map]
  have hdelta_eq : quatZMulS2InvCap (cap, (q, seqQuatS2P uPrev)) = quatZMulS2Inv q uS2 := by
    rw [huS2_eq]
    exact quatZMulS2InvCap_eq cap q uS2 (by omega)
  have hMj_eq : B₀ * (pow2Cap cap j + 1) = Mj := by
    rw [pow2Cap_eq (hj_le_M.trans hj_cap)]; rfl
  have hPj_eq : pow2Cap cap Mj = Pj := pow2Cap_eq hj_cap
  have hΔ_mat : quatMat qΔ = quatMat (quatMul (quatZVal q) (quatConj (quatS2Val uS2))) := by
    have hUn_mat : (Un : Matrix (Fin 2) (Fin 2) ℂ) = quatMat (quatS2Val uS2) := by
      dsimp only [Un, toSUList, uS2]
      have hmap : uPrev.map (fun g => gateSU (toFin6 g)) = (uPrev.map toFin6).map gateSU := by
        rw [List.map_map]; rfl
      rw [hmap]
      exact quatS2Val_seq (uPrev.map toFin6)
    have hUn_inv : ((Un⁻¹ : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = quatMat (quatConj (quatS2Val uS2)) := by
      have hUn_su : Un = quatSU (quatS2Val uS2) (by dsimp only [uS2]; exact quatNormSq_seqQuatS2 _) := by
        ext r c; exact congrFun (congrFun hUn_mat r) c
      rw [hUn_su, quatSU_inv _ _ (by rw [quatNormSq_conj]; dsimp only [uS2]; exact quatNormSq_seqQuatS2 _)]
      rfl
    have hmul : Δ.1 = quatMat (quatZVal q) * quatMat (quatConj (quatS2Val uS2)) := by
      change (U.1 * (Un⁻¹ : SU 2).1) = _
      rw [hUn_inv]; rfl
    rw [suToQuat_mat Δ, hmul, ← quatMat_mul]
  have hqΔ_eq : qΔ = quatMul (quatZVal q) (quatConj (quatS2Val uS2)) := by
    have h00 := congrFun (congrFun hΔ_mat 0) 0
    have h01 := congrFun (congrFun hΔ_mat 0) 1
    simp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    have hw : qΔ.w = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).w := by
      have hr := congrArg Complex.re h00
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero] at hr
      linarith only [hr]
    have hz : qΔ.z = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).z := by
      have hi := congrArg Complex.im h00
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub,
        neg_inj] at hi
      exact hi
    have hy : qΔ.y = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).y := by
      have hr := congrArg Complex.re h01
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, sub_zero] at hr
      linarith only [hr]
    have hx : qΔ.x = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).x := by
      have hi := congrArg Complex.im h01
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im,
        neg_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        add_zero, zero_sub, neg_inj] at hi
      exact hi
    exact Quat.ext hw hx hy hz
  have hdelta_val := quatZMulS2Inv_val q uS2
  rw [← hqΔ_eq] at hdelta_val
  set delta := quatZMulS2Inv q uS2
  have hdelta_pos : 0 < delta.2 := by
    dsimp only [delta, quatZMulS2Inv]
    exact Nat.mul_pos hqD (Nat.pow_pos (by decide))
  have hiq1_eq : floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.1.2), delta.2) = Int.floor ((Pj : ℝ) * qΔ.x) := by
    rw [floorZS2DivP_eq, floorZS2Div_eq_intFloor _ hdelta_pos]
    congr 1
    rw [zs2ScaleP_val, congrArg Quat.x hdelta_val]; push_cast; ring
  have hiq2_eq : floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.1), delta.2) = Int.floor ((Pj : ℝ) * qΔ.y) := by
    rw [floorZS2DivP_eq, floorZS2Div_eq_intFloor _ hdelta_pos]
    congr 1
    rw [zs2ScaleP_val, congrArg Quat.y hdelta_val]; push_cast; ring
  have hiq3_eq : floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.2), delta.2) = Int.floor ((Pj : ℝ) * qΔ.z) := by
    rw [floorZS2DivP_eq, floorZS2Div_eq_intFloor _ hdelta_pos]
    congr 1
    rw [zs2ScaleP_val, congrArg Quat.z hdelta_val]; push_cast; ring
  have hgcCoreP_eq : ∀ P iq1 iq2 iq3, gcCoreP (P, (iq1, (iq2, iq3))) = gcCore P iq1 iq2 iq3 :=
    fun _ _ _ _ => rfl
  have hvw_eq : gcCoreCap B₀ (cap, (j, (q, uPrev))) =
      gcCore Pj (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z)) := by
    dsimp only [gcCoreCap]
    rw [hdelta_eq, hMj_eq, hPj_eq]
    dsimp only [delta] at hiq1_eq hiq2_eq hiq3_eq
    rw [hiq1_eq, hiq2_eq, hiq3_eq, hgcCoreP_eq]
  have hPj_pos : 0 < Pj := Nat.pow_pos (by decide)
  have hdenom := gcCore_denom_pos hPj_pos (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z))
  have hnorm := gcCore_normSq hPj_pos (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z))
  have hqΔ_norm : quatNormSq qΔ = 1 := suToQuat_normSq Δ
  have hcoord_le : |qΔ.x| ≤ 1 ∧ |qΔ.y| ≤ 1 ∧ |qΔ.z| ≤ 1 := by
    rw [quatNormSq] at hqΔ_norm
    have hx : qΔ.x ^ 2 ≤ 1 ^ 2 := by linarith only [hqΔ_norm, sq_nonneg qΔ.w, sq_nonneg qΔ.y, sq_nonneg qΔ.z]
    have hy : qΔ.y ^ 2 ≤ 1 ^ 2 := by linarith only [hqΔ_norm, sq_nonneg qΔ.w, sq_nonneg qΔ.x, sq_nonneg qΔ.z]
    have hz : qΔ.z ^ 2 ≤ 1 ^ 2 := by linarith only [hqΔ_norm, sq_nonneg qΔ.w, sq_nonneg qΔ.x, sq_nonneg qΔ.y]
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hx zero_le_one),
      abs_le.mpr (abs_le_of_sq_le_sq' hy zero_le_one),
      abs_le.mpr (abs_le_of_sq_le_sq' hz zero_le_one)⟩
  have hfloor_natAbs : ∀ t : ℝ, |t| ≤ 1 → (Int.floor ((Pj : ℝ) * t)).natAbs ≤ Pj := by
    intro t ht
    have hP0 : (0 : ℝ) ≤ Pj := Nat.cast_nonneg Pj
    have hlo : ((-(Pj : ℤ) : ℝ)) ≤ (Pj : ℝ) * t := by
      have h1 := (abs_le.mp ht).1
      calc ((-(Pj : ℤ) : ℝ)) = (Pj : ℝ) * (-1) := by push_cast; ring
        _ ≤ (Pj : ℝ) * t := mul_le_mul_of_nonneg_left h1 hP0
    have hhi : (Pj : ℝ) * t ≤ ((Pj : ℤ) : ℝ) := by
      have h2 := (abs_le.mp ht).2
      calc (Pj : ℝ) * t ≤ (Pj : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 hP0
        _ = ((Pj : ℤ) : ℝ) := by push_cast; ring
    have hfl_lo : -(Pj : ℤ) ≤ Int.floor ((Pj : ℝ) * t) := Int.le_floor.mpr (by push_cast; exact hlo)
    have hfl_hi : Int.floor ((Pj : ℝ) * t) ≤ (Pj : ℤ) := by
      have hle : ((Int.floor ((Pj : ℝ) * t) : ℤ) : ℝ) ≤ (Pj : ℝ) :=
        le_trans (Int.floor_le _) (by exact_mod_cast hhi)
      have hlt : ((Int.floor ((Pj : ℝ) * t) : ℤ) : ℝ) < ((Pj : ℤ) + 1 : ℤ) := by
        push_cast; linarith only [hle]
      have : Int.floor ((Pj : ℝ) * t) < (Pj : ℤ) + 1 := by exact_mod_cast hlt
      omega
    omega
  have hbits := gcCore_bits_bound Pj Mj rfl
    (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z))
    ⟨hfloor_natAbs qΔ.x hcoord_le.1, hfloor_natAbs qΔ.y hcoord_le.2.1, hfloor_natAbs qΔ.z hcoord_le.2.2⟩
  rw [hvw_eq]
  refine ⟨hdenom.1, hdenom.2, hnorm.1, hnorm.2, hbits.1, hbits.2, hnorm.1, hnorm.2, ?_⟩
  rfl

def T_steps (j : ℕ) : ℕ := (5 * 3 ^ j - 3) / 2

lemma T_steps_zero : T_steps 0 = 1 := rfl

lemma T_steps_succ (j : ℕ) : T_steps (j + 1) = 1 + T_steps j + 1 + T_steps j + T_steps j + 1 := by
  dsimp [T_steps]
  have hmod3 : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpow : 3 ≤ 5 * 3 ^ j := by
    have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
    omega
  have heven : ∃ m, 5 * 3 ^ j - 3 = 2 * m := by
    have hmod : (5 * 3 ^ j) % 2 = 1 := by have := hmod3 j; omega
    exact ⟨(5 * 3 ^ j - 3) / 2, by omega⟩
  rcases heven with ⟨m, hm⟩
  have h3 : 5 * 3 ^ (j + 1) - 3 = 2 * (3 * m + 3) := by
    rw [pow_succ']; omega
  rw [hm, h3]
  omega

lemma T_steps_le (n : ℕ) : T_steps n ≤ 3 * 5 ^ n := by
  dsimp [T_steps]
  have h1 : 3 ^ n ≤ 5 ^ n := Nat.pow_le_pow_left (by decide) n
  omega

private lemma workOk_cons_iff (cap lim : ℕ) (t : SKTask) (ts : List SKTask) :
    workOk ((cap, lim), t :: ts) = true ↔
      (t :: ts).length ≤ cap ∧ taskOk ((cap, lim), t) = true ∧
      (∀ x ∈ ts, taskOk ((cap, lim), x) = true) := by
  dsimp [workOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  constructor
  · intro ⟨hl, hf⟩
    refine ⟨hl, ?_, ?_⟩
    · have := hf t List.mem_cons_self
      cases h : taskOk ((cap, lim), t) <;> simp_all
    · intro x hx
      have := hf x (List.mem_cons_of_mem _ hx)
      cases h : taskOk ((cap, lim), x) <;> simp_all
  · intro ⟨hl, ht, hts⟩
    refine ⟨hl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [ht]
    · simp [hts x hx]

private lemma valsOk_cons_iff (cap : ℕ) (w : List ℕ) (ws : List (List ℕ)) :
    valsOk (cap, w :: ws) = true ↔
      (w :: ws).length ≤ cap ∧ valItemOk (cap, w) = true ∧
      (∀ x ∈ ws, valItemOk (cap, x) = true) := by
  dsimp [valsOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  constructor
  · intro ⟨hl, hf⟩
    refine ⟨hl, ?_, ?_⟩
    · have := hf w List.mem_cons_self
      cases h : valItemOk (cap, w) <;> simp_all
    · intro x hx
      have := hf x (List.mem_cons_of_mem _ hx)
      cases h : valItemOk (cap, x) <;> simp_all
  · intro ⟨hl, hw, hws⟩
    refine ⟨hl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hw]
    · simp [hws x hx]

private lemma valItemOk_iff (cap : ℕ) (w : List ℕ) :
    valItemOk (cap, w) = true ↔ w.length ≤ cap ∧ ∀ g ∈ w, g < 6 := by
  dsimp [valItemOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false]

private lemma list_split_steps (j : ℕ) (L : List Bool) (hL : L.length = T_steps (j + 1)) :
    ∃ (b0 b1 b2 : Bool) (L1 L2 L3 : List Bool),
      L1.length = T_steps j ∧ L2.length = T_steps j ∧ L3.length = T_steps j ∧
      L = b0 :: L1 ++ [b1] ++ L2 ++ L3 ++ [b2] := by
  have heq := T_steps_succ j
  have hm1 : 1 ≤ L.length := by omega
  cases L with
  | nil => simp at hm1
  | cons b0 R0 =>
      simp only [List.length_cons] at hL
      have hlen1 : T_steps j ≤ R0.length := by omega
      obtain ⟨L1, hL1_def⟩ : ∃ L1, L1 = R0.take (T_steps j) := ⟨_, rfl⟩
      obtain ⟨R1, hR1_def⟩ : ∃ R1, R1 = R0.drop (T_steps j) := ⟨_, rfl⟩
      have hR1 : R1.length = 1 + T_steps j + T_steps j + 1 := by
        rw [hR1_def, List.length_drop]; omega
      cases hR1c : R1 with
      | nil => simp [hR1c] at hR1
      | cons b1 R2 =>
          rw [hR1c] at hR1
          simp only [List.length_cons] at hR1
          have hlen2 : T_steps j ≤ R2.length := by omega
          obtain ⟨L2, hL2_def⟩ : ∃ L2, L2 = R2.take (T_steps j) := ⟨_, rfl⟩
          obtain ⟨R3, hR3_def⟩ : ∃ R3, R3 = R2.drop (T_steps j) := ⟨_, rfl⟩
          have hR3 : R3.length = T_steps j + 1 := by
            rw [hR3_def, List.length_drop]; omega
          have hlen3 : T_steps j ≤ R3.length := by omega
          obtain ⟨L3, hL3_def⟩ : ∃ L3, L3 = R3.take (T_steps j) := ⟨_, rfl⟩
          obtain ⟨R4, hR4_def⟩ : ∃ R4, R4 = R3.drop (T_steps j) := ⟨_, rfl⟩
          have hR4 : R4.length = 1 := by rw [hR4_def, List.length_drop]; omega
          cases hR4c : R4 with
          | nil => simp [hR4c] at hR4
          | cons b2 R5 =>
              rw [hR4c] at hR4
              simp only [List.length_cons] at hR4
              have hR5 : R5 = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hR5
              refine ⟨b0, b1, b2, L1, L2, L3, ?_, ?_, ?_, ?_⟩
              · rw [hL1_def]; exact List.length_take_of_le hlen1
              · rw [hL2_def]; exact List.length_take_of_le hlen2
              · rw [hL3_def]; exact List.length_take_of_le hlen3
              · have hA : R0 = L1 ++ (b1 :: R2) := by
                  rw [hL1_def, ← hR1c, hR1_def]; exact (List.take_append_drop (T_steps j) R0).symm
                have hC : R3 = L3 ++ [b2] := by
                  rw [hL3_def, ← hR4c, hR4_def]; exact (List.take_append_drop (T_steps j) R3).symm
                have hB : R2 = L2 ++ (L3 ++ [b2]) := by
                  rw [← hC, hL2_def, hR3_def]; exact (List.take_append_drop (T_steps j) R2).symm
                rw [hB] at hA
                rw [hA]
                simp [List.append_assoc]

private lemma taskOk_mk {L B k d : ℕ} {q : QuatZP} (hk : k ≤ 2) (hd : d ≤ L)
    (hq : quatZBitsOk (B, q) = true) : taskOk ((L, B), (k, (d, q))) = true := by
  dsimp [taskOk]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hk, hd⟩, hq⟩

private lemma workOk_mk {L B : ℕ} {w : List SKTask} (hl : w.length ≤ L)
    (ht : ∀ t ∈ w, taskOk ((L, B), t) = true) : workOk ((L, B), w) = true := by
  dsimp [workOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  exact ⟨hl, fun t htw => by simp [ht t htw]⟩

private lemma valsOk_mk {L : ℕ} {v : List (List ℕ)} (hl : v.length ≤ L)
    (hv : ∀ x ∈ v, valItemOk (L, x) = true) : valsOk (L, v) = true := by
  dsimp [valsOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  exact ⟨hl, fun x hxv => by simp [hv x hxv]⟩

private lemma stateOk_mk {cap : List Bool} {w : List SKTask} {v : List (List ℕ)}
    (hw : workOk ((cap.length, 10 * cap.length + 1000), w) = true)
    (hv : valsOk (cap.length, v) = true) : stateOk (cap, (w, v)) = true := by
  dsimp [stateOk]; rw [Bool.and_eq_true]; exact ⟨hw, hv⟩

private lemma quatZBitsOk_oneP {B : ℕ} (hB : 1 ≤ B) : quatZBitsOk (B, quatZOneP) = true := by
  have h0 : (0 : ℤ).natAbs.bits.length ≤ B := by
    have : (0 : ℕ).bits.length = 0 := rfl; rw [Int.natAbs_zero, this]; exact Nat.zero_le _
  have h1_nat : (1 : ℕ).bits.length ≤ B := by
    have : (1 : ℕ).bits.length = 1 := rfl; rw [this]; exact hB
  have h1 : (1 : ℤ).natAbs.bits.length ≤ B := by rw [Int.natAbs_one]; exact h1_nat
  simp only [quatZBitsOk, quatZOneP, Bool.and_eq_true]
  exact ⟨⟨⟨⟨decide_eq_true h1, decide_eq_true h0⟩, decide_eq_true h0⟩, decide_eq_true h0⟩, decide_eq_true h1_nat⟩

lemma sk_sim_step (cap : List Bool) (n_max : ℕ)
    (hn_cap : n_max ≤ cap.length)
    (h5n_cap : 5 ^ n_max * l₀ ≤ cap.length)
    (hl0_cap : 2 * l₀ ≤ cap.length)
    (hMj_cap : M_of_level n_max ≤ cap.length)
    (hbits_cap : 4 * M_of_level n_max + 12 ≤ 10 * cap.length + 1000) :
    ∀ j : ℕ, j ≤ n_max →
      ∀ (L : List Bool) (q : QuatZP) (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
        (hqbits : quatZBitsOk (10 * cap.length + 1000, q) = true)
        (rest : List SKTask) (vals0 : List (List ℕ)),
        L.length = T_steps j →
        rest.length + (2 * j + 1) ≤ cap.length →
        vals0.length + (2 * j + 1) ≤ cap.length →
        (∀ t ∈ rest, taskOk ((cap.length, 10 * cap.length + 1000), t) = true) →
        (∀ w ∈ vals0, valItemOk (cap.length, w) = true) →
        ∃ (ws : List ℕ),
          L.foldl (skStep pow2S0 B₀ qNetP) (cap, ((0, (j, q)) :: rest, vals0)) = (cap, (rest, ws :: vals0)) ∧
          ws.length ≤ 5 ^ j * l₀ ∧
          (∀ g ∈ ws, g < 6) ∧
          toSUList ws = solovayKitaev basic gc j (quatSU (quatZVal q) hqnorm) := by
  intro j
  induction j with
  | zero =>
      intro hj L q hqD hqnorm hqbits rest vals0 hLlen hrest_len hvals_len hrest_ok hvals_ok
      rw [T_steps_zero] at hLlen
      cases L with
      | nil => simp at hLlen
      | cons b L' =>
          have hL' : L' = [] := List.eq_nil_of_length_eq_zero (by simpa using hLlen)
          subst hL'
          have hst_ok : stateOk (cap, ((0, (0, q)) :: rest, vals0)) = true :=
            stateOk_mk
              (workOk_mk (by simp; omega) fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht
                · exact taskOk_mk (by decide) (Nat.zero_le _) hqbits
                · exact hrest_ok t ht)
              (valsOk_mk (by omega) hvals_ok)
          obtain ⟨hw_len, hw_lt6, hw_su⟩ := basicQP_spec cap hl0_cap q hqD hqnorm
          set ws := basicQP pow2S0 qNetP (cap, q)
          have hn_eq : skRawStep pow2S0 B₀ qNetP (cap, ((0, (0, q)) :: rest, vals0)) =
              (cap, (rest, ws :: vals0)) := rfl
          have hl0_cap' : l₀ ≤ cap.length :=
            le_trans (Nat.le_mul_of_pos_left l₀ (Nat.pow_pos (by decide))) h5n_cap
          have hnxt_ok : stateOk (cap, (rest, ws :: vals0)) = true :=
            stateOk_mk (workOk_mk (by omega) hrest_ok)
              (valsOk_mk (by simp; omega) fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact (valItemOk_iff cap.length ws).mpr ⟨hw_len.trans hl0_cap', hw_lt6⟩
                · exact hvals_ok w hw)
          refine ⟨ws, ?_, by simpa using hw_len, hw_lt6, hw_su⟩
          simp only [List.foldl_cons, List.foldl_nil, skStep, hst_ok, ↓reduceIte,
            List.isEmpty_cons, Bool.false_eq_true, hn_eq, hnxt_ok]
  | succ j ih =>
      intro hj L q hqD hqnorm hqbits rest vals0 hLlen hrest_len hvals_len hrest_ok hvals_ok
      have hj_le : j ≤ n_max := by omega
      obtain ⟨b0, b1, b2, L1, L2, L3, hL1, hL2, hL3, rfl⟩ := list_split_steps j L hLlen
      have htask1 : taskOk ((cap.length, 10 * cap.length + 1000), (1, (j, q))) = true :=
        taskOk_mk (by decide) (by omega) hqbits
      have htask0 : taskOk ((cap.length, 10 * cap.length + 1000), (0, (j, q))) = true :=
        taskOk_mk (by decide) (by omega) hqbits
      have hst0_ok : stateOk (cap, ((0, (j + 1, q)) :: rest, vals0)) = true :=
        stateOk_mk
          (workOk_mk (by simp; omega) fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact taskOk_mk (by decide) (by omega) hqbits
            · exact hrest_ok t ht)
          (valsOk_mk (by omega) hvals_ok)
      have hn0_eq : skRawStep pow2S0 B₀ qNetP (cap, ((0, (j + 1, q)) :: rest, vals0)) =
          (cap, ((0, (j, q)) :: (1, (j, q)) :: rest, vals0)) := rfl
      have hrest1_ok : ∀ t ∈ (1, (j, q)) :: rest, taskOk ((cap.length, 10 * cap.length + 1000), t) = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact htask1
        · exact hrest_ok t ht
      have hst1_ok : stateOk (cap, ((0, (j, q)) :: (1, (j, q)) :: rest, vals0)) = true :=
        stateOk_mk
          (workOk_mk (by simp; omega) fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact htask0
            · exact hrest1_ok t ht)
          (valsOk_mk (by omega) hvals_ok)
      have hstep0 : skStep pow2S0 B₀ qNetP (cap, ((0, (j + 1, q)) :: rest, vals0)) b0 =
          (cap, ((0, (j, q)) :: (1, (j, q)) :: rest, vals0)) := by
        simp only [skStep, hst0_ok, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, hn0_eq, hst1_ok]
      obtain ⟨un, hun_fold, hun_len, hun_lt6, hun_su⟩ :=
        ih hj_le L1 q hqD hqnorm hqbits ((1, (j, q)) :: rest) vals0 hL1
          (by simp; omega) (by omega) hrest1_ok hvals_ok
      have h5j_le : 5 ^ j * l₀ ≤ cap.length :=
        le_trans (Nat.mul_le_mul_right l₀ (Nat.pow_le_pow_right (by decide) hj_le)) h5n_cap
      have hun_item_ok : valItemOk (cap.length, un) = true :=
        (valItemOk_iff cap.length un).mpr ⟨hun_len.trans h5j_le, hun_lt6⟩
      have hun_cap : 2 * un.length ≤ cap.length := by
        by_cases hj0 : j = 0
        · subst hj0; simp at hun_len; omega
        · have hp5 : 5 ^ j ≤ 5 ^ (n_max - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h5n_eq : 5 ^ n_max = 5 * 5 ^ (n_max - 1) := by
            conv_lhs => rw [show n_max = (n_max - 1) + 1 by omega, pow_succ']
          have : 5 ^ j * l₀ ≤ 5 ^ (n_max - 1) * l₀ := Nat.mul_le_mul_right l₀ hp5
          have h3 : 5 * (5 ^ (n_max - 1) * l₀) = 5 ^ n_max * l₀ := by rw [h5n_eq]; ring
          omega
      have hM_le : M_of_level j ≤ M_of_level n_max := by
        dsimp [M_of_level]
        exact Nat.mul_le_mul_left B₀ (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hj_le) 1)
      have hMj_le : M_of_level j ≤ cap.length := hM_le.trans hMj_cap
      have h4Mj_le : 4 * M_of_level j + 12 ≤ 10 * cap.length + 1000 := by omega
      obtain ⟨hV_pos, hW_pos, hV_norm, hW_norm, hV_bits, hW_bits, hV_su_norm, hW_su_norm, hvw_gc⟩ :=
        gcCoreCap_eq cap j q un hqD hqnorm hun_lt6 hun_cap hMj_le
      set vw := gcCoreCap B₀ (cap, (j, (q, un)))
      have hbits_mono : ∀ {a b : ℕ} {z : QuatZP}, a ≤ b → quatZBitsOk (a, z) = true → quatZBitsOk (b, z) = true := by
        intro a b z hab hz
        simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
        omega
      have hV_bits' : quatZBitsOk (10 * cap.length + 1000, vw.1) = true := hbits_mono h4Mj_le hV_bits
      have hW_bits' : quatZBitsOk (10 * cap.length + 1000, vw.2) = true := hbits_mono h4Mj_le hW_bits
      have hQ1_bits : quatZBitsOk (10 * cap.length + 1000, quatZOneP) = true :=
        quatZBitsOk_oneP (by omega)
      have htask2 : taskOk ((cap.length, 10 * cap.length + 1000), (2, (0, quatZOneP))) = true :=
        taskOk_mk (by decide) (Nat.zero_le _) hQ1_bits
      have htaskW : taskOk ((cap.length, 10 * cap.length + 1000), (0, (j, vw.2))) = true :=
        taskOk_mk (by decide) (by omega) hW_bits'
      have htaskV : taskOk ((cap.length, 10 * cap.length + 1000), (0, (j, vw.1))) = true :=
        taskOk_mk (by decide) (by omega) hV_bits'
      have hvals_un_ok : ∀ w ∈ un :: vals0, valItemOk (cap.length, w) = true := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hun_item_ok
        · exact hvals_ok w hw
      have hst2_ok : stateOk (cap, ((1, (j, q)) :: rest, un :: vals0)) = true :=
        stateOk_mk (workOk_mk (by simp; omega) hrest1_ok) (valsOk_mk (by simp; omega) hvals_un_ok)
      have hn1_eq : skRawStep pow2S0 B₀ qNetP (cap, ((1, (j, q)) :: rest, un :: vals0)) =
          (cap, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, un :: vals0)) := rfl
      have hrest3_ok : ∀ t ∈ (2, (0, quatZOneP)) :: rest,
          taskOk ((cap.length, 10 * cap.length + 1000), t) = true := by
        intro t ht; rcases List.mem_cons.mp ht with rfl | ht
        · exact htask2
        · exact hrest_ok t ht
      have hrest2_ok : ∀ t ∈ (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest,
          taskOk ((cap.length, 10 * cap.length + 1000), t) = true := by
        intro t ht; rcases List.mem_cons.mp ht with rfl | ht
        · exact htaskW
        · exact hrest3_ok t ht
      have hst3_ok : stateOk (cap, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, un :: vals0)) = true :=
        stateOk_mk
          (workOk_mk (by simp; omega) fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact htaskV
            · exact hrest2_ok t ht)
          (valsOk_mk (by simp; omega) hvals_un_ok)
      have hstep1 : skStep pow2S0 B₀ qNetP (cap, ((1, (j, q)) :: rest, un :: vals0)) b1 =
          (cap, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, un :: vals0)) := by
        simp only [skStep, hst2_ok, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, hn1_eq, hst3_ok]
      obtain ⟨vn, hvn_fold, hvn_len, hvn_lt6, hvn_su⟩ :=
        ih hj_le L2 vw.1 hV_pos hV_norm hV_bits' ((0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest) (un :: vals0) hL2
          (by simp; omega) (by simp; omega) hrest2_ok hvals_un_ok
      have hvn_item_ok : valItemOk (cap.length, vn) = true :=
        (valItemOk_iff cap.length vn).mpr ⟨hvn_len.trans h5j_le, hvn_lt6⟩
      have hvals_vn_ok : ∀ w ∈ vn :: un :: vals0, valItemOk (cap.length, w) = true := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hvn_item_ok
        · exact hvals_un_ok w hw
      obtain ⟨wn, hwn_fold, hwn_len, hwn_lt6, hwn_su⟩ :=
        ih hj_le L3 vw.2 hW_pos hW_norm hW_bits' ((2, (0, quatZOneP)) :: rest) (vn :: un :: vals0) hL3
          (by simp; omega) (by simp; omega) hrest3_ok hvals_vn_ok
      have hwn_item_ok : valItemOk (cap.length, wn) = true :=
        (valItemOk_iff cap.length wn).mpr ⟨hwn_len.trans h5j_le, hwn_lt6⟩
      have hvals_wn_ok : ∀ w ∈ wn :: vn :: un :: vals0, valItemOk (cap.length, w) = true := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hwn_item_ok
        · exact hvals_vn_ok w hw
      have hst4_ok : stateOk (cap, ((2, (0, quatZOneP)) :: rest, wn :: vn :: un :: vals0)) = true :=
        stateOk_mk (workOk_mk (by simp; omega) hrest3_ok) (valsOk_mk (by simp; omega) hvals_wn_ok)
      set comb := vn ++ wn ++ invSeqP vn ++ invSeqP wn ++ un
      have hcomb_len : comb.length ≤ 5 ^ (j + 1) * l₀ := by
        dsimp [comb]
        simp only [List.length_append, invSeqP_length]
        rw [pow_succ', mul_assoc]
        omega
      have hcomb_lt6 : ∀ g ∈ comb, g < 6 := by
        intro g hg
        dsimp [comb] at hg
        simp only [List.mem_append] at hg
        rcases hg with (((hg | hg) | hg) | hg) | hg
        · exact hvn_lt6 g hg
        · exact hwn_lt6 g hg
        · exact invSeqP_lt6 vn hvn_lt6 g hg
        · exact invSeqP_lt6 wn hwn_lt6 g hg
        · exact hun_lt6 g hg
      have h5j1_le : 5 ^ (j + 1) * l₀ ≤ cap.length :=
        le_trans (Nat.mul_le_mul_right l₀ (Nat.pow_le_pow_right (by decide) hj)) h5n_cap
      have hcomb_item_ok : valItemOk (cap.length, comb) = true :=
        (valItemOk_iff cap.length comb).mpr ⟨hcomb_len.trans h5j1_le, hcomb_lt6⟩
      have hn2_eq : skRawStep pow2S0 B₀ qNetP (cap, ((2, (0, quatZOneP)) :: rest, wn :: vn :: un :: vals0)) =
          (cap, (rest, comb :: vals0)) := rfl
      have hst5_ok : stateOk (cap, (rest, comb :: vals0)) = true :=
        stateOk_mk (workOk_mk (by omega) hrest_ok)
          (valsOk_mk (by simp; omega) fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hcomb_item_ok
            · exact hvals_ok w hw)
      have hstep2 : skStep pow2S0 B₀ qNetP (cap, ((2, (0, quatZOneP)) :: rest, wn :: vn :: un :: vals0)) b2 =
          (cap, (rest, comb :: vals0)) := by
        simp only [skStep, hst4_ok, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, hn2_eq, hst5_ok]
      have hfold_eq : (b0 :: L1 ++ [b1] ++ L2 ++ L3 ++ [b2]).foldl (skStep pow2S0 B₀ qNetP)
          (cap, ((0, (j + 1, q)) :: rest, vals0)) = (cap, (rest, comb :: vals0)) := by
        rw [show b0 :: L1 ++ [b1] ++ L2 ++ L3 ++ [b2] = b0 :: (L1 ++ (b1 :: (L2 ++ (L3 ++ [b2])))) by
          simp [List.append_assoc]]
        rw [List.foldl_cons, hstep0, List.foldl_append, hun_fold, List.foldl_cons, hstep1,
          List.foldl_append, hvn_fold, List.foldl_append, hwn_fold, List.foldl_cons, List.foldl_nil, hstep2]
      have hcomb_su : toSUList comb = solovayKitaev basic gc (j + 1) (quatSU (quatZVal q) hqnorm) := by
        dsimp [solovayKitaev]
        have hvn_eq' : toSUList vn = solovayKitaev basic gc j (quatSU (quatZVal vw.1) hV_su_norm) := hvn_su
        have hwn_eq' : toSUList wn = solovayKitaev basic gc j (quatSU (quatZVal vw.2) hW_su_norm) := hwn_su
        have hU_eq : seqUnitary (toSUList un) = seqUnitary (solovayKitaev basic gc j (quatSU (quatZVal q) hqnorm)) := by
          rw [hun_su]
        have hV_eq : quatSU (quatZVal vw.1) hV_su_norm = (gc j (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList un))⁻¹)).1 := by
          exact congrArg Prod.fst hvw_gc
        have hW_eq : quatSU (quatZVal vw.2) hW_su_norm = (gc j (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList un))⁻¹)).2 := by
          exact congrArg Prod.snd hvw_gc
        dsimp [comb, toSUList]
        simp only [List.map_append]
        rw [show (invSeqP vn).map (fun g => gateSU (toFin6 g)) = invSeq (toSUList vn) from invSeqP_toSUList vn hvn_lt6]
        rw [show (invSeqP wn).map (fun g => gateSU (toFin6 g)) = invSeq (toSUList wn) from invSeqP_toSUList wn hwn_lt6]
        change toSUList vn ++ toSUList wn ++ invSeq (toSUList vn) ++ invSeq (toSUList wn) ++ toSUList un = _
        rw [hun_su, hvn_eq', hwn_eq', hV_eq, hW_eq, hun_su]
      exact ⟨comb, hfold_eq, hcomb_len, hcomb_lt6, hcomb_su⟩

private lemma cap_margin_bounds (M_lvl n b0 l0 capLen pow5 pow2 : ℕ)
    (hM4_pos : 1 ≤ M_lvl ^ 4)
    (hcap : M_lvl ^ 4 * (20 * b0 + 20 * l0 + 1000) ≤ capLen)
    (hn_le : n ≤ 5 * M_lvl ^ 4)
    (h5n : pow5 ≤ 5 * M_lvl ^ 4)
    (h2n : pow2 ≤ 5 * M_lvl ^ 4) :
    n ≤ capLen ∧
    pow5 * l0 ≤ capLen ∧
    b0 * (pow2 + 1) ≤ capLen ∧
    4 * (b0 * (pow2 + 1)) + 12 ≤ 10 * capLen + 1000 ∧
    3 * pow5 ≤ capLen ∧
    2 * n + 1 ≤ capLen := by
  set M4 := M_lvl ^ 4
  have h1 : n ≤ capLen := by
    have h5 : 5 ≤ 20 * b0 + 20 * l0 + 1000 := by omega
    exact hn_le.trans ((Nat.mul_comm 5 M4).trans_le ((Nat.mul_le_mul_left M4 h5).trans hcap))
  have h2 : pow5 * l0 ≤ capLen := by
    calc pow5 * l0 ≤ (5 * M4) * l0 := Nat.mul_le_mul_right l0 h5n
      _ = M4 * (5 * l0) := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  have h3 : b0 * (pow2 + 1) ≤ capLen := by
    calc b0 * (pow2 + 1) ≤ b0 * (5 * M4 + 1) := Nat.mul_le_mul_left b0 (by omega)
      _ ≤ b0 * (6 * M4) := Nat.mul_le_mul_left b0 (by omega)
      _ = M4 * (6 * b0) := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  have h4 : 4 * (b0 * (pow2 + 1)) + 12 ≤ 10 * capLen + 1000 := by
    calc 4 * (b0 * (pow2 + 1)) + 12 ≤ 4 * capLen + 12 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 h3) 12
      _ ≤ 10 * capLen + 1000 := by omega
  have h5 : 3 * pow5 ≤ capLen := by
    calc 3 * pow5 ≤ 15 * M4 := by omega
      _ = M4 * 15 := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  have h6 : 2 * n + 1 ≤ capLen := by
    calc 2 * n + 1 ≤ 10 * M4 + 1 := by omega
      _ ≤ 11 * M4 := by omega
      _ = M4 * 11 := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma skCompileOne_spec (cap : List Bool) (k : ℕ) (q : QuatZP)
    (hcap_ge : (k + 8 + C₀) ^ 4 * (20 * B₀ + 20 * l₀ + 1000) ≤ cap.length)
    (h2l0_cap : 2 * l₀ ≤ cap.length)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (hqbits : quatZBitsOk (10 * cap.length + 1000, q) = true) :
    let n := n_of_k (k + 4)
    let ws := skCompileOne pow2S0 B₀ qNetP cap n q
    ws.length ≤ 5 ^ n * l₀ ∧
    (∀ g ∈ ws, g < 6) ∧
    opDist (quatSU (quatZVal q) hqnorm) (seqUnitary (toSUList ws)) < (1 / 2 : ℝ) ^ (k + 8) := by
  set M_lvl := k + 8 + C₀
  set n := n_of_k (k + 4)
  have hspec := n_of_k_spec (k + 4)
  dsimp only at hspec
  rw [show k + 4 + 4 + C₀ = M_lvl by omega] at hspec
  obtain ⟨_, h5n, h2n, heps⟩ := hspec
  have hM_ge8 : 8 ≤ M_lvl := Nat.le_trans (Nat.le_add_left 8 k) (Nat.le_add_right (k + 8) C₀)
  have hM4_pos : 1 ≤ M_lvl ^ 4 := Nat.one_le_pow 4 M_lvl (Nat.lt_of_lt_of_le (by decide) hM_ge8)
  have hn_le : n ≤ 5 * M_lvl ^ 4 := Nat.le_trans Nat.lt_two_pow_self.le h2n
  obtain ⟨hn_cap, h5n_cap, hMj_cap, hbits_cap, h35_cap, h2n_cap⟩ :=
    cap_margin_bounds M_lvl n B₀ l₀ cap.length (5 ^ n) (2 ^ n) hM4_pos hcap_ge hn_le h5n h2n
  have hT_cap : T_steps n ≤ cap.length := (T_steps_le n).trans h35_cap
  have hcap_split : cap = cap.take (T_steps n) ++ cap.drop (T_steps n) :=
    (List.take_append_drop (T_steps n) cap).symm
  have htake_len : (cap.take (T_steps n)).length = T_steps n := List.length_take_of_le hT_cap
  obtain ⟨ws, hfold_take, hws_len, hws_lt6, hws_su⟩ :=
    sk_sim_step cap n hn_cap h5n_cap h2l0_cap hMj_cap hbits_cap n le_rfl
      (cap.take (T_steps n)) q hqD hqnorm hqbits [] [] htake_len
      (by simp [h2n_cap]) (by simp [h2n_cap])
      (fun _ h => by simp at h) (fun _ h => by simp at h)
  have hfixed : ∀ (L : List Bool) (st : SKState), st.2.1 = [] →
      L.foldl (skStep pow2S0 B₀ qNetP) st = st := by
    intro L
    induction L with
    | nil => intro st _; rfl
    | cons b L ih =>
        intro st hst
        simp only [List.foldl_cons]
        have hs : skStep pow2S0 B₀ qNetP st b = st := by
          dsimp [skStep]
          rw [show st.2.1.isEmpty = true by simp [hst]]
          split_ifs <;> first | rfl | simp at *
        rw [hs]; exact ih st hst
  have hfold_full : cap.foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], [])) = (cap, ([], [ws])) := by
    have hrew : cap.foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], [])) =
        (cap.take (T_steps n) ++ cap.drop (T_steps n)).foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], [])) :=
      congrArg (fun l => l.foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], []))) hcap_split
    rw [hrew, List.foldl_append, hfold_take]
    exact hfixed (cap.drop (T_steps n)) (cap, ([], [ws])) rfl
  have hws_eq : skCompileOne pow2S0 B₀ qNetP cap n q = ws := by
    dsimp [skCompileOne]; rw [hfold_full]; rfl
  dsimp only
  rw [hws_eq]
  refine ⟨hws_len, hws_lt6, ?_⟩
  rw [hws_su]
  have hrec := (rec_inv_spec G isInstructionSet_G.1 ε₀SK l₀ eps0_pos eps0_le_epsS basic gc basic_spec gc_spec
    n (quatSU (quatZVal q) hqnorm)).2.2
  exact hrec.trans heps

/-! ### 4.3 ApproxToSu2PairP SU(2) Decomposition & Bitlength Bounds -/

def wordToCirc (ws : List ℕ) : List (Instr 1) :=
  ws.reverse.flatMap (fun g => gateWord (toFin6 g))

private lemma gateWord_tags_len (i : Fin 6) : (gateWord i).length = (gateWordTags i.val).length := by
  fin_cases i <;> rfl

private lemma gateWord_len_le (i : Fin 6) : (gateWord i).length ≤ 10 := by
  fin_cases i <;> decide


lemma wordToCirc_len_le (ws : List ℕ) : (wordToCirc ws).length ≤ 10 * ws.length := by
  have h : ∀ l : List ℕ, (l.flatMap (fun g => gateWord (toFin6 g))).length ≤ 10 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hg := gateWord_len_le (toFin6 g)
        omega
  simpa [wordToCirc] using h ws.reverse

lemma seqUnitary_toSUList_eq (ws : List ℕ) :
    toFin2 (circUnitary (wordToCirc ws)) = (seqUnitary (toSUList ws)).1 := by
  induction ws with
  | nil => simp [wordToCirc, toFin2_circUnitary_nil, toSUList, seqUnitary]
  | cons g gs ih =>
      have hw : wordToCirc (g :: gs) = wordToCirc gs ++ gateWord (toFin6 g) := by
        simp [wordToCirc, List.reverse_cons]
      rw [hw, circUnitary_append, toFin2_mul, gateWord_mat, ih]
      simp [toSUList, seqUnitary, gateSU, quatSU]

end GL2QFT_SK_Sec4

end GL2QFT_QftModN_SK



section Part5_Parsers
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

def dropEncNatStep (st : Bool × (ℕ × List Bool)) (b : Bool) : Bool × (ℕ × List Bool) :=
  if st.1 then (true, (st.2.1, b :: st.2.2))
  else if b then (false, (st.2.1 + 1, st.2.2))
  else (true, (st.2.1, st.2.2))

@[fun_prop] theorem dropEncNatStep_poly :
    Poly (fun x : (Bool × (ℕ × List Bool)) × Bool => dropEncNatStep x.1 x.2) := by
  unfold dropEncNatStep; fun_prop

noncomputable def dropEncNatFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := Bool × (ℕ × List Bool))))
      (enc (α := Bool × (ℕ × List Bool)))
      (fun x : List Bool × (Bool × (ℕ × List Bool)) => x.1.foldl dropEncNatStep x.2) := by
  refine PolyProgram.listFoldLinear dropEncNatStep_poly.program false 3 (fun st b => ?_)
  have hadd1 := NatBinary.add_length st.2.1 1
  have h1 : (1 : ℕ).bits.length = 1 := rfl
  have hb : (enc b).length = 1 := rfl
  change (enc (dropEncNatStep st b)).length ≤ (enc st).length + 3 * (2 * (enc b).length + 1)
  cases h1s : st.1 <;> cases hbval : b <;>
    simp [dropEncNatStep, h1s, hbval, enc, Coding.encode, encodePair_length,
      EncodedList.cons_length, encodeBool] <;> omega

@[fun_prop] theorem dropEncNatFold_poly :
    Poly (fun x : List Bool × (Bool × (ℕ × List Bool)) => x.1.foldl dropEncNatStep x.2) :=
  ⟨dropEncNatFoldProg⟩

@[fun_prop] theorem dropEncNatFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → Bool × (ℕ × List Bool)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl dropEncNatStep (init x)) :=
  Poly.comp dropEncNatFold_poly (Poly.pair hxs hinit)

def splitEncNat (xs : List Bool) : ℕ × List Bool :=
  let r := xs.foldl dropEncNatStep (false, (0, []))
  (r.2.1, r.2.2.reverse)

@[fun_prop] theorem splitEncNat_poly : Poly splitEncNat := by
  unfold splitEncNat; fun_prop

lemma splitEncNat_encNat_append (W : ℕ) (tail : List Bool) :
    splitEncNat (encNat W ++ tail) = (W, tail) := by
  have hrep : ∀ (n k : ℕ), (List.replicate n true).foldl dropEncNatStep (false, (k, [])) =
      (false, (k + n, [])) := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
        intro k
        rw [List.replicate_succ, List.foldl_cons]
        have hs : dropEncNatStep (false, (k, [])) true = (false, (k + 1, [])) := rfl
        rw [hs, ih (k + 1)]; congr 2; omega
  have htail : ∀ (ts : List Bool) (n : ℕ) (acc : List Bool),
      ts.foldl dropEncNatStep (true, (n, acc)) = (true, (n, ts.reverse ++ acc)) := by
    intro ts
    induction ts with
    | nil => intro n acc; simp
    | cons b ts ih =>
        intro n acc
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        have hs : dropEncNatStep (true, (n, acc)) b = (true, (n, b :: acc)) := rfl
        rw [hs, ih n (b :: acc)]
  unfold splitEncNat encNat
  simp only [List.append_assoc, List.singleton_append, List.foldl_append]
  rw [hrep W 0, Nat.zero_add]
  have hfalse : ([false] : List Bool).foldl dropEncNatStep (false, (W, [])) = (true, (W, [])) := rfl
  rw [List.foldl_cons, show dropEncNatStep (false, (W, [])) false = (true, (W, [])) from rfl, htail]
  simp

def decBinStep (st : ℕ × (List Bool × List Bool)) (b : Bool) : ℕ × (List Bool × List Bool) :=
  if st.1 = 0 then if b then (1, st.2) else (2, st.2)
  else if st.1 = 1 then (0, (b :: st.2.1, st.2.2))
  else if st.1 = 2 then (3, st.2)
  else (3, (st.2.1, b :: st.2.2))

@[fun_prop] theorem decBinStep_poly :
    Poly (fun x : (ℕ × (List Bool × List Bool)) × Bool => decBinStep x.1 x.2) := by
  unfold decBinStep; fun_prop

noncomputable def decBinFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (List Bool × List Bool))))
      (enc (α := ℕ × (List Bool × List Bool)))
      (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl decBinStep x.2) := by
  refine PolyProgram.listFoldLinear decBinStep_poly.program false 4 (fun st b => ?_)
  change (enc (decBinStep st b)).length ≤ (enc st).length + 4 * (2 * (enc b).length + 1)
  have hb : (enc b).length = 1 := rfl
  have h01 : (0 : ℕ).bits.length ≤ 2 := by decide
  have h11 : (1 : ℕ).bits.length ≤ 2 := by decide
  have h21 : (2 : ℕ).bits.length ≤ 2 := by decide
  have h31 : (3 : ℕ).bits.length ≤ 2 := by decide
  by_cases h0 : st.1 = 0
  · cases b <;> simp [decBinStep, h0, enc, Coding.encode, encodePair_length, encodeBool] <;> omega
  · by_cases h1 : st.1 = 1
    · simp [decBinStep, h0, h1, enc, Coding.encode, encodePair_length, EncodedList.cons_length, encodeBool]; omega
    · by_cases h2 : st.1 = 2
      · simp [decBinStep, h0, h1, h2, enc, Coding.encode, encodePair_length, encodeBool]; omega
      · simp [decBinStep, h0, h1, h2, enc, Coding.encode, encodePair_length, EncodedList.cons_length, encodeBool]; omega

@[fun_prop] theorem decBinFold_poly :
    Poly (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl decBinStep x.2) :=
  ⟨decBinFoldProg⟩

@[fun_prop] theorem decBinFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (List Bool × List Bool)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl decBinStep (init x)) :=
  Poly.comp decBinFold_poly (Poly.pair hxs hinit)

def splitEncBin (xs : List Bool) : ℕ × List Bool :=
  let r := xs.foldl decBinStep (0, ([], []))
  (Word.value r.2.1.reverse, r.2.2.reverse)

@[fun_prop] theorem splitEncBin_poly : Poly splitEncBin := by
  unfold splitEncBin; fun_prop

lemma splitEncBin_encBin_append (m : ℕ) (tail : List Bool) :
    splitEncBin (LocalHamiltonian.encBin m ++ tail) = (m, tail) := by
  have hbits : ∀ (bs acc : List Bool),
      (bs.flatMap (fun β => [true, β])).foldl decBinStep (0, (acc, [])) =
        (0, (bs.reverse ++ acc, [])) := by
    intro bs
    induction bs with
    | nil => intro acc; simp
    | cons b bs ih =>
        intro acc
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        have hs : decBinStep (decBinStep (0, (acc, [])) true) b = (0, (b :: acc, [])) := rfl
        rw [hs, ih (b :: acc)]
  have htail : ∀ (ts a1 a2 : List Bool),
      ts.foldl decBinStep (3, (a1, a2)) = (3, (a1, ts.reverse ++ a2)) := by
    intro ts
    induction ts with
    | nil => intro a1 a2; simp
    | cons b ts ih =>
        intro a1 a2
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        have hs : decBinStep (3, (a1, a2)) b = (3, (a1, b :: a2)) := rfl
        rw [hs, ih a1 (b :: a2)]
  unfold splitEncBin LocalHamiltonian.encBin
  simp only [List.append_assoc, List.foldl_append]
  rw [hbits m.bits [], List.append_nil]
  have hend : ([false, false] : List Bool).foldl decBinStep (0, (m.bits.reverse, [])) =
      (3, (m.bits.reverse, [])) := rfl
  rw [hend, htail]
  simp [Word.value_bits]


end Part5_Parsers

section Part5_Math

open GL2QFT_QftModN_Aux GL2QFT_QftModN_SK GL2QFT_QftModN_SK.GL2QFT_SK_Sec1 GL2QFT_QftModN_SK.GL2QFT_SK_Sec2
  GL2QFT_QftModN_SK.GL2QFT_SK_Sec3 GL2QFT_QftModN_SK.GL2QFT_SK_Sec4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

def projUnit2P (x : ℤ × (ℤ × ℕ)) : QuatZP :=
  let w := x.1; let z := x.2.1; let D : ℤ := (x.2.2 : ℤ)
  if 0 ≤ w then
    let u := D + w
    let numW := u * u - z * z
    let numZ := 2 * z * u
    let den := (u * u + z * z).natAbs
    if den = 0 then quatZOneP else (((numW, 0), (0, numZ)), den)
  else
    let u := D - w
    let numW := z * z - u * u
    let numZ := 2 * z * u
    let den := (u * u + z * z).natAbs
    if den = 0 then quatZOneP else (((numW, 0), (0, numZ)), den)

@[fun_prop] theorem projUnit2P_poly : Poly projUnit2P := by
  unfold projUnit2P; fun_prop

@[fun_prop] theorem projUnit2P_poly_comp {α : Type} [Coding α]
    {w z : α → ℤ} {D : α → ℕ} (hw : Poly w) (hz : Poly z) (hD : Poly D) :
    Poly (fun x => projUnit2P (w x, (z x, D x))) :=
  Poly.comp projUnit2P_poly (Poly.pair hw (Poly.pair hz hD))

lemma projUnit2P_denom_pos (x : ℤ × (ℤ × ℕ)) : 0 < (projUnit2P x).2 := by
  dsimp only [projUnit2P]
  split_ifs <;> simp [quatZOneP] <;> omega

lemma projUnit2P_normSq (x : ℤ × (ℤ × ℕ)) :
    quatNormSq (quatZVal (projUnit2P x)) = 1 := by
  rcases x with ⟨w, ⟨z, D⟩⟩
  dsimp only [projUnit2P]
  split_ifs with hw hden hden
  · simp [quatZOneP, quatZVal, quatNormSq]
  · have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg D
    have hpos : (0 : ℝ) < (((D : ℤ) + w) * ((D : ℤ) + w) + z * z : ℤ) := by
      have hnn : (0 : ℤ) ≤ ((D : ℤ) + w) * ((D : ℤ) + w) + z * z := by nlinarith
      have hne : ((D : ℤ) + w) * ((D : ℤ) + w) + z * z ≠ 0 := fun h => hden (by simp [h])
      exact_mod_cast lt_of_le_of_ne hnn (Ne.symm hne)
    have hnat : ((((D : ℤ) + w) * ((D : ℤ) + w) + z * z).natAbs : ℝ) =
        (((D : ℤ) + w) * ((D : ℤ) + w) + z * z : ℤ) := by
      have hnn : (0 : ℤ) ≤ ((D : ℤ) + w) * ((D : ℤ) + w) + z * z := by nlinarith
      exact congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hnn)
    simp only [quatZVal, quatNormSq, hnat]
    field_simp [hpos.ne']
    push_cast; ring
  · simp [quatZOneP, quatZVal, quatNormSq]
  · have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg D
    have hpos : (0 : ℝ) < (((D : ℤ) - w) * ((D : ℤ) - w) + z * z : ℤ) := by
      have hnn : (0 : ℤ) ≤ ((D : ℤ) - w) * ((D : ℤ) - w) + z * z := by nlinarith
      have hne : ((D : ℤ) - w) * ((D : ℤ) - w) + z * z ≠ 0 := fun h => hden (by simp [h])
      exact_mod_cast lt_of_le_of_ne hnn (Ne.symm hne)
    have hnat : ((((D : ℤ) - w) * ((D : ℤ) - w) + z * z).natAbs : ℝ) =
        (((D : ℤ) - w) * ((D : ℤ) - w) + z * z : ℤ) := by
      have hnn : (0 : ℤ) ≤ ((D : ℤ) - w) * ((D : ℤ) - w) + z * z := by nlinarith
      exact congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hnn)
    simp only [quatZVal, quatNormSq, hnat]
    field_simp [hpos.ne']
    push_cast; ring

lemma projUnit2P_bits (w z : ℤ) (P2 B : ℕ) (hB : 1 ≤ B) (hP2 : P2 ≤ 2 ^ B)
    (hw : w.natAbs ≤ P2) (hz : z.natAbs ≤ P2) :
    quatZBitsOk (2 * B + 4, projUnit2P (w, (z, P2))) = true := by
  have hw2 : w.natAbs ≤ 2 ^ B := hw.trans hP2
  have hz2 : z.natAbs ≤ 2 ^ B := hz.trans hP2
  have h2pow : (2 : ℕ) ^ B * (2 : ℕ) ^ B = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
  have hbnd : ∀ n : ℕ, n < 2 ^ (2 * B + 4) → n.bits.length ≤ 2 * B + 4 :=
    fun n hn => bits_len_le_of_lt n (2 * B + 4) hn
  have hpow4 : (16 : ℕ) * 2 ^ (2 * B) = 2 ^ (2 * B + 4) := by rw [pow_add, mul_comm]; norm_num
  dsimp only [projUnit2P]
  split_ifs with hsign hden hden
  · simp [quatZBitsOk, quatZOneP]
  · have hu : ((P2 : ℤ) + w).natAbs ≤ 2 * 2 ^ B := by omega
    have hu2 : (((P2 : ℤ) + w) * ((P2 : ℤ) + w)).natAbs ≤ 4 * 2 ^ (2 * B) := by
      rw [Int.natAbs_mul]
      calc ((P2 : ℤ) + w).natAbs * ((P2 : ℤ) + w).natAbs ≤ (2 * 2 ^ B) * (2 * 2 ^ B) := Nat.mul_le_mul hu hu
        _ = 4 * (2 ^ B * 2 ^ B) := by ring
        _ = 4 * 2 ^ (2 * B) := by rw [h2pow]
    have hzsq : (z * z).natAbs ≤ 2 ^ (2 * B) := by
      rw [Int.natAbs_mul]
      calc z.natAbs * z.natAbs ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hz2 hz2
        _ = 2 ^ (2 * B) := h2pow
    have hnumW : (((P2 : ℤ) + w) * ((P2 : ℤ) + w) - z * z).natAbs < 2 ^ (2 * B + 4) := by
      have : (((P2 : ℤ) + w) * ((P2 : ℤ) + w) - z * z).natAbs ≤
          (((P2 : ℤ) + w) * ((P2 : ℤ) + w)).natAbs + (z * z).natAbs := Int.natAbs_sub_le _ _
      omega
    have hnumZ : (2 * z * ((P2 : ℤ) + w)).natAbs < 2 ^ (2 * B + 4) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl]
      have hm : 2 * z.natAbs * ((P2 : ℤ) + w).natAbs ≤ 2 * 2 ^ B * (2 * 2 ^ B) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz2) hu
      calc 2 * z.natAbs * ((P2 : ℤ) + w).natAbs ≤ 2 * 2 ^ B * (2 * 2 ^ B) := hm
        _ = 4 * (2 ^ B * 2 ^ B) := by ring
        _ = 4 * 2 ^ (2 * B) := by rw [h2pow]
        _ < 2 ^ (2 * B + 4) := by
          have hp : 1 ≤ 2 ^ (2 * B) := Nat.one_le_pow _ _ (by decide)
          omega
    have hden_lt : (((P2 : ℤ) + w) * ((P2 : ℤ) + w) + z * z).natAbs < 2 ^ (2 * B + 4) := by
      have : (((P2 : ℤ) + w) * ((P2 : ℤ) + w) + z * z).natAbs ≤
          (((P2 : ℤ) + w) * ((P2 : ℤ) + w)).natAbs + (z * z).natAbs := Int.natAbs_add_le _ _
      omega
    simp [quatZBitsOk, hbnd _ hnumW, hbnd _ hnumZ, hbnd _ hden_lt]
  · simp [quatZBitsOk, quatZOneP]
  · have hu : ((P2 : ℤ) - w).natAbs ≤ 2 * 2 ^ B := by omega
    have hu2 : (((P2 : ℤ) - w) * ((P2 : ℤ) - w)).natAbs ≤ 4 * 2 ^ (2 * B) := by
      rw [Int.natAbs_mul]
      calc ((P2 : ℤ) - w).natAbs * ((P2 : ℤ) - w).natAbs ≤ (2 * 2 ^ B) * (2 * 2 ^ B) := Nat.mul_le_mul hu hu
        _ = 4 * (2 ^ B * 2 ^ B) := by ring
        _ = 4 * 2 ^ (2 * B) := by rw [h2pow]
    have hzsq : (z * z).natAbs ≤ 2 ^ (2 * B) := by
      rw [Int.natAbs_mul]
      calc z.natAbs * z.natAbs ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hz2 hz2
        _ = 2 ^ (2 * B) := h2pow
    have hnumW : (z * z - ((P2 : ℤ) - w) * ((P2 : ℤ) - w)).natAbs < 2 ^ (2 * B + 4) := by
      have : (z * z - ((P2 : ℤ) - w) * ((P2 : ℤ) - w)).natAbs ≤
          (z * z).natAbs + (((P2 : ℤ) - w) * ((P2 : ℤ) - w)).natAbs := Int.natAbs_sub_le _ _
      omega
    have hnumZ : (2 * z * ((P2 : ℤ) - w)).natAbs < 2 ^ (2 * B + 4) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl]
      have hm : 2 * z.natAbs * ((P2 : ℤ) - w).natAbs ≤ 2 * 2 ^ B * (2 * 2 ^ B) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz2) hu
      calc 2 * z.natAbs * ((P2 : ℤ) - w).natAbs ≤ 2 * 2 ^ B * (2 * 2 ^ B) := hm
        _ = 4 * (2 ^ B * 2 ^ B) := by ring
        _ = 4 * 2 ^ (2 * B) := by rw [h2pow]
        _ < 2 ^ (2 * B + 4) := by
          have hp : 1 ≤ 2 ^ (2 * B) := Nat.one_le_pow _ _ (by decide)
          omega
    have hden_lt : (((P2 : ℤ) - w) * ((P2 : ℤ) - w) + z * z).natAbs < 2 ^ (2 * B + 4) := by
      have : (((P2 : ℤ) - w) * ((P2 : ℤ) - w) + z * z).natAbs ≤
          (((P2 : ℤ) - w) * ((P2 : ℤ) - w)).natAbs + (z * z).natAbs := Int.natAbs_add_le _ _
      omega
    simp [quatZBitsOk, hbnd _ hnumW, hbnd _ hnumZ, hbnd _ hden_lt]

lemma toFin2_zRotMat (w z : ℝ) : toFin2 (zRotMat w z) = quatMat ⟨w, 0, 0, z⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toFin2, fqEquiv, bEquiv, q1Equiv, zRotMat, mat1, quatMat, mul_comm Complex.I]

lemma projUnit2P_err {w z : ℝ} (hwz : w ^ 2 + z ^ 2 = 1) (wn zn : ℤ) (P2 : ℕ) (hP2 : 0 < P2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hwn_bnd : wn.natAbs ≤ P2) (hzn_bnd : zn.natAbs ≤ P2)
    (hwe : |(wn : ℝ) / P2 - w| ≤ δ) (hze : |(zn : ℝ) / P2 - z| ≤ δ) :
    let q := projUnit2P (wn, (zn, P2))
    specNorm (quatMat (quatZVal q) - toFin2 (zRotMat w z)) ≤ 14 * δ := by
  dsimp only
  set q := projUnit2P (wn, (zn, P2))
  have hP2_pos : (0 : ℝ) < P2 := by exact_mod_cast hP2
  set w0 : ℝ := (wn : ℝ) / P2
  set z0 : ℝ := (zn : ℝ) / P2
  have hw0_abs : |w0| ≤ 1 := by
    rw [abs_div, abs_of_pos hP2_pos, div_le_one hP2_pos]
    have : -(P2 : ℤ) ≤ wn ∧ wn ≤ (P2 : ℤ) := by omega
    rw [abs_le]; constructor <;> exact_mod_cast (by linarith : _)
  have hz0_abs : |z0| ≤ 1 := by
    rw [abs_div, abs_of_pos hP2_pos, div_le_one hP2_pos]
    have : -(P2 : ℤ) ≤ zn ∧ zn ≤ (P2 : ℤ) := by omega
    rw [abs_le]; constructor <;> exact_mod_cast (by linarith : _)
  have hw_abs : |w| ≤ 1 := by
    have : |w| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg w]
  have hz_abs : |z| ≤ 1 := by
    have : |z| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg z]
  have hnorm_diff : |1 - (w0 ^ 2 + z0 ^ 2)| ≤ 4 * δ := by
    have heq : 1 - (w0 ^ 2 + z0 ^ 2) = (w - w0) * (w + w0) + (z - z0) * (z + z0) := by
      rw [← hwz]; ring
    rw [heq]
    have h1 : |(w - w0) * (w + w0)| ≤ 2 * δ := by
      rw [abs_mul, abs_sub_comm]
      have ha : |w + w0| ≤ 2 := (abs_add_le w w0).trans (by linarith)
      exact mul_le_mul hwe ha (abs_nonneg _) hδ |>.trans (by linarith)
    have h2 : |(z - z0) * (z + z0)| ≤ 2 * δ := by
      rw [abs_mul, abs_sub_comm]
      have ha : |z + z0| ≤ 2 := (abs_add_le z z0).trans (by linarith)
      exact mul_le_mul hze ha (abs_nonneg _) hδ |>.trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have hcoords : |(quatZVal q).w - w0| ≤ 8 * δ ∧ |(quatZVal q).z - z0| ≤ 4 * δ ∧
      (quatZVal q).x = 0 ∧ (quatZVal q).y = 0 := by
    dsimp only [q, projUnit2P]
    split_ifs with hwn_nn hden hden
    · have h0 : (0 : ℤ) < (P2 : ℤ) + wn := by omega
      have hpos : (0 : ℤ) < ((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn := by nlinarith
      exact absurd hden (Int.natAbs_ne_zero.mpr (by omega))
    · have hden_pos : (0 : ℝ) < (((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn : ℤ) := by
        have : (0 : ℤ) ≤ ((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn := by nlinarith
        have hne : ((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn ≠ 0 := fun h => hden (by simp [h])
        exact_mod_cast lt_of_le_of_ne this (Ne.symm hne)
      have hnat : ((((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn).natAbs : ℝ) =
          (((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn : ℤ) := by
        have hnn : (0 : ℤ) ≤ ((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn := by nlinarith
        exact congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hnn)
      have hw0_nn : 0 ≤ w0 := div_nonneg (by exact_mod_cast hwn_nn) hP2_pos.le
      have hu_ge : 1 ≤ 1 + w0 := by linarith
      have hu_le : 1 + w0 ≤ 2 := by linarith [abs_le.mp hw0_abs]
      have hden_ge : 1 ≤ (1 + w0) ^ 2 + z0 ^ 2 := by nlinarith
      have hden_ne : (1 + (wn : ℝ) / P2) ^ 2 + ((zn : ℝ) / P2) ^ 2 ≠ 0 := by
        dsimp [w0, z0] at hden_ge; linarith
      have hdw : (((((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) - zn * zn : ℤ) : ℝ) /
            ((((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn).natAbs : ℝ)) - w0 =
          ((1 + w0) * (1 - (w0 ^ 2 + z0 ^ 2))) / ((1 + w0) ^ 2 + z0 ^ 2) := by
        rw [hnat]; dsimp only [w0, z0]; push_cast
        field_simp [hP2_pos.ne', hden_ne]; ring
      have hdz : (((2 * zn * ((P2 : ℤ) + wn) : ℤ) : ℝ) /
            ((((P2 : ℤ) + wn) * ((P2 : ℤ) + wn) + zn * zn).natAbs : ℝ)) - z0 =
          (z0 * (1 - (w0 ^ 2 + z0 ^ 2))) / ((1 + w0) ^ 2 + z0 ^ 2) := by
        rw [hnat]; dsimp only [w0, z0]; push_cast
        field_simp [hP2_pos.ne', hden_ne]; ring
      refine ⟨?_, ?_, by simp [quatZVal], by simp [quatZVal]⟩
      · simp only [quatZVal]
        rw [hdw, abs_div, abs_mul, abs_of_pos (show 0 < (1 + w0) ^ 2 + z0 ^ 2 by linarith [hden_ge]),
          abs_of_nonneg (show 0 ≤ 1 + w0 by linarith [hu_ge])]
        have hm := mul_le_mul hu_le hnorm_diff (abs_nonneg _) (by positivity)
        exact (div_le_self (by positivity) hden_ge).trans (hm.trans_eq (by ring))
      · simp only [quatZVal]
        rw [hdz, abs_div, abs_mul, abs_of_pos (show 0 < (1 + w0) ^ 2 + z0 ^ 2 by linarith [hden_ge])]
        have hm := mul_le_mul hz0_abs hnorm_diff (abs_nonneg _) (by positivity)
        exact (div_le_self (by positivity) hden_ge).trans (hm.trans_eq (by ring))
    · have h0 : (0 : ℤ) < (P2 : ℤ) - wn := by omega
      have hpos : (0 : ℤ) < ((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn := by nlinarith
      exact absurd hden (Int.natAbs_ne_zero.mpr (by omega))
    · have hden_pos' : ((↑P2 - (wn : ℝ)) ^ 2 + (zn : ℝ) ^ 2) ≠ 0 := by
        have hpos : (0 : ℤ) < ((P2 : ℤ) - wn) ^ 2 + zn ^ 2 := by
          have h0 : (0 : ℤ) < (P2 : ℤ) - wn := by omega
          nlinarith
        exact_mod_cast hpos.ne'
      have hnat : ((((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn).natAbs : ℝ) =
          (((P2 : ℤ) - wn) ^ 2 + zn ^ 2 : ℤ) := by
        have hnn : (0 : ℤ) ≤ ((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn := by nlinarith
        rw [show ((((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn).natAbs : ℝ) =
            (((((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn).natAbs : ℤ) : ℝ) from rfl,
          Int.natAbs_of_nonneg hnn]
        push_cast; ring
      have hw0_neg : w0 < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (lt_of_not_ge hwn_nn)) hP2_pos
      have hu_ge : 1 ≤ 1 - w0 := by linarith
      have hu_le : 1 - w0 ≤ 2 := by linarith [abs_le.mp hw0_abs]
      have hden_ge : 1 ≤ (1 - w0) ^ 2 + z0 ^ 2 := by nlinarith
      have hden_r : (1 - w0) ^ 2 + z0 ^ 2 = (((P2 : ℝ) - wn) ^ 2 + (zn : ℝ) ^ 2) / (P2 : ℝ) ^ 2 := by
        dsimp [w0, z0]; field_simp [hP2_pos.ne']
      have hdw : (((zn * zn - ((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) : ℤ) : ℝ) /
            ((((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn).natAbs : ℝ)) - w0 =
          ((w0 - 1) * (1 - (w0 ^ 2 + z0 ^ 2))) / ((1 - w0) ^ 2 + z0 ^ 2) := by
        rw [hnat, hden_r]; dsimp only [w0, z0]; push_cast
        field_simp [hP2_pos.ne', hden_pos'] <;> ring
      have hdz : (((2 * zn * ((P2 : ℤ) - wn) : ℤ) : ℝ) /
            ((((P2 : ℤ) - wn) * ((P2 : ℤ) - wn) + zn * zn).natAbs : ℝ)) - z0 =
          (z0 * (1 - (w0 ^ 2 + z0 ^ 2))) / ((1 - w0) ^ 2 + z0 ^ 2) := by
        rw [hnat, hden_r]; dsimp only [w0, z0]; push_cast
        field_simp [hP2_pos.ne', hden_pos'] <;> ring
      refine ⟨?_, ?_, by simp [quatZVal], by simp [quatZVal]⟩
      · simp only [quatZVal]
        rw [hdw, abs_div, abs_mul, abs_of_pos (show 0 < (1 - w0) ^ 2 + z0 ^ 2 by linarith [hden_ge])]
        have hwm : |w0 - 1| ≤ 2 := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu_ge])]; exact hu_le
        have hm := mul_le_mul hwm hnorm_diff (abs_nonneg _) (by positivity)
        exact (div_le_self (by positivity) hden_ge).trans (hm.trans_eq (by ring))
      · simp only [quatZVal]
        rw [hdz, abs_div, abs_mul, abs_of_pos (show 0 < (1 - w0) ^ 2 + z0 ^ 2 by linarith [hden_ge])]
        have hm := mul_le_mul hz0_abs hnorm_diff (abs_nonneg _) (by positivity)
        exact (div_le_self (by positivity) hden_ge).trans (hm.trans_eq (by ring))
  have hw_tot : |(quatZVal q).w - w| ≤ 9 * δ := by
    calc |(quatZVal q).w - w|
        = |((quatZVal q).w - w0) + (w0 - w)| := by ring_nf
      _ ≤ |(quatZVal q).w - w0| + |w0 - w| := abs_add_le _ _
      _ ≤ 8 * δ + δ := add_le_add hcoords.1 hwe
      _ = 9 * δ := by ring
  have hz_tot : |(quatZVal q).z - z| ≤ 5 * δ := by
    calc |(quatZVal q).z - z|
        = |((quatZVal q).z - z0) + (z0 - z)| := by ring_nf
      _ ≤ |(quatZVal q).z - z0| + |z0 - z| := abs_add_le _ _
      _ ≤ 4 * δ + δ := add_le_add hcoords.2.1 hze
      _ = 5 * δ := by ring
  rw [toFin2_zRotMat, ← quatMat_sub, specNorm_quatMat]
  have hnsq : quatNormSq (quatSub (quatZVal q) ⟨w, 0, 0, z⟩) ≤ (14 * δ) ^ 2 := by
    simp only [quatNormSq, quatSub, hcoords.2.2.1, hcoords.2.2.2, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    have h1 : ((quatZVal q).w - w) ^ 2 ≤ (9 * δ) ^ 2 := by
      rw [← sq_abs ((quatZVal q).w - w)]; exact pow_le_pow_left₀ (abs_nonneg _) hw_tot 2
    have h2 : ((quatZVal q).z - z) ^ 2 ≤ (5 * δ) ^ 2 := by
      rw [← sq_abs ((quatZVal q).z - z)]; exact pow_le_pow_left₀ (abs_nonneg _) hz_tot 2
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hnsq⟩

lemma zRotMat_skCompileOne (cap : List Bool) (k_sk : ℕ) (q : QuatZP) (w z δ : ℝ)
    (hcap_ge : (k_sk + 8 + C₀) ^ 4 * (20 * B₀ + 20 * l₀ + 1000) ≤ cap.length)
    (h2l0_cap : 2 * l₀ ≤ cap.length)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (hqbits : quatZBitsOk (10 * cap.length + 1000, q) = true)
    (hq_err : specNorm (quatMat (quatZVal q) - toFin2 (zRotMat w z)) ≤ δ) :
    let ws := skCompileOne pow2S0 B₀ qNetP cap (n_of_k (k_sk + 4)) q
    (wordToCirc ws).length ≤ 50 * l₀ * (k_sk + 8 + C₀) ^ 4 ∧
    specNorm (circUnitary (wordToCirc ws) - zRotMat w z) ≤ δ + (1 / 2 : ℝ) ^ (k_sk + 8) := by
  have hspec := skCompileOne_spec cap k_sk q hcap_ge h2l0_cap hqD hqnorm hqbits
  dsimp only at hspec ⊢
  obtain ⟨hwlen, _, hop⟩ := hspec
  have h5n := (n_of_k_spec (k_sk + 4)).2.1
  rw [show k_sk + 4 + 4 + C₀ = k_sk + 8 + C₀ by omega] at h5n
  refine ⟨?_, ?_⟩
  · calc (wordToCirc (skCompileOne pow2S0 B₀ qNetP cap (n_of_k (k_sk + 4)) q)).length
        ≤ 10 * (skCompileOne pow2S0 B₀ qNetP cap (n_of_k (k_sk + 4)) q).length := wordToCirc_len_le _
      _ ≤ 10 * (5 ^ n_of_k (k_sk + 4) * l₀) := Nat.mul_le_mul_left 10 hwlen
      _ ≤ 10 * (5 * (k_sk + 8 + C₀) ^ 4 * l₀) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right l₀ h5n)
      _ = 50 * l₀ * (k_sk + 8 + C₀) ^ 4 := by ring
  · set ws := skCompileOne pow2S0 B₀ qNetP cap (n_of_k (k_sk + 4)) q
    have hsub : circUnitary (wordToCirc ws) - zRotMat w z =
        (toFin2 (circUnitary (wordToCirc ws)) - toFin2 (zRotMat w z)).submatrix fqEquiv.symm fqEquiv.symm := by
      ext i j; simp [toFin2, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    have hsn1 : specNorm (circUnitary (wordToCirc ws) - zRotMat w z) ≤
        specNorm (toFin2 (circUnitary (wordToCirc ws)) - toFin2 (zRotMat w z)) := by
      rw [hsub]; exact specNorm_submatrix_equiv _ fqEquiv.symm
    have hfin2 : toFin2 (circUnitary (wordToCirc ws)) = (seqUnitary (toSUList ws)).1 :=
      seqUnitary_toSUList_eq ws
    have htri : specNorm ((seqUnitary (toSUList ws)).1 - toFin2 (zRotMat w z)) ≤
        specNorm ((seqUnitary (toSUList ws)).1 - quatMat (quatZVal q)) +
        specNorm (quatMat (quatZVal q) - toFin2 (zRotMat w z)) := by
      have hde : (seqUnitary (toSUList ws)).1 - toFin2 (zRotMat w z) =
          ((seqUnitary (toSUList ws)).1 - quatMat (quatZVal q)) +
          (quatMat (quatZVal q) - toFin2 (zRotMat w z)) := by abel
      rw [hde]; exact norm_add_le _ _
    have hop' : specNorm ((seqUnitary (toSUList ws)).1 - quatMat (quatZVal q)) ≤ (1 / 2 : ℝ) ^ (k_sk + 8) := by
      change opDist (seqUnitary (toSUList ws)) (quatSU (quatZVal q) hqnorm) ≤ _
      rw [opDist_symm]; exact hop.le
    rw [hfin2] at hsn1
    linarith

def rotStep (st : ℕ × (List (ℤ × ℤ) × ℕ)) (_ : Bool) : ℕ × (List (ℤ × ℤ) × ℕ) :=
  let P2 := st.1; let acc := st.2.1; let C := st.2.2
  if C ≤ P2 then
    let C' := sqrtNat ((P2 + C) * (P2 / 2))
    let S' := sqrtNat ((P2 - C) * (P2 / 2))
    (P2, (((C' : ℤ), (S' : ℤ)) :: acc, C'))
  else st

@[fun_prop] theorem rotStep_poly :
    Poly (fun x : (ℕ × (List (ℤ × ℤ) × ℕ)) × Bool => rotStep x.1 x.2) := by
  unfold rotStep; fun_prop

private lemma sqrtNat_mul_half_le (P2 A : ℕ) (hA : A ≤ 2 * P2) :
    sqrtNat (A * (P2 / 2)) ≤ P2 := by
  rw [sqrtNat_eq]
  have hns : Nat.sqrt (A * (P2 / 2)) * Nat.sqrt (A * (P2 / 2)) ≤ A * (P2 / 2) := Nat.sqrt_le _
  have h1 : P2 / 2 * 2 ≤ P2 := Nat.div_mul_le_self P2 2
  have hmul : A * (P2 / 2) ≤ P2 * P2 := by
    calc A * (P2 / 2) ≤ (2 * P2) * (P2 / 2) := Nat.mul_le_mul_right _ hA
      _ = P2 * (2 * (P2 / 2)) := by ring
      _ ≤ P2 * P2 := Nat.mul_le_mul_left P2 (by omega)
  by_contra hgt
  have hge : P2 + 1 ≤ Nat.sqrt (A * (P2 / 2)) := by omega
  nlinarith

noncomputable def rotFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (List (ℤ × ℤ) × ℕ))))
      (enc (α := ℕ × (List (ℤ × ℤ) × ℕ)))
      (fun x : List Bool × (ℕ × (List (ℤ × ℤ) × ℕ)) => x.1.foldl rotStep x.2) := by
  refine PolyProgram.listFold rotStep_poly.program false (30 * X ^ 2 + 120 * X + 100) (fun as st pre _ he => ?_)
  have hinv : ∀ (ls : List Bool) (s : ℕ × (List (ℤ × ℤ) × ℕ)),
      s.2.2 ≤ s.1 →
      (ls.foldl rotStep s).1 = s.1 ∧
      (ls.foldl rotStep s).2.2 ≤ s.1 ∧
      (ls.foldl rotStep s).2.1.length ≤ s.2.1.length + ls.length ∧
      (∀ p ∈ (ls.foldl rotStep s).2.1,
        (p ∈ s.2.1) ∨ (p.1.natAbs ≤ s.1 ∧ p.2.natAbs ≤ s.1)) := by
    intro ls
    induction ls with
    | nil => intro s hs; exact ⟨rfl, hs, by simp, fun _ h => Or.inl h⟩
    | cons b ls ih =>
        intro s hs
        simp only [List.foldl_cons, List.length_cons]
        have hstep_c : (rotStep s b).1 = s.1 := by dsimp [rotStep]; split_ifs <;> rfl
        have hC' : sqrtNat ((s.1 + s.2.2) * (s.1 / 2)) ≤ s.1 := sqrtNat_mul_half_le s.1 _ (by omega)
        have hS' : sqrtNat ((s.1 - s.2.2) * (s.1 / 2)) ≤ s.1 := sqrtNat_mul_half_le s.1 _ (by omega)
        have hstep_b : (rotStep s b).2.2 ≤ s.1 := by
          dsimp [rotStep]; rw [if_pos hs]; exact hC'
        obtain ⟨r1, r2, r3, r4⟩ := ih (rotStep s b) (hstep_c.symm ▸ hstep_b)
        refine ⟨r1.trans hstep_c, hstep_c ▸ r2, ?_, fun p hp => ?_⟩
        · have hl : (rotStep s b).2.1.length ≤ s.2.1.length + 1 := by
            dsimp [rotStep]; rw [if_pos hs]; simp
          omega
        · rcases r4 p hp with hp1 | hp2
          · dsimp only [rotStep] at hp1; rw [if_pos hs] at hp1
            rcases List.mem_cons.mp hp1 with rfl | hp_old
            · right; exact ⟨by simpa using hC', by simpa using hS'⟩
            · exact Or.inl hp_old
          · right; exact ⟨hstep_c ▸ hp2.1, hstep_c ▸ hp2.2⟩
  set L := (enc (as, st)).length
  have henc_pair : ∀ a b : ℤ, (enc (a, b)).length ≤ 2 * a.natAbs.bits.length + b.natAbs.bits.length + 10 := by
    intro a b; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]; omega
  have henc_list_le : ∀ (ls : List (ℤ × ℤ)) (B : ℕ),
      (∀ p ∈ ls, (enc p).length ≤ B) → (enc ls).length ≤ ls.length * (2 * B + 1) := by
    intro ls B hB
    induction ls with
    | nil => simp [enc, Coding.encode, encodeList]
    | cons p ps ih =>
        have h1 := hB p List.mem_cons_self
        have h2 : (encodeList (enc (α := ℤ × ℤ)) ps).length ≤ ps.length * (2 * B + 1) :=
          ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))
        simpa only [enc, Coding.encode, EncodedList.cons_length, List.length_cons] using
          calc 2 * (enc p).length + 1 + (encodeList (enc (α := ℤ × ℤ)) ps).length
              ≤ 2 * (enc p).length + 1 + ps.length * (2 * B + 1) := by omega
            _ ≤ 2 * B + 1 + ps.length * (2 * B + 1) := by omega
            _ = (ps.length + 1) * (2 * B + 1) := by ring
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le encodeBool as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have hst_len : (enc st).length ≤ L := by simp [L, enc, Coding.encode, encodePair_length]
  by_cases hC_le : st.2.2 ≤ st.1
  · obtain ⟨h1, h2, h3, h4⟩ := hinv pre st hC_le
    set res := pre.foldl rotStep st
    have helem : ∀ p ∈ res.2.1, (enc p).length ≤ 3 * (enc st).length + 10 := by
      intro p hp
      rcases h4 p hp with hp_old | hp_new
      · have hm := (EncodedList.member_length (enc (α := ℤ × ℤ)) st.2.1 p hp_old)
        have hst2 : (encodeList (enc (α := ℤ × ℤ)) st.2.1).length ≤ (enc st).length := by
          simp [enc, Coding.encode, encodePair_length]; omega
        omega
      · have h1m := NatBinary.length_mono hp_new.1
        have h2m := NatBinary.length_mono hp_new.2
        have hp1m : st.1.bits.length ≤ (enc st).length := by
          simp [enc, Coding.encode, encodePair_length]; omega
        exact (henc_pair p.1 p.2).trans (by omega)
    have hres_list := henc_list_le res.2.1 (3 * (enc st).length + 10) helem
    have hlen_st2 : st.2.1.length ≤ (enc st).length := by
      have := EncodedList.length_le (enc (α := ℤ × ℤ)) st.2.1
      have hst2 : (encodeList (enc (α := ℤ × ℤ)) st.2.1).length ≤ (enc st).length := by
        simp [enc, Coding.encode, encodePair_length]; omega
      exact this.trans hst2
    have hres_len : res.2.1.length ≤ 2 * L := by omega
    have hmul : res.2.1.length * (2 * (3 * (enc st).length + 10) + 1) ≤ 12 * L ^ 2 + 42 * L := by
      calc res.2.1.length * (2 * (3 * (enc st).length + 10) + 1)
          ≤ (2 * L) * (6 * L + 21) := Nat.mul_le_mul hres_len (by omega)
        _ = 12 * L ^ 2 + 42 * L := by ring
    have hC2_len : res.2.2.bits.length ≤ (enc st).length := by
      have := NatBinary.length_mono h2
      have hp1m : st.1.bits.length ≤ (enc st).length := by
        simp [enc, Coding.encode, encodePair_length]; omega
      omega
    have hr1_len : res.1.bits.length ≤ (enc st).length := by
      rw [h1]; simp [enc, Coding.encode, encodePair_length]; omega
    have hr1_len' : res.1.bits.length ≤ (enc st).length := hr1_len
    have hC2_len' : res.2.2.bits.length ≤ (enc st).length := hC2_len
    have hres_list' : (encodeList (enc (α := ℤ × ℤ)) res.2.1).length ≤
        12 * L ^ 2 + 42 * L :=
      hres_list.trans hmul
    change (encodePair Nat.bits (encodePair (encodeList (enc (α := ℤ × ℤ))) Nat.bits) res).length ≤
        (30 * X ^ 2 + 120 * X + 100).eval L
    simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
    have hl0 : (0 : ℕ) ≤ L ^ 2 := Nat.zero_le _
    omega
  · have hfix : ∀ (ls : List Bool), ls.foldl rotStep st = st := fun ls => by
      induction ls with
      | nil => rfl
      | cons b ls ih =>
          simp only [List.foldl_cons]
          have hs : rotStep st b = st := by dsimp [rotStep]; rw [if_neg hC_le]
          rw [hs, ih]
    rw [hfix pre]
    change (enc st).length ≤ (30 * X ^ 2 + 120 * X + 100).eval L
    simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
    omega

@[fun_prop] theorem rotFold_poly :
    Poly (fun x : List Bool × (ℕ × (List (ℤ × ℤ) × ℕ)) => x.1.foldl rotStep x.2) :=
  ⟨rotFoldProg⟩

@[fun_prop] theorem rotFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (List (ℤ × ℤ) × ℕ)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl rotStep (init x)) :=
  Poly.comp rotFold_poly (Poly.pair hxs hinit)

def rotTable (cap : List Bool) (P2 t : ℕ) : List (ℤ × ℤ) :=
  ((cap.take t).foldl rotStep (P2, ([(0, (P2 : ℤ)), (-(P2 : ℤ), 0)], 0))).2.1.reverse

@[fun_prop] theorem rotTable_poly :
    Poly (fun x : List Bool × (ℕ × ℕ) => rotTable x.1 x.2.1 x.2.2) := by
  unfold rotTable; fun_prop

lemma abs_sqrt_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have h2 : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
    calc |Real.sqrt a - Real.sqrt b| ^ 2
        = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := sq _
      _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      _ = |a - b| := by
          rw [show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring,
            Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact Real.le_sqrt_of_sq_le h2

lemma rotTable_spec (cap : List Bool) (H t : ℕ) (hH : 1 ≤ H) (ht_cap : t ≤ cap.length) :
    let P := 2 * H
    let P2 := 2 ^ P
    let tbl := rotTable cap P2 t
    tbl.length = t + 2 ∧
    ∀ j ≤ t + 1,
      let p := tbl[j]?.getD (0, 0)
      p.1.natAbs ≤ P2 ∧ p.2.natAbs ≤ P2 ∧
      |(p.1 : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ j)| ≤ 2 / (2 : ℝ) ^ H ∧
      |(p.2 : ℝ) / P2 - Real.sin (Real.pi / (2 : ℝ) ^ j)| ≤ 2 / (2 : ℝ) ^ H := by
  intro P P2
  have hP2_pos : (0 : ℝ) < P2 := by positivity
  have hP2_even : 2 ∣ P2 := ⟨2 ^ (P - 1), by
    have hp : 1 ≤ P := by omega
    calc P2 = 2 ^ ((P - 1) + 1) := by dsimp [P2]; congr 1; omega
      _ = 2 * 2 ^ (P - 1) := by rw [pow_succ, mul_comm]⟩
  have hhalf_real : ((P2 / 2 : ℕ) : ℝ) = (P2 : ℝ) / 2 := by
    rcases hP2_even with ⟨m, hm⟩
    rw [hm, Nat.mul_div_right _ (by decide)]; push_cast; ring
  have hstep_inv : ∀ (ls : List Bool) (acc : List (ℤ × ℤ)) (C : ℕ),
      2 ≤ acc.length →
      C ≤ P2 →
      |(C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (acc.length - 1))| ≤ 2 / (P2 : ℝ) →
      (∀ p ∈ acc, p.1.natAbs ≤ P2 ∧ p.2.natAbs ≤ P2) →
      (∀ k, 1 ≤ k → k ≤ acc.length →
        let idx := acc.length - k
        let p := acc[idx]?.getD ((0 : ℤ), (0 : ℤ))
        |(p.1 : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (k - 1))| ≤ 2 / (P2 : ℝ) ∧
        |(p.2 : ℝ) / P2 - Real.sin (Real.pi / (2 : ℝ) ^ (k - 1))| ≤ 2 / (2 : ℝ) ^ H) →
      acc[0]?.getD ((0 : ℤ), (0 : ℤ)) = ((C : ℤ), (acc[0]?.getD ((0 : ℤ), (0 : ℤ))).2) →
      let res := ls.foldl rotStep (P2, (acc, C))
      res.2.1.length = acc.length + ls.length ∧
      (∀ p ∈ res.2.1, p.1.natAbs ≤ P2 ∧ p.2.natAbs ≤ P2) ∧
      (∀ k, 1 ≤ k → k ≤ res.2.1.length →
        let idx := res.2.1.length - k
        let p := res.2.1[idx]?.getD ((0 : ℤ), (0 : ℤ))
        |(p.1 : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (k - 1))| ≤ 2 / (P2 : ℝ) ∧
        |(p.2 : ℝ) / P2 - Real.sin (Real.pi / (2 : ℝ) ^ (k - 1))| ≤ 2 / (2 : ℝ) ^ H) := by
    intro ls
    induction ls with
    | nil =>
        intro acc C _ _ _ hmem hk _
        exact ⟨by simp, hmem, hk⟩
    | cons b ls ih =>
        intro acc C hacc2 hC_le hC_err hmem hk _
        simp only [List.foldl_cons, List.length_cons]
        have hstep : rotStep (P2, (acc, C)) b =
            (P2, (((sqrtNat ((P2 + C) * (P2 / 2)) : ℤ), (sqrtNat ((P2 - C) * (P2 / 2)) : ℤ)) :: acc,
              sqrtNat ((P2 + C) * (P2 / 2)))) := by
          dsimp [rotStep]; rw [if_pos hC_le]
        rw [hstep]
        set C' := sqrtNat ((P2 + C) * (P2 / 2))
        set S' := sqrtNat ((P2 - C) * (P2 / 2))
        have hC'_le : C' ≤ P2 := sqrtNat_mul_half_le P2 _ (by omega)
        have hS'_le : S' ≤ P2 := sqrtNat_mul_half_le P2 _ (by omega)
        set j := acc.length
        have hj_pos : 2 ≤ j := hacc2
        have hjm1 : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
        have hcos_eq : Real.cos (Real.pi / (2 : ℝ) ^ j) =
            Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2) := by
          have hcos_nn : 0 ≤ Real.cos (Real.pi / (2 : ℝ) ^ j) := by
            apply Real.cos_nonneg_of_mem_Icc
            have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
            have hle : Real.pi / (2 : ℝ) ^ j ≤ Real.pi / 2 :=
              div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2ge2
            have h0 : 0 ≤ Real.pi / (2 : ℝ) ^ j := div_nonneg Real.pi_pos.le (by positivity)
            constructor <;> linarith [Real.pi_pos]
          have hsq : Real.cos (Real.pi / (2 : ℝ) ^ j) ^ 2 =
              (1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2 := by
            have h2m : Real.pi / (2 : ℝ) ^ (j - 1) = 2 * (Real.pi / (2 : ℝ) ^ j) := by
              conv_rhs => rw [← hjm1, pow_succ]
              field_simp
            rw [h2m, Real.cos_two_mul]; ring
          rw [← hsq, Real.sqrt_sq hcos_nn]
        have hsin_eq : Real.sin (Real.pi / (2 : ℝ) ^ j) =
            Real.sqrt ((1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2) := by
          have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 : ℝ) ^ j) := by
            apply Real.sin_nonneg_of_nonneg_of_le_pi
            · positivity
            · have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              exact div_le_self Real.pi_pos.le h2ge1
          have hsq : Real.sin (Real.pi / (2 : ℝ) ^ j) ^ 2 =
              (1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2 := by
            have h2m : Real.pi / (2 : ℝ) ^ (j - 1) = 2 * (Real.pi / (2 : ℝ) ^ j) := by
              conv_rhs => rw [← hjm1, pow_succ]
              field_simp
            rw [h2m, Real.cos_two_mul']
            linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 : ℝ) ^ j)]
          rw [← hsq, Real.sqrt_sq hsin_nn]
        have hC'_sqrt : |(C' : ℝ) / P2 - Real.sqrt ((1 + (C : ℝ) / P2) / 2)| ≤ 1 / (P2 : ℝ) := by
          have hlo : ((C' : ℝ) / P2) ^ 2 ≤ (1 + (C : ℝ) / P2) / 2 := by
            have hns := Nat.sqrt_le ((P2 + C) * (P2 / 2))
            rw [← sqrtNat_eq] at hns
            have hr : (C' : ℝ) ^ 2 ≤ ((P2 + C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ) := by
              have hnat : C' * C' ≤ (P2 + C) * (P2 / 2) := hns
              simpa [sq] using (by exact_mod_cast hnat : (C' : ℝ) * C' ≤ ((P2 + C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ))
            rw [hhalf_real] at hr; push_cast at hr
            rw [div_pow, div_le_iff₀ (sq_pos_of_pos hP2_pos)]
            calc (C' : ℝ) ^ 2 ≤ ((P2 : ℝ) + C) * (P2 / 2) := hr
              _ = (1 + (C : ℝ) / P2) / 2 * (P2 : ℝ) ^ 2 := by field_simp [hP2_pos.ne']
          have hhi : (1 + (C : ℝ) / P2) / 2 < (((C' : ℝ) + 1) / P2) ^ 2 := by
            have hlt := Nat.lt_succ_sqrt ((P2 + C) * (P2 / 2))
            rw [← sqrtNat_eq] at hlt
            have hr : ((P2 + C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ) < ((C' + 1 : ℕ) : ℝ) ^ 2 := by
              have hnat : (P2 + C) * (P2 / 2) < (C' + 1) * (C' + 1) := hlt
              simpa [sq] using (by exact_mod_cast hnat : ((P2 + C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ) < ((C' + 1 : ℕ) : ℝ) * ((C' + 1 : ℕ) : ℝ))
            rw [hhalf_real] at hr; push_cast at hr
            rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hP2_pos)]
            calc (1 + (C : ℝ) / P2) / 2 * (P2 : ℝ) ^ 2
                = ((P2 : ℝ) + C) * (P2 / 2) := by field_simp [hP2_pos.ne']
              _ < ((C' : ℝ) + 1) ^ 2 := hr
          have h1 : (C' : ℝ) / P2 ≤ Real.sqrt ((1 + (C : ℝ) / P2) / 2) :=
            Real.le_sqrt_of_sq_le hlo
          have h2 : Real.sqrt ((1 + (C : ℝ) / P2) / 2) < (C' : ℝ) / P2 + 1 / P2 := by
            rw [show (C' : ℝ) / P2 + 1 / P2 = ((C' : ℝ) + 1) / P2 by ring]
            exact (Real.sqrt_lt' (by positivity)).mpr hhi
          rw [abs_le]; constructor <;> linarith
        have hS'_sqrt : |(S' : ℝ) / P2 - Real.sqrt ((1 - (C : ℝ) / P2) / 2)| ≤ 1 / (P2 : ℝ) := by
          have hlo : ((S' : ℝ) / P2) ^ 2 ≤ (1 - (C : ℝ) / P2) / 2 := by
            have hns := Nat.sqrt_le ((P2 - C) * (P2 / 2))
            rw [← sqrtNat_eq] at hns
            have hr : (S' : ℝ) ^ 2 ≤ ((P2 - C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ) := by
              have hnat : S' * S' ≤ (P2 - C) * (P2 / 2) := hns
              simpa [sq] using (by exact_mod_cast hnat : (S' : ℝ) * S' ≤ ((P2 - C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ))
            rw [hhalf_real, Nat.cast_sub hC_le] at hr
            rw [div_pow, div_le_iff₀ (sq_pos_of_pos hP2_pos)]
            calc (S' : ℝ) ^ 2 ≤ ((P2 : ℝ) - C) * (P2 / 2) := hr
              _ = (1 - (C : ℝ) / P2) / 2 * (P2 : ℝ) ^ 2 := by field_simp [hP2_pos.ne']
          have hhi : (1 - (C : ℝ) / P2) / 2 < (((S' : ℝ) + 1) / P2) ^ 2 := by
            have hlt := Nat.lt_succ_sqrt ((P2 - C) * (P2 / 2))
            rw [← sqrtNat_eq] at hlt
            have hr : ((P2 - C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ) < ((S' + 1 : ℕ) : ℝ) ^ 2 := by
              have hnat : (P2 - C) * (P2 / 2) < (S' + 1) * (S' + 1) := hlt
              simpa [sq] using (by exact_mod_cast hnat : ((P2 - C : ℕ) : ℝ) * ((P2 / 2 : ℕ) : ℝ) < ((S' + 1 : ℕ) : ℝ) * ((S' + 1 : ℕ) : ℝ))
            rw [hhalf_real, Nat.cast_sub hC_le] at hr; push_cast at hr
            rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hP2_pos)]
            calc (1 - (C : ℝ) / P2) / 2 * (P2 : ℝ) ^ 2
                = ((P2 : ℝ) - C) * (P2 / 2) := by field_simp [hP2_pos.ne']
              _ < ((S' : ℝ) + 1) ^ 2 := hr
          have h1 : (S' : ℝ) / P2 ≤ Real.sqrt ((1 - (C : ℝ) / P2) / 2) :=
            Real.le_sqrt_of_sq_le hlo
          have h2 : Real.sqrt ((1 - (C : ℝ) / P2) / 2) < (S' : ℝ) / P2 + 1 / P2 := by
            rw [show (S' : ℝ) / P2 + 1 / P2 = ((S' : ℝ) + 1) / P2 by ring]
            exact (Real.sqrt_lt' (by positivity)).mpr hhi
          rw [abs_le]; constructor <;> linarith
        have hC'_err : |(C' : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ j)| ≤ 2 / (P2 : ℝ) := by
          have ha_ge : Real.sqrt (1 / 2) ≤ Real.sqrt ((1 + (C : ℝ) / P2) / 2) := by
            have : 0 ≤ (C : ℝ) / P2 := by positivity
            exact Real.sqrt_le_sqrt (by linarith)
          have hcos_j_nn : 0 ≤ Real.cos (Real.pi / (2 : ℝ) ^ (j - 1)) := by
            apply Real.cos_nonneg_of_mem_Icc
            have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hle : Real.pi / (2 : ℝ) ^ (j - 1) ≤ Real.pi / 2 :=
              div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2ge2
            have h0 : 0 ≤ Real.pi / (2 : ℝ) ^ (j - 1) := div_nonneg Real.pi_pos.le (by positivity)
            constructor <;> linarith [Real.pi_pos]
          have hb_ge : Real.sqrt (1 / 2) ≤ Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2) :=
            Real.sqrt_le_sqrt (by linarith)
          have hsum_ge : 1 ≤ Real.sqrt ((1 + (C : ℝ) / P2) / 2) +
              Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2) := by
            have hs2 : 1 ≤ 2 * Real.sqrt (1 / 2) := by
              have : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (1 / 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
              exact (sq_le_sq₀ (by norm_num) (by positivity)).mp this
            linarith
          have hdiff : |Real.sqrt ((1 + (C : ℝ) / P2) / 2) -
              Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)| ≤
              |(C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))| / 2 := by
            set A := Real.sqrt ((1 + (C : ℝ) / P2) / 2)
            set B := Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)
            have heq : A ^ 2 - B ^ 2 = ((C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2 := by
              dsimp [A, B]
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]; ring
            have hmul : |A - B| * (A + B) = |((C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2| := by
              rw [← abs_of_nonneg (by linarith : 0 ≤ A + B), ← abs_mul,
                show (A - B) * (A + B) = A ^ 2 - B ^ 2 by ring, heq]
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmul
            calc |A - B| ≤ |A - B| * (A + B) := le_mul_of_one_le_right (abs_nonneg _) hsum_ge
              _ = |(C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))| / 2 := hmul
          rw [hcos_eq]
          calc |(C' : ℝ) / P2 - Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)|
              ≤ |(C' : ℝ) / P2 - Real.sqrt ((1 + (C : ℝ) / P2) / 2)| +
                |Real.sqrt ((1 + (C : ℝ) / P2) / 2) - Real.sqrt ((1 + Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)| :=
                abs_sub_le _ _ _
            _ ≤ 1 / P2 + (2 / P2) / 2 := add_le_add hC'_sqrt (hdiff.trans (div_le_div_of_nonneg_right hC_err (by norm_num)))
            _ = 2 / P2 := by ring
        have hS'_err : |(S' : ℝ) / P2 - Real.sin (Real.pi / (2 : ℝ) ^ j)| ≤ 2 / (2 : ℝ) ^ H := by
          have ha_nn : 0 ≤ (1 - (C : ℝ) / P2) / 2 := by
            have : (C : ℝ) / P2 ≤ 1 := by rw [div_le_one hP2_pos]; exact_mod_cast hC_le
            linarith
          have hb_nn : 0 ≤ (1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2 := by
            have := Real.cos_le_one (Real.pi / (2 : ℝ) ^ (j - 1)); linarith
          have hdiff : |Real.sqrt ((1 - (C : ℝ) / P2) / 2) -
              Real.sqrt ((1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)| ≤ 1 / (2 : ℝ) ^ H := by
            have habs := abs_sqrt_sub_le _ _ ha_nn hb_nn
            have hsub : |(1 - (C : ℝ) / P2) / 2 - (1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2| ≤ 1 / P2 := by
              rw [show (1 - (C : ℝ) / P2) / 2 - (1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2 =
                  -((C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2 by ring,
                abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              calc |(C : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))| / 2
                  ≤ (2 / (P2 : ℝ)) / 2 := div_le_div_of_nonneg_right hC_err (by norm_num)
                _ = 1 / (P2 : ℝ) := by ring
            have hP2_H : (P2 : ℝ) = ((2 : ℝ) ^ H) ^ 2 := by
              dsimp [P2, P]; rw [two_mul, pow_add, ← sq]; push_cast; ring
            have hsqrt_p : Real.sqrt (1 / (P2 : ℝ)) = 1 / (2 : ℝ) ^ H := by
              rw [hP2_H, one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div]
            exact habs.trans ((Real.sqrt_le_sqrt hsub).trans hsqrt_p.le)
          have h1_H : 1 / (P2 : ℝ) ≤ 1 / (2 : ℝ) ^ H := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have : H ≤ P := by omega
            exact_mod_cast Nat.pow_le_pow_right (by decide) this
          rw [hsin_eq]
          calc |(S' : ℝ) / P2 - Real.sqrt ((1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)|
              ≤ |(S' : ℝ) / P2 - Real.sqrt ((1 - (C : ℝ) / P2) / 2)| +
                |Real.sqrt ((1 - (C : ℝ) / P2) / 2) - Real.sqrt ((1 - Real.cos (Real.pi / (2 : ℝ) ^ (j - 1))) / 2)| :=
                abs_sub_le _ _ _
            _ ≤ 1 / (P2 : ℝ) + 1 / (2 : ℝ) ^ H := add_le_add hS'_sqrt hdiff
            _ ≤ 2 / (2 : ℝ) ^ H := by
                linarith [h1_H, show (1 : ℝ) / (2 : ℝ) ^ H + 1 / (2 : ℝ) ^ H = 2 / (2 : ℝ) ^ H by ring]
        have hr := ih (((C' : ℤ), (S' : ℤ)) :: acc) C' (by simp; omega) hC'_le
          (by simpa [j] using hC'_err)
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨by simpa using hC'_le, by simpa using hS'_le⟩
            · exact hmem p hp')
          (fun k hk1 hk2 => by
            simp only [List.length_cons] at hk2 ⊢
            by_cases hk_top : k = j + 1
            · subst hk_top
              simp only [j, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Nat.add_sub_cancel]
              exact ⟨hC'_err, hS'_err⟩
            · have hk_le_j : k ≤ j := by omega
              have hidx : (j + 1) - k = (j - k) + 1 := by omega
              simpa [j, hidx] using hk k hk1 hk_le_j)
          rfl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ls.length] using hr
  have htake : (cap.take t).length = t := List.length_take_of_le ht_cap
  have hinit_len : (([(0, (P2 : ℤ)), (-(P2 : ℤ), 0)] : List (ℤ × ℤ))).length = 2 := rfl
  have hinit_mem : ∀ p ∈ ([(0, (P2 : ℤ)), (-(P2 : ℤ), 0)] : List (ℤ × ℤ)),
      p.1.natAbs ≤ P2 ∧ p.2.natAbs ≤ P2 := by
    intro p hp; rcases List.mem_pair.mp hp with rfl | rfl <;> simp
  have hinit_err : ∀ k, 1 ≤ k → k ≤ 2 →
      let idx := 2 - k
      let p := ([(0, (P2 : ℤ)), (-(P2 : ℤ), 0)] : List (ℤ × ℤ))[idx]?.getD ((0 : ℤ), (0 : ℤ))
      |(p.1 : ℝ) / P2 - Real.cos (Real.pi / (2 : ℝ) ^ (k - 1))| ≤ 2 / (P2 : ℝ) ∧
      |(p.2 : ℝ) / P2 - Real.sin (Real.pi / (2 : ℝ) ^ (k - 1))| ≤ 2 / (2 : ℝ) ^ H := by
    intro k hk1 hk2
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · simp [Real.cos_pi, Real.sin_pi, show P2 ≠ 0 from by positivity]; constructor <;> positivity
    · simp [Real.cos_pi_div_two, Real.sin_pi_div_two, show P2 ≠ 0 from by positivity]; constructor <;> positivity
  have hres := hstep_inv (cap.take t) [(0, (P2 : ℤ)), (-(P2 : ℤ), 0)] 0
    (by simp) (Nat.zero_le _)
    (by simp [Real.cos_pi_div_two]; positivity)
    hinit_mem hinit_err rfl
  rw [hinit_len, htake, add_comm 2 t] at hres
  refine ⟨by simp [rotTable, hres.1], fun j hj => ?_⟩
  have hj_lt : j < t + 2 := by omega
  set rev := ((cap.take t).foldl rotStep (P2, ([(0, (P2 : ℤ)), (-(P2 : ℤ), 0)], 0))).2.1
  have hget : (rotTable cap P2 t)[j]?.getD (0, 0) = rev[rev.length - (j + 1)]?.getD (0, 0) := by
    dsimp only [rotTable]
    rw [List.getElem?_reverse (by rw [hres.1]; exact hj_lt), Nat.sub_sub]
    simp [rev, Nat.add_comm 1 j]
  rw [hget]
  have hp_mem : rev[rev.length - (j + 1)]?.getD (0, 0) ∈ rev := by
    have hlt : rev.length - (j + 1) < rev.length := by rw [hres.1]; omega
    rw [List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hmb := hres.2.1 _ hp_mem
  have heb := hres.2.2 (j + 1) (by omega) (by rw [hres.1]; omega)
  have hP2_H : 2 / (P2 : ℝ) ≤ 2 / (2 : ℝ) ^ H := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : H ≤ P)
  exact ⟨hmb.1, hmb.2, heb.1.trans hP2_H, by simpa using heb.2⟩

def prepMP (cap : List Bool) (W N : ℕ) : ℕ :=
  ((List.range cap.length).filter (fun m => decide (m ≤ W) && decide (N ≤ pow2Cap cap m))).head?.getD 0

@[fun_prop] theorem prepMP_poly :
    Poly (fun x : List Bool × (ℕ × ℕ) => prepMP x.1 x.2.1 x.2.2) := by
  unfold prepMP
  have hr : Poly (fun x : List Bool × (ℕ × ℕ) => List.range x.1.length) :=
    Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices Poly.fst
  have hp : Poly (fun p : (List Bool × (ℕ × ℕ)) × ℕ =>
      decide (p.2 ≤ p.1.2.1) && decide (p.1.2.2 ≤ pow2Cap p.1.1 p.2)) := by fun_prop
  have hf := Poly.list_filter (f := fun (x : List Bool × (ℕ × ℕ)) (m : ℕ) =>
      decide (m ≤ x.2.1) && decide (x.2.2 ≤ pow2Cap x.1 m)) hp hr
  exact Poly.comp (list_headD (α := ℕ)) hf

lemma prepMP_eq (cap : List Bool) (W N : ℕ) (hN1 : 1 ≤ N) (hNW : N ≤ 2 ^ W) (hcap : W + 1 ≤ cap.length) :
    prepMP cap W N = prepM N := by
  have hm_le : prepM N ≤ W := by
    dsimp only [prepM]
    split_ifs with h1
    · exact Nat.zero_le W
    · by_contra hgt
      have hW : W ≤ Nat.log 2 (N - 1) := by omega
      have h2 := (Nat.pow_le_pow_right (by decide) hW).trans (Nat.pow_log_le_self 2 (by omega : N - 1 ≠ 0))
      omega
  have hpow_ge : N ≤ 2 ^ prepM N := by
    dsimp only [prepM]
    split_ifs with h1
    · omega
    · have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N - 1); omega
  have hpow_lt : ∀ m < prepM N, 2 ^ m < N := by
    intro m hm
    dsimp only [prepM] at hm
    split_ifs at hm with h1
    · omega
    · have hml : m ≤ Nat.log 2 (N - 1) := by omega
      have := (Nat.pow_le_pow_right (by decide) hml).trans (Nat.pow_log_le_self 2 (by omega : N - 1 ≠ 0))
      omega
  set m := prepM N
  have hm_cap : m < cap.length := by omega
  let p : ℕ → Bool := fun x => decide (x ≤ W) && decide (N ≤ pow2Cap cap x)
  have hp_nil : (List.range m).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range] at hx
    have hpow := pow2Cap_eq (capList := cap) (m := x) (by omega)
    have hlt := hpow_lt x hx
    simp [p, hpow, not_le.mpr hlt]
  have hp_m : p m = true := by
    have hpow := pow2Cap_eq (capList := cap) (m := m) (by omega)
    simp [p, hm_le, hpow, hpow_ge]
  have hsplit : List.range cap.length = List.range m ++ (m :: (List.range (cap.length - m - 1)).map (fun i => m + 1 + i)) := by
    have hlen : cap.length = m + (1 + (cap.length - m - 1)) := by omega
    conv_lhs => rw [hlen, List.range_add, List.range_add]
    simp only [List.range_one, List.map_singleton, Nat.add_zero, List.singleton_append,
      List.map_cons, List.map_map, Function.comp_def, Nat.add_assoc]
  unfold prepMP
  change ((List.range cap.length).filter p).head?.getD 0 = m
  rw [hsplit, List.filter_append, hp_nil, List.nil_append, List.filter_cons, hp_m]
  rfl

def prepNumsP (cap : List Bool) (P2 W N : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let m := prepMP cap W N
  let M := pow2Cap cap m
  let P2sq := P2 * P2
  let wPhi : ℤ := (sqrtNat (((4 * N - M) * P2sq) / (4 * N)) : ℤ)
  let zPhi : ℤ := (sqrtNat ((M * P2sq) / (4 * N)) : ℤ)
  ((wPhi, zPhi), (-zPhi, wPhi))

@[fun_prop] theorem prepNumsP_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => prepNumsP x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold prepNumsP; fun_prop

lemma prepNumsP_spec (cap : List Bool) (H W N : ℕ) (hH : 1 ≤ H) (hN1 : 1 ≤ N) (hNW : N ≤ 2 ^ W)
    (hcap : W + 2 * H + 2 ≤ cap.length) :
    let P := 2 * H
    let P2 := 2 ^ P
    let M : ℝ := (2 ^ prepM N : ℕ)
    let res := prepNumsP cap P2 W N
    res.1.1.natAbs ≤ P2 ∧ res.1.2.natAbs ≤ P2 ∧
    res.2.1.natAbs ≤ P2 ∧ res.2.2.natAbs ≤ P2 ∧
    |(res.1.1 : ℝ) / P2 - Real.sqrt ((4 * (N : ℝ) - M) / (4 * N))| ≤ 1 / (2 : ℝ) ^ H ∧
    |(res.1.2 : ℝ) / P2 - Real.sqrt (M / (4 * N))| ≤ 1 / (2 : ℝ) ^ H ∧
    |(res.2.1 : ℝ) / P2 - (-Real.sqrt (M / (4 * N)))| ≤ 1 / (2 : ℝ) ^ H ∧
    |(res.2.2 : ℝ) / P2 - Real.sqrt ((4 * (N : ℝ) - M) / (4 * N))| ≤ 1 / (2 : ℝ) ^ H := by
  intro P P2 M res
  have hm_le : prepM N ≤ W := by
    dsimp only [prepM]; split_ifs with h1
    · exact Nat.zero_le W
    · by_contra hgt; have hW : W ≤ Nat.log 2 (N - 1) := by omega
      have := (Nat.pow_le_pow_right (by decide) hW).trans (Nat.pow_log_le_self 2 (by omega : N - 1 ≠ 0))
      omega
  have hM_le_2N : 2 ^ prepM N ≤ 2 * N := by
    dsimp only [prepM]; split_ifs with h1
    · omega
    · have hpl := Nat.pow_log_le_self 2 (by omega : N - 1 ≠ 0)
      rw [pow_succ']; omega
  have hM_le_4N : 2 ^ prepM N ≤ 4 * N := hM_le_2N.trans (by omega)
  have hP2_pos : (0 : ℝ) < P2 := by positivity
  have hm_eq : prepMP cap W N = prepM N := prepMP_eq cap W N hN1 hNW (by omega)
  have hM_eq : pow2Cap cap (prepMP cap W N) = 2 ^ prepM N := by
    rw [hm_eq]; exact pow2Cap_eq (by omega)
  have hsqrt_bnd : ∀ A : ℕ, A ≤ 4 * N →
      let s := sqrtNat ((A * (P2 * P2)) / (4 * N))
      s ≤ P2 ∧ |(s : ℝ) / P2 - Real.sqrt ((A : ℝ) / (4 * N))| ≤ 1 / (P2 : ℝ) := by
    intro A hA s
    have h4N : 0 < 4 * N := by omega
    have hdiv_le : (A * (P2 * P2)) / (4 * N) ≤ P2 * P2 :=
      Nat.div_le_of_le_mul (by calc A * (P2 * P2) ≤ (4 * N) * (P2 * P2) := Nat.mul_le_mul_right _ hA)
    have hs_le : s ≤ P2 := by
      dsimp [s]; rw [sqrtNat_eq]
      have hns := Nat.sqrt_le ((A * (P2 * P2)) / (4 * N))
      by_contra hgt
      have hge : P2 + 1 ≤ Nat.sqrt ((A * (P2 * P2)) / (4 * N)) := by omega
      nlinarith
    have hrem : (4 * N : ℝ) > 0 := by exact_mod_cast h4N
    have hnat_div : ∀ a b : ℕ, 0 < b → ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
      intro a b hb
      constructor
      · exact (le_div_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
      · exact (div_lt_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast (by
          have := Nat.div_add_mod a b
          have := Nat.mod_lt a hb
          linarith : a < (a / b + 1) * b))
    have hlo : ((s : ℝ) / P2) ^ 2 ≤ (A : ℝ) / (4 * N) := by
      have h1 : (s : ℝ) ^ 2 ≤ (((A * (P2 * P2)) / (4 * N) : ℕ) : ℝ) := by
        have hns := Nat.sqrt_le ((A * (P2 * P2)) / (4 * N))
        dsimp [s]; rw [sqrtNat_eq]
        exact_mod_cast (by simpa [sq] using hns)
      have h2 := (hnat_div (A * (P2 * P2)) (4 * N) h4N).1
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hP2_pos)]
      calc (s : ℝ) ^ 2 ≤ ((A * (P2 * P2) : ℕ) : ℝ) / (4 * N : ℕ) := h1.trans h2
        _ = (A : ℝ) / (4 * N) * (P2 : ℝ) ^ 2 := by push_cast; field_simp [hrem.ne', hP2_pos.ne']
    have hhi : (A : ℝ) / (4 * N) < (((s : ℝ) + 1) / P2) ^ 2 := by
      have h1 : (((A * (P2 * P2)) / (4 * N) : ℕ) : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
        have hlt := Nat.lt_succ_sqrt ((A * (P2 * P2)) / (4 * N))
        dsimp [s]; rw [sqrtNat_eq]
        have : (A * (P2 * P2)) / (4 * N) + 1 ≤ (Nat.sqrt ((A * (P2 * P2)) / (4 * N)) + 1) *
            (Nat.sqrt ((A * (P2 * P2)) / (4 * N)) + 1) := hlt
        exact_mod_cast (by simpa [sq] using this)
      have h2 := (hnat_div (A * (P2 * P2)) (4 * N) h4N).2
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hP2_pos)]
      calc (A : ℝ) / (4 * N) * (P2 : ℝ) ^ 2
          = ((A * (P2 * P2) : ℕ) : ℝ) / (4 * N : ℕ) := by push_cast; field_simp [hrem.ne', hP2_pos.ne']
        _ < (((A * (P2 * P2)) / (4 * N) : ℕ) : ℝ) + 1 := h2
        _ ≤ ((s : ℝ) + 1) ^ 2 := h1
    have hle1 : (s : ℝ) / P2 ≤ Real.sqrt ((A : ℝ) / (4 * N)) := Real.le_sqrt_of_sq_le hlo
    have hlt2 : Real.sqrt ((A : ℝ) / (4 * N)) < (s : ℝ) / P2 + 1 / P2 := by
      rw [show (s : ℝ) / P2 + 1 / P2 = ((s : ℝ) + 1) / P2 by ring]
      exact (Real.sqrt_lt' (by positivity)).mpr hhi
    exact ⟨hs_le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hw := hsqrt_bnd (4 * N - 2 ^ prepM N) (Nat.sub_le _ _)
  have hz := hsqrt_bnd (2 ^ prepM N) hM_le_4N
  have hP2_H : 1 / (P2 : ℝ) ≤ 1 / (2 : ℝ) ^ H := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : H ≤ P)
  have hsub_real : ((4 * N - 2 ^ prepM N : ℕ) : ℝ) = 4 * (N : ℝ) - M := by
    rw [Nat.cast_sub hM_le_4N]; simp [M]
  have hres_eq : res =
      (((sqrtNat (((4 * N - 2 ^ prepM N) * (P2 * P2)) / (4 * N)) : ℤ),
        (sqrtNat (((2 ^ prepM N) * (P2 * P2)) / (4 * N)) : ℤ)),
       (-(sqrtNat (((2 ^ prepM N) * (P2 * P2)) / (4 * N)) : ℤ),
        (sqrtNat (((4 * N - 2 ^ prepM N) * (P2 * P2)) / (4 * N)) : ℤ))) := by
    dsimp only [res, prepNumsP]; rw [hM_eq]
  rw [hres_eq]
  simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast]
  refine ⟨hw.1, hz.1, hz.1, hw.1, ?_, ?_, ?_, ?_⟩
  · rw [← hsub_real]; exact hw.2.trans hP2_H
  · exact hz.2.trans hP2_H
  · rw [show (-(sqrtNat (2 ^ prepM N * (P2 * P2) / (4 * N)) : ℝ) / P2 - -Real.sqrt (M / (4 * N))) =
        -((sqrtNat (2 ^ prepM N * (P2 * P2) / (4 * N)) : ℝ) / P2 - Real.sqrt (M / (4 * N))) by ring,
      abs_neg]
    exact hz.2.trans hP2_H
  · rw [← hsub_real]; exact hw.2.trans hP2_H

end Part5_Math

end Part5_SK_Wrapper

section Part5b
open GL2QFT_QftModN_Aux GL2QFT_QftModN_SK GL2QFT_QftModN_SK.GL2QFT_SK_Sec1
  GL2QFT_QftModN_SK.GL2QFT_SK_Sec2 GL2QFT_QftModN_SK.GL2QFT_SK_Sec3 GL2QFT_QftModN_SK.GL2QFT_SK_Sec4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial


abbrev RawInstr := ℕ × ℕ × ℕ

def rawOfInstr {m : ℕ} : Instr m → RawInstr
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def encNatCap (cap : List Bool) (k : ℕ) : List Bool :=
  (cap.take k).map (fun _ => true) ++ [false]

@[fun_prop] theorem encNatCap_poly :
    Poly (fun x : List Bool × ℕ => encNatCap x.1 x.2) := by
  unfold encNatCap; fun_prop
attribute [irreducible] encNatCap
@[fun_prop] theorem encNatCap_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {k : α → ℕ} (hc : Poly cap) (hk : Poly k) :
    Poly (fun x => encNatCap (cap x) (k x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => encNatCap p.1 p.2) encNatCap_poly (Poly.pair hc hk)

lemma encNatCap_eq (cap : List Bool) (k : ℕ) (hk : k ≤ cap.length) :
    encNatCap cap k = encNat k := by
  unfold encNatCap encNat
  rw [List.map_const', List.length_take_of_le hk]

def encRawInstrP (cap : List Bool) (g : RawInstr) : List Bool :=
  if g.1 = 0 then encNatCap cap 0 ++ encNatCap cap g.2.1
  else if g.1 = 1 then encNatCap cap 1 ++ encNatCap cap g.2.1
  else if g.1 = 2 then encNatCap cap 2 ++ encNatCap cap g.2.1
  else if g.1 = 3 then encNatCap cap 3 ++ encNatCap cap g.2.1
  else encNatCap cap 4 ++ encNatCap cap g.2.1 ++ encNatCap cap g.2.2

@[fun_prop] theorem encRawInstrP_poly :
    Poly (fun x : List Bool × RawInstr => encRawInstrP x.1 x.2) := by
  unfold encRawInstrP; fun_prop
attribute [irreducible] encRawInstrP
@[fun_prop] theorem encRawInstrP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {g : α → RawInstr} (hc : Poly cap) (hg : Poly g) :
    Poly (fun x => encRawInstrP (cap x) (g x)) :=
  Poly.comp (f := fun p : List Bool × RawInstr => encRawInstrP p.1 p.2) encRawInstrP_poly (Poly.pair hc hg)

lemma encRawInstrP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (ι : Instr m) :
    encRawInstrP cap (rawOfInstr ι) = encInstr ι := by
  cases ι with
  | h i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (0 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | s i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (1 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | t i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (2 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | x i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (3 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | cnot i j _ => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (4 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega, show j.val ≤ cap.length by omega]

def encRawLayerP (cap : List Bool) (gs : List RawInstr) : List Bool :=
  encNatCap cap gs.length ++ gs.flatMap (encRawInstrP cap)

@[fun_prop] theorem encRawLayerP_poly :
    Poly (fun x : List Bool × List RawInstr => encRawLayerP x.1 x.2) := by
  unfold encRawLayerP
  have hf : Poly (fun x : List Bool × List RawInstr => x.2.flatMap (encRawInstrP x.1)) :=
    Poly.list_flatMap (f := fun (x : List Bool × List RawInstr) (g : RawInstr) => encRawInstrP x.1 g)
      (by fun_prop) Poly.snd
  fun_prop
attribute [irreducible] encRawLayerP
@[fun_prop] theorem encRawLayerP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {gs : α → List RawInstr} (hc : Poly cap) (hgs : Poly gs) :
    Poly (fun x => encRawLayerP (cap x) (gs x)) :=
  Poly.comp (f := fun p : List Bool × List RawInstr => encRawLayerP p.1 p.2) encRawLayerP_poly (Poly.pair hc hgs)

lemma encRawLayerP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (c : List (Instr m))
    (hc : c.length ≤ cap.length) :
    encRawLayerP cap (c.map rawOfInstr) = encLayer c := by
  have hflat : ((c.map rawOfInstr).flatMap (encRawInstrP cap)) = (c.map encInstr).flatten := by
    induction c with
    | nil => simp
    | cons ι c ih =>
        simp [List.map_cons, List.flatMap_cons, List.flatten_cons, encRawInstrP_eq cap hm ι,
          ih (by simp at hc; omega)]
  unfold encRawLayerP encLayer encStr
  rw [List.length_map, List.length_map, encNatCap_eq cap c.length hc, hflat]
private def gwRaw0 : List RawInstr := (gateWord 0).map rawOfInstr
private def gwRaw1 : List RawInstr := (gateWord 1).map rawOfInstr
private def gwRaw2 : List RawInstr := (gateWord 2).map rawOfInstr
private def gwRaw3 : List RawInstr := (gateWord 3).map rawOfInstr
private def gwRaw4 : List RawInstr := (gateWord 4).map rawOfInstr
private def gwRaw5 : List RawInstr := (gateWord 5).map rawOfInstr

def gateWordRawP (g : ℕ) : List RawInstr :=
  let m := g % 6
  if m = 0 then gwRaw0
  else if m = 1 then gwRaw1
  else if m = 2 then gwRaw2
  else if m = 3 then gwRaw3
  else if m = 4 then gwRaw4
  else gwRaw5

@[fun_prop] theorem gateWordRawP_poly : Poly gateWordRawP := by
  unfold gateWordRawP; fun_prop

lemma gateWordRawP_eq (g : ℕ) :
    (gateWord (toFin6 g)).map rawOfInstr = gateWordRawP g := by
  unfold toFin6 gateWordRawP
  have hmod : g % 6 = 0 ∨ g % 6 = 1 ∨ g % 6 = 2 ∨ g % 6 = 3 ∨ g % 6 = 4 ∨ g % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp [h, gwRaw0]
  · simp [h, gwRaw1]
  · simp [h, gwRaw2]
  · simp [h, gwRaw3]
  · simp [h, gwRaw4]
  · simp [h, gwRaw5]

attribute [irreducible] gateWordRawP
@[fun_prop] theorem gateWordRawP_poly_comp {α : Type} [Coding α]
    {g : α → ℕ} (hg : Poly g) : Poly (fun x => gateWordRawP (g x)) :=
  Poly.comp gateWordRawP_poly hg

def wordToRawP (ws : List ℕ) : List RawInstr :=
  ws.reverse.flatMap gateWordRawP

@[fun_prop] theorem wordToRawP_poly : Poly wordToRawP := by
  unfold wordToRawP
  exact Poly.list_flatMap (f := fun _ g => gateWordRawP g) (by fun_prop) (by fun_prop)

lemma wordToRawP_eq (ws : List ℕ) :
    (wordToCirc ws).map rawOfInstr = wordToRawP ws := by
  unfold wordToCirc wordToRawP
  rw [List.map_flatMap, List.flatMap_congr]
  intro g _
  exact gateWordRawP_eq g

attribute [irreducible] wordToRawP
@[fun_prop] theorem wordToRawP_poly_comp {α : Type} [Coding α]
    {ws : α → List ℕ} (hws : Poly ws) : Poly (fun x => wordToRawP (ws x)) :=
  Poly.comp wordToRawP_poly hws
def rotRawsP (cap : List Bool) (P2 depth t : ℕ) : List (List RawInstr) :=
  (rotTable cap P2 t).map (fun p =>
    wordToRawP (skCompileOne pow2S0 B₀ qNetP cap depth (projUnit2P (p.1, (p.2, P2)))))

@[fun_prop] theorem rotRawsP_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => rotRawsP x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold rotRawsP
  exact Poly.list_map
    (f := fun (x : List Bool × (ℕ × (ℕ × ℕ))) (p : ℤ × ℤ) =>
      wordToRawP (skCompileOne pow2S0 B₀ qNetP x.1 x.2.2.1 (projUnit2P (p.1, (p.2, x.2.1)))))
    (by fun_prop) (by fun_prop)
attribute [irreducible] rotRawsP
@[fun_prop] theorem rotRawsP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {P2 depth t : α → ℕ}
    (hc : Poly cap) (hp : Poly P2) (hd : Poly depth) (ht : Poly t) :
    Poly (fun x => rotRawsP (cap x) (P2 x) (depth x) (t x)) :=
  Poly.comp (f := fun p : List Bool × (ℕ × (ℕ × ℕ)) => rotRawsP p.1 p.2.1 p.2.2.1 p.2.2.2)
    rotRawsP_poly (Poly.pair hc (Poly.pair hp (Poly.pair hd ht)))

lemma rotRawsP_getD (cap : List Bool) (P2 depth t j : ℕ) (hj : j < (rotTable cap P2 t).length) :
    ((rotRawsP cap P2 depth t).drop j).head?.getD [] =
      (wordToCirc (skCompileOne pow2S0 B₀ qNetP cap depth
        (projUnit2P (((rotTable cap P2 t)[j]?.getD (0, 0)).1,
          (((rotTable cap P2 t)[j]?.getD (0, 0)).2, P2))))).map rawOfInstr := by
  unfold rotRawsP
  rw [List.head?_drop, List.getElem?_map, List.getElem?_eq_getElem hj]
  simp [wordToRawP_eq]

attribute [irreducible] rotTable prepMP prepNumsP

@[fun_prop] theorem rotTable_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {P2 t : α → ℕ} (hc : Poly cap) (hP : Poly P2) (ht : Poly t) :
    Poly (fun x => rotTable (cap x) (P2 x) (t x)) :=
  Poly.comp (f := fun p : List Bool × (ℕ × ℕ) => rotTable p.1 p.2.1 p.2.2)
    rotTable_poly (Poly.pair hc (Poly.pair hP ht))

@[fun_prop] theorem prepNumsP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {P2 W N : α → ℕ} (hc : Poly cap) (hP : Poly P2) (hW : Poly W) (hN : Poly N) :
    Poly (fun x => prepNumsP (cap x) (P2 x) (W x) (N x)) :=
  Poly.comp (f := fun p : List Bool × (ℕ × (ℕ × ℕ)) => prepNumsP p.1 p.2.1 p.2.2.1 p.2.2.2)
    prepNumsP_poly (Poly.pair hc (Poly.pair hP (Poly.pair hW hN)))

def qftModPhiFixP (W k N : ℕ) (cap : List Bool) (isFix : Bool) : List RawInstr :=
  let P2 := pow2Cap cap (2 * (2 * W + 3 * k + 30))
  let depth := nOfM cap (2 * W + 3 * k + 20 + 8 + C₀)
  let pn := prepNumsP cap P2 W N
  let q := if isFix then projUnit2P (pn.2.1, (pn.2.2, P2)) else projUnit2P (pn.1.1, (pn.1.2, P2))
  wordToRawP (skCompileOne pow2S0 B₀ qNetP cap depth q)

@[fun_prop] theorem qftModPhiFixP_poly :
    Poly (fun x : ℕ × (ℕ × (ℕ × (List Bool × Bool))) =>
      qftModPhiFixP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold qftModPhiFixP; fun_prop

attribute [irreducible] qftModPhiFixP
@[fun_prop] theorem qftModPhiFixP_poly_comp {α : Type} [Coding α]
    {W k N : α → ℕ} {cap : α → List Bool} {isFix : α → Bool}
    (hW : Poly W) (hk : Poly k) (hN : Poly N) (hc : Poly cap) (hf : Poly isFix) :
    Poly (fun x => qftModPhiFixP (W x) (k x) (N x) (cap x) (isFix x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × (ℕ × (List Bool × Bool))) =>
      qftModPhiFixP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    qftModPhiFixP_poly (Poly.pair hW (Poly.pair hk (Poly.pair hN (Poly.pair hc hf))))
private lemma length_flatMap_const {α β : Type*} (xs : List α) (ys : List β) :
    (xs.flatMap (fun _ => ys)).length = xs.length * ys.length := by
  simp [List.length_flatMap, List.map_const']

def C_cap : ℕ := C₀ + 150 * l₀ + 20 * B₀ + 2000

lemma C_cap_bounds :
    C₀ ≤ C_cap ∧ 150 * l₀ + 1 ≤ C_cap ∧
    20 * B₀ + 20 * l₀ + 1000 ≤ C_cap ∧ 2 * l₀ ≤ C_cap ∧ 2000 ≤ C_cap := by
  dsimp only [C_cap]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

attribute [irreducible] C_cap

def capRep : List Bool := List.replicate C_cap true

lemma capRep_length : capRep.length = C_cap := List.length_replicate

def sqList (ls : List Bool) : List Bool := ls.flatMap (fun _ => ls)

@[fun_prop] theorem sqList_poly : Poly sqList := by
  unfold sqList
  exact Poly.list_flatMap (f := fun (xs : List Bool) (_ : Bool) => xs) Poly.fst (by fun_prop)

lemma sqList_length (ls : List Bool) : (sqList ls).length = ls.length ^ 2 := by
  unfold sqList; rw [length_flatMap_const, sq]

attribute [irreducible] sqList
@[fun_prop] theorem sqList_poly_comp {α : Type} [Coding α] {ls : α → List Bool} (h : Poly ls) :
    Poly (fun x => sqList (ls x)) :=
  Poly.comp sqList_poly h

def mkCap (u : List Bool) : List Bool :=
  sqList (sqList (sqList (sqList (sqList (u ++ u ++ u ++ capRep)))))

@[fun_prop] theorem mkCap_poly : Poly mkCap := by
  unfold mkCap; fun_prop

attribute [irreducible] mkCap capRep
@[fun_prop] theorem mkCap_poly_comp {α : Type} [Coding α] {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => mkCap (u x)) :=
  Poly.comp mkCap_poly hu

lemma mkCap_length (u : List Bool) :
    (mkCap u).length = (3 * u.length + C_cap) ^ 32 := by
  unfold mkCap
  simp only [sqList_length, List.length_append, capRep_length]
  ring
private lemma polyTime_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  let Ppost : PolyProgram id id f := (BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram
  rcases QuantumMaxCutEnergy.tm2_of_polyprogram Ppost with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun x => M.outputsFun x
  }⟩

def qftWiresT (W k : ℕ) : ℕ := 2 * W + 2 * k + 12
def qftWiresB (W k : ℕ) : ℕ := W + k + 10

private lemma quatZBitsOk_mono {m n : ℕ} {q : QuatZP} (hmn : m ≤ n)
    (hm : quatZBitsOk (m, q) = true) : quatZBitsOk (n, q) = true := by
  simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
  omega

private lemma add_seven_le_pow2 (m : ℕ) : m + 7 ≤ 2 ^ (m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

private lemma qft_coeff_bound (w k : ℕ) :
    2 * (qftWiresT w k) ^ 2 + 2 * (qftWiresB w k) + 5 ≤ 16 * (w + k + 7) ^ 2 := by
  dsimp only [qftWiresT, qftWiresB]
  nlinarith

def C_sk_out : ℕ := 100 * C_cap

lemma C_sk_out_bounds :
    4050 * l₀ ≤ C_sk_out ∧ 2000 ≤ C_sk_out ∧ C₀ ≤ C_sk_out := by
  have ⟨hC0, hCl0, _, _, hC2000⟩ := C_cap_bounds
  dsimp only [C_sk_out]
  omega

attribute [irreducible] C_sk_out

def skRotCore (W k N : ℕ) (cap : List Bool) : Str :=
  let t := 2 * W + 2 * k + 12
  let P2 := pow2Cap cap (2 * (2 * W + 3 * k + 30))
  let depth := nOfM cap (2 * W + 3 * k + 20 + 8 + C₀)
  let cPhi := qftModPhiFixP W k N cap false
  let cFix := qftModPhiFixP W k N cap true
  let rots := rotRawsP cap P2 depth t
  encNatCap cap (t + 4) ++ encRawLayerP cap cPhi ++ encRawLayerP cap cFix ++
    rots.flatMap (encRawLayerP cap)

@[fun_prop] theorem skRotCore_poly :
    Poly (fun x : ℕ × (ℕ × (ℕ × List Bool)) => skRotCore x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold skRotCore
  have hf : Poly (fun x : List Bool × List (List RawInstr) => x.2.flatMap (encRawLayerP x.1)) :=
    Poly.list_flatMap (f := fun (x : List Bool × List (List RawInstr)) (r : List RawInstr) => encRawLayerP x.1 r)
      (by fun_prop) Poly.snd
  fun_prop

attribute [irreducible] skRotCore

@[fun_prop] theorem skRotCore_poly_comp {α : Type} [Coding α]
    {W k N : α → ℕ} {cap : α → List Bool}
    (hW : Poly W) (hk : Poly k) (hN : Poly N) (hc : Poly cap) :
    Poly (fun x => skRotCore (W x) (k x) (N x) (cap x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × (ℕ × List Bool)) => skRotCore p.1 p.2.1 p.2.2.1 p.2.2.2)
    skRotCore_poly (Poly.pair hW (Poly.pair hk (Poly.pair hN hc)))

def skRotFun (s : Str) : Str :=
  let sn1 := splitEncNat s
  let W := sn1.1
  let sn2 := splitEncNat sn1.2
  let k := sn2.1
  let N := (splitEncBin sn2.2).1
  let u := (s.take (W + k) ++ List.replicate 11 true).map (fun _ => true)
  skRotCore W k N (mkCap u)

@[fun_prop] theorem skRotFun_poly : Poly skRotFun := by
  unfold skRotFun; fun_prop

lemma skRotFun_eval (W k N : ℕ) :
    skRotFun (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) =
      skRotCore W k N (mkCap (List.replicate (W + k + 11) true)) := by
  unfold skRotFun
  have hs1 : splitEncNat (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) =
      (W, encNat k ++ LocalHamiltonian.encBin N) := by
    rw [List.append_assoc]; exact splitEncNat_encNat_append W _
  rw [hs1]; dsimp only
  rw [splitEncNat_encNat_append k _]; dsimp only
  have hsb : splitEncBin (LocalHamiltonian.encBin N) = (N, []) := by
    simpa using splitEncBin_encBin_append N []
  rw [hsb]; dsimp only
  have htake : ((encNat W ++ encNat k ++ LocalHamiltonian.encBin N).take (W + k)).length = W + k := by
    rw [List.length_take_of_le]
    simp only [List.length_append, encNat, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hu_eq : ((encNat W ++ encNat k ++ LocalHamiltonian.encBin N).take (W + k) ++
      List.replicate 11 true).map (fun _ => true) = List.replicate (W + k + 11) true := by
    rw [List.map_const']
    apply congrArg (fun m => List.replicate m true)
    rw [List.length_append, htake, List.length_replicate]
  rw [hu_eq]

end Part5b

open GL2QFT_QftModN_Aux GL2QFT_QftModN_SK GL2QFT_QftModN_SK.GL2QFT_SK_Sec1
  GL2QFT_QftModN_SK.GL2QFT_SK_Sec2 GL2QFT_QftModN_SK.GL2QFT_SK_Sec3 GL2QFT_QftModN_SK.GL2QFT_SK_Sec4
  OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

attribute [irreducible] GL2QFT_QftModN_SK.GL2QFT_SK_Sec4.wordToCirc
  GL2QFT_QftModN_SK.GL2QFT_SK_Sec3.skCompileOne
  projUnit2P

private abbrev skT (W k : ℕ) : ℕ := 2 * W + 2 * k + 12
private abbrev skB (W k : ℕ) : ℕ := W + k + 10
private abbrev skH (W k : ℕ) : ℕ := 2 * W + 3 * k + 30
private abbrev skK (W k : ℕ) : ℕ := 2 * W + 3 * k + 20
private def skCap (W k : ℕ) : List Bool := mkCap (List.replicate (W + k + 11) true)
private abbrev skP2 (W k : ℕ) : ℕ := 2 ^ (2 * skH W k)
private abbrev skDepth (W k : ℕ) : ℕ := n_of_k (skK W k + 4)

private lemma skCap_def (W k : ℕ) : mkCap (List.replicate (W + k + 11) true) = skCap W k := rfl

private lemma skCap_len (W k : ℕ) :
    (skCap W k).length = (3 * (W + k + 11) + C_cap) ^ 32 := by
  dsimp only [skCap]; rw [mkCap_length, List.length_replicate]

attribute [irreducible] skCap

private noncomputable def skCPhi (W k N : ℕ) : List (Instr 1) :=
  let cap := skCap W k
  let P2 := skP2 W k
  let pn := prepNumsP cap P2 W N
  wordToCirc (skCompileOne pow2S0 B₀ qNetP cap (skDepth W k) (projUnit2P (pn.1.1, (pn.1.2, P2))))

private noncomputable def skCFix (W k N : ℕ) : List (Instr 1) :=
  let cap := skCap W k
  let P2 := skP2 W k
  let pn := prepNumsP cap P2 W N
  wordToCirc (skCompileOne pow2S0 B₀ qNetP cap (skDepth W k) (projUnit2P (pn.2.1, (pn.2.2, P2))))

private noncomputable def skRotCirc (W k j : ℕ) : List (Instr 1) :=
  let cap := skCap W k
  let P2 := skP2 W k
  let p := (rotTable cap P2 (skT W k))[j]?.getD (0, 0)
  wordToCirc (skCompileOne pow2S0 B₀ qNetP cap (skDepth W k) (projUnit2P (p.1, (p.2, P2))))

private lemma skCap_nOfM (W k : ℕ) : 2 * (skK W k + 8 + C₀) ≤ (skCap W k).length := by
  obtain ⟨hC0, _, _, _, hC2000⟩ := C_cap_bounds
  have h1 : skK W k + 8 ≤ 3 * (W + k + 11) := by dsimp only [skK]; omega
  have hB : 2000 ≤ 3 * (W + k + 11) + C_cap := hC2000.trans (Nat.le_add_left _ _)
  have h2B : 2 * (3 * (W + k + 11) + C_cap) ≤ (3 * (W + k + 11) + C_cap) ^ 2 :=
    (Nat.mul_le_mul_right _ (by linarith only [hB] : 2 ≤ 3 * (W + k + 11) + C_cap)).trans_eq (by ring)
  have hpow : (3 * (W + k + 11) + C_cap) ^ 2 ≤ (3 * (W + k + 11) + C_cap) ^ 32 :=
    Nat.pow_le_pow_right (by linarith only [hB]) (by decide)
  rw [skCap_len]
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add h1 hC0)).trans (h2B.trans hpow)

private lemma skCap_H4 (W k : ℕ) : 4 * W + 6 * k + 60 ≤ (skCap W k).length := by
  obtain ⟨_, _, _, _, hC2000⟩ := C_cap_bounds
  have h1 : 4 * W + 6 * k + 60 ≤ 2 * (3 * (W + k + 11)) := by omega
  have hB : 2000 ≤ 3 * (W + k + 11) + C_cap := hC2000.trans (Nat.le_add_left _ _)
  have h2B : 2 * (3 * (W + k + 11) + C_cap) ≤ (3 * (W + k + 11) + C_cap) ^ 2 :=
    (Nat.mul_le_mul_right _ (by linarith only [hB] : 2 ≤ 3 * (W + k + 11) + C_cap)).trans_eq (by ring)
  have hpow : (3 * (W + k + 11) + C_cap) ^ 2 ≤ (3 * (W + k + 11) + C_cap) ^ 32 :=
    Nat.pow_le_pow_right (by linarith only [hB]) (by decide)
  rw [skCap_len]
  exact (h1.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))).trans (h2B.trans hpow)

private lemma skCap_t (W k : ℕ) : skT W k ≤ (skCap W k).length := by
  have h1 : skT W k ≤ 3 * (W + k + 11) := by dsimp only [skT]; omega
  rw [skCap_len]
  exact (h1.trans (Nat.le_add_right _ _)).trans (Nat.le_self_pow (by decide : 32 ≠ 0) _)

private lemma skCap_t4 (W k : ℕ) : skT W k + 4 ≤ (skCap W k).length := by
  have h1 : skT W k + 4 ≤ 3 * (W + k + 11) := by dsimp only [skT]; omega
  rw [skCap_len]
  exact (h1.trans (Nat.le_add_right _ _)).trans (Nat.le_self_pow (by decide : 32 ≠ 0) _)

private lemma skCap_P2 (W k : ℕ) : 2 * skH W k ≤ (skCap W k).length := by
  rw [show 2 * skH W k = 4 * W + 6 * k + 60 by dsimp only [skH]; ring]
  exact skCap_H4 W k

private lemma skCap_sk (W k : ℕ) : (skK W k + 8 + C₀) ^ 4 * (20 * B₀ + 20 * l₀ + 1000) ≤ (skCap W k).length := by
  obtain ⟨hC0, _, hCkcap, _, _⟩ := C_cap_bounds
  have h1 : skK W k + 8 ≤ 3 * (W + k + 11) := by dsimp only [skK]; omega
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add h1 hC0) 4)
    (hCkcap.trans (Nat.le_add_left C_cap (3 * (W + k + 11))))
  have hb5 : (3 * (W + k + 11) + C_cap) ^ 4 * (3 * (W + k + 11) + C_cap) = (3 * (W + k + 11) + C_cap) ^ 5 := by ring
  rw [skCap_len]
  exact hm.trans (hb5 ▸ Nat.pow_le_pow_right (by linarith only [C_cap_bounds.2.2.2.2] : 1 ≤ 3 * (W + k + 11) + C_cap) (by decide))

private lemma skCap_l02 (W k : ℕ) : 2 * l₀ ≤ (skCap W k).length := by
  rw [skCap_len]
  exact (C_cap_bounds.2.2.2.1.trans (Nat.le_add_left _ _)).trans (Nat.le_self_pow (by decide : 32 ≠ 0) _)

private lemma skCap_qbits (W k : ℕ) : 2 * (2 * skH W k) + 4 ≤ 10 * (skCap W k).length + 1000 := by
  have h1 := skCap_H4 W k
  have h2 : 2 * (2 * skH W k) + 4 = 8 * W + 12 * k + 124 := by dsimp only [skH]; ring
  linarith only [h1, h2]

private lemma skCap_pn (W k : ℕ) : W + 2 * skH W k + 2 ≤ (skCap W k).length := by
  obtain ⟨_, _, _, _, hC2000⟩ := C_cap_bounds
  have h1 : W + 2 * skH W k + 2 ≤ 2 * (3 * (W + k + 11)) := by dsimp only [skH]; omega
  have hB : 2000 ≤ 3 * (W + k + 11) + C_cap := hC2000.trans (Nat.le_add_left _ _)
  have h2B : 2 * (3 * (W + k + 11) + C_cap) ≤ (3 * (W + k + 11) + C_cap) ^ 2 :=
    (Nat.mul_le_mul_right _ (by linarith only [hB] : 2 ≤ 3 * (W + k + 11) + C_cap)).trans_eq (by ring)
  have hpow : (3 * (W + k + 11) + C_cap) ^ 2 ≤ (3 * (W + k + 11) + C_cap) ^ 32 :=
    Nat.pow_le_pow_right (by linarith only [hB]) (by decide)
  rw [skCap_len]
  exact (h1.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))).trans (h2B.trans hpow)

private lemma skCap_m1 (W k : ℕ) : (1 : ℕ) + 4 ≤ (skCap W k).length := by
  have hB : 2000 ≤ 3 * (W + k + 11) + C_cap := C_cap_bounds.2.2.2.2.trans (Nat.le_add_left _ _)
  rw [skCap_len]
  exact (by linarith only [hB] : 5 ≤ 3 * (W + k + 11) + C_cap).trans (Nat.le_self_pow (by decide : 32 ≠ 0) _)

private lemma skCap_len_cap (W k L_c : ℕ) (hLc : L_c ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4) :
    L_c ≤ (skCap W k).length := by
  obtain ⟨hC0, hCl0, _, _, hC2000⟩ := C_cap_bounds
  have h50 : 50 * l₀ ≤ 150 * l₀ + 1 := Nat.le_trans (Nat.mul_le_mul_right l₀ (by decide : 50 ≤ 150)) (Nat.le_succ _)
  have hB50 : 50 * l₀ ≤ 3 * (W + k + 11) + C_cap := h50.trans (hCl0.trans (Nat.le_add_left _ _))
  have h1 : skK W k + 8 ≤ 3 * (W + k + 11) := by dsimp only [skK]; omega
  have hBsk : skK W k + 8 + C₀ ≤ 3 * (W + k + 11) + C_cap := Nat.add_le_add h1 hC0
  have hm := Nat.mul_le_mul hB50 (Nat.pow_le_pow_left hBsk 4)
  have hp : (3 * (W + k + 11) + C_cap) * (3 * (W + k + 11) + C_cap) ^ 4 = (3 * (W + k + 11) + C_cap) ^ 5 := by ring
  rw [skCap_len]
  exact hLc.trans (hm.trans (hp ▸ Nat.pow_le_pow_right (by linarith only [hC2000] : 1 ≤ 3 * (W + k + 11) + C_cap) (by decide)))

private lemma skLen_out (W k L_c : ℕ) (hLc : L_c ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4) :
    L_c ≤ C_sk_out * (W + k + C_sk_out) ^ 4 := by
  obtain ⟨h4050, h2000, hC0_out⟩ := C_sk_out_bounds
  have h1 : skK W k + 8 ≤ 3 * (W + k) + 28 := by dsimp only [skK]; omega
  have h2 : 28 + C₀ ≤ 3 * C_sk_out := by linarith only [h2000, hC0_out]
  have hlin : skK W k + 8 + C₀ ≤ 3 * (W + k + C_sk_out) := by linarith only [h1, h2]
  have hpow4 : (skK W k + 8 + C₀) ^ 4 ≤ 81 * (W + k + C_sk_out) ^ 4 := by
    calc (skK W k + 8 + C₀) ^ 4 ≤ (3 * (W + k + C_sk_out)) ^ 4 := Nat.pow_le_pow_left hlin 4
      _ = 81 * (W + k + C_sk_out) ^ 4 := by ring
  calc L_c ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4 := hLc
    _ ≤ 50 * l₀ * (81 * (W + k + C_sk_out) ^ 4) := Nat.mul_le_mul_left _ hpow4
    _ = (4050 * l₀) * (W + k + C_sk_out) ^ 4 := by ring
    _ ≤ C_sk_out * (W + k + C_sk_out) ^ 4 := Nat.mul_le_mul_right _ h4050

private lemma skRot_err_bnd (W k : ℕ) :
    ∀ j ≤ skT W k + 1,
      (skRotCirc W k j).length ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4 ∧
      specNorm (circUnitary (skRotCirc W k j) -
        zRotMat (Real.cos (Real.pi / (2 : ℝ) ^ j)) (Real.sin (Real.pi / (2 : ℝ) ^ j))) ≤
        28 / (2 : ℝ) ^ (skH W k) + (1 / 2 : ℝ) ^ (skK W k + 8) := by
  have hH_pos : 1 ≤ skH W k := by dsimp only [skH]; omega
  have hP2_pos : 0 < skP2 W k := Nat.pow_pos (by decide)
  have h2H_pos : 1 ≤ 2 * skH W k := Nat.le_trans (by decide : 1 ≤ 2 * 1) (Nat.mul_le_mul_left 2 hH_pos)
  have htbl := rotTable_spec (skCap W k) (skH W k) (skT W k) hH_pos (skCap_t W k)
  intro j hj
  obtain ⟨hw_bnd, hz_bnd, hwe, hze⟩ := htbl.2 j hj
  let p := (rotTable (skCap W k) (skP2 W k) (skT W k))[j]?.getD (0, 0)
  have hq := zRotMat_skCompileOne (skCap W k) (skK W k) (projUnit2P (p.1, (p.2, skP2 W k)))
    (Real.cos (Real.pi / (2 : ℝ) ^ j)) (Real.sin (Real.pi / (2 : ℝ) ^ j)) (28 / (2 : ℝ) ^ (skH W k))
    (skCap_sk W k) (skCap_l02 W k) (projUnit2P_denom_pos _) (projUnit2P_normSq _)
    (quatZBitsOk_mono (skCap_qbits W k) (projUnit2P_bits p.1 p.2 (skP2 W k) (2 * skH W k) h2H_pos le_rfl hw_bnd hz_bnd))
    (by
      have herr := projUnit2P_err (Real.cos_sq_add_sin_sq _) p.1 p.2 (skP2 W k) hP2_pos (by positivity)
        hw_bnd hz_bnd hwe hze
      exact herr.trans_eq (by ring))
  exact ⟨hq.1, hq.2⟩

private lemma skPhiFix_err_bnd (W k N : ℕ) (hN1 : 1 ≤ N) (hNW : N ≤ 2 ^ W) :
    ((skCPhi W k N).length ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4 ∧
      specNorm (circUnitary (skCPhi W k N) -
        zRotMat (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N)))
          (Real.sqrt ((2 ^ prepM N : ℕ) / (4 * N)))) ≤
        28 / (2 : ℝ) ^ (skH W k) + (1 / 2 : ℝ) ^ (skK W k + 8)) ∧
    ((skCFix W k N).length ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4 ∧
      specNorm (circUnitary (skCFix W k N) -
        zRotMat (-Real.sqrt ((2 ^ prepM N : ℕ) / (4 * N)))
          (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N)))) ≤
        28 / (2 : ℝ) ^ (skH W k) + (1 / 2 : ℝ) ^ (skK W k + 8)) := by
  have hH_pos : 1 ≤ skH W k := by dsimp only [skH]; omega
  have hP2_pos : 0 < skP2 W k := Nat.pow_pos (by decide)
  have h2H_pos : 1 ≤ 2 * skH W k := Nat.le_trans (by decide : 1 ≤ 2 * 1) (Nat.mul_le_mul_left 2 hH_pos)
  have hpn := prepNumsP_spec (skCap W k) (skH W k) W N hH_pos hN1 hNW (skCap_pn W k)
  have hM_le_4N : (2 ^ prepM N : ℝ) ≤ 4 * (N : ℝ) := by
    by_cases heq : N = 2 ^ prepM N
    · exact_mod_cast (by rw [← heq]; omega : 2 ^ prepM N ≤ 4 * N)
    · have hlt := ((prepM_bounds hN1 hNW).2.2 heq).1
      have hpos_m : 1 ≤ prepM N := Nat.le_trans (by decide : 1 ≤ 2) ((prepM_bounds hN1 hNW).2.2 heq).2
      have hm2 : 2 ^ prepM N < 2 * N := by
        calc 2 ^ prepM N = 2 ^ ((prepM N - 1) + 1) := by rw [Nat.sub_add_cancel hpos_m]
          _ = 2 * 2 ^ (prepM N - 1) := by rw [Nat.pow_succ']
          _ < 2 * N := Nat.mul_lt_mul_left (by decide) |>.mpr hlt
      exact_mod_cast (by omega : 2 ^ prepM N ≤ 4 * N)
  have hwz_phi : (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N))) ^ 2 +
      (Real.sqrt ((2 ^ prepM N : ℕ) / (4 * N))) ^ 2 = 1 := by
    have hn0 : (0 : ℝ) < 4 * N := by positivity
    have ha : 0 ≤ (4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hM_le_4N)) hn0.le
    have hb0 : 0 ≤ ((2 ^ prepM N : ℕ) : ℝ) / (4 * N) := div_nonneg (Nat.cast_nonneg _) hn0.le
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb0, ← add_div, sub_add_cancel, div_self hn0.ne']
  have hwz_fix : (-Real.sqrt ((2 ^ prepM N : ℕ) / (4 * N))) ^ 2 +
      (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N))) ^ 2 = 1 := by
    rw [neg_sq, add_comm]; exact hwz_phi
  let pn := prepNumsP (skCap W k) (skP2 W k) W N
  have hphi := zRotMat_skCompileOne (skCap W k) (skK W k) (projUnit2P (pn.1.1, (pn.1.2, skP2 W k)))
    (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N)))
    (Real.sqrt ((2 ^ prepM N : ℕ) / (4 * N))) (28 / (2 : ℝ) ^ (skH W k))
    (skCap_sk W k) (skCap_l02 W k) (projUnit2P_denom_pos _) (projUnit2P_normSq _)
    (quatZBitsOk_mono (skCap_qbits W k) (projUnit2P_bits pn.1.1 pn.1.2 (skP2 W k) (2 * skH W k) h2H_pos le_rfl hpn.1 hpn.2.1))
    (by
      have herr := projUnit2P_err hwz_phi pn.1.1 pn.1.2 (skP2 W k) hP2_pos (by positivity)
        hpn.1 hpn.2.1 (hpn.2.2.2.2.1.trans
          (div_le_div_of_nonneg_right (by norm_num) (by positivity) : (1 : ℝ) / (2 : ℝ) ^ (skH W k) ≤ 2 / (2 : ℝ) ^ (skH W k)))
        (hpn.2.2.2.2.2.1.trans
          (div_le_div_of_nonneg_right (by norm_num) (by positivity) : (1 : ℝ) / (2 : ℝ) ^ (skH W k) ≤ 2 / (2 : ℝ) ^ (skH W k)))
      simpa only [show (14 : ℝ) * (2 / (2 : ℝ) ^ (skH W k)) = 28 / (2 : ℝ) ^ (skH W k) by ring] using herr)
  have hfix := zRotMat_skCompileOne (skCap W k) (skK W k) (projUnit2P (pn.2.1, (pn.2.2, skP2 W k)))
    (-Real.sqrt ((2 ^ prepM N : ℕ) / (4 * N)))
    (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N))) (28 / (2 : ℝ) ^ (skH W k))
    (skCap_sk W k) (skCap_l02 W k) (projUnit2P_denom_pos _) (projUnit2P_normSq _)
    (quatZBitsOk_mono (skCap_qbits W k) (projUnit2P_bits pn.2.1 pn.2.2 (skP2 W k) (2 * skH W k) h2H_pos le_rfl hpn.2.2.1 hpn.2.2.2.1))
    (by
      have herr := projUnit2P_err hwz_fix pn.2.1 pn.2.2 (skP2 W k) hP2_pos (by positivity)
        hpn.2.2.1 hpn.2.2.2.1 (hpn.2.2.2.2.2.2.1.trans
          (div_le_div_of_nonneg_right (by norm_num) (by positivity) : (1 : ℝ) / (2 : ℝ) ^ (skH W k) ≤ 2 / (2 : ℝ) ^ (skH W k)))
        (hpn.2.2.2.2.2.2.2.trans
          (div_le_div_of_nonneg_right (by norm_num) (by positivity) : (1 : ℝ) / (2 : ℝ) ^ (skH W k) ≤ 2 / (2 : ℝ) ^ (skH W k)))
      simpa only [show (14 : ℝ) * (2 / (2 : ℝ) ^ (skH W k)) = 28 / (2 : ℝ) ^ (skH W k) by ring] using herr)
  exact ⟨⟨hphi.1, hphi.2⟩, ⟨hfix.1, hfix.2⟩⟩

private lemma skEps_bnd (W k : ℕ) :
    (2 * (skT W k : ℝ) ^ 2 + 2 * (skB W k : ℝ) + 5) *
      (28 / (2 : ℝ) ^ (skH W k) + (1 / 2 : ℝ) ^ (skK W k + 8)) ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hH_ge : skK W k + 8 ≤ skH W k := by dsimp only [skK, skH]; omega
  have hhalf_H : (1 / 2 : ℝ) ^ (skH W k) ≤ (1 / 2 : ℝ) ^ (skK W k + 8) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hH_ge
  have hε_le : 28 / (2 : ℝ) ^ (skH W k) + (1 / 2 : ℝ) ^ (skK W k + 8) ≤ 32 * (1 / 2 : ℝ) ^ (skK W k + 8) := by
    rw [div_eq_mul_one_div, show (1 : ℝ) / (2 : ℝ) ^ (skH W k) = (1 / 2 : ℝ) ^ (skH W k) by simp [one_div]]
    have hpos0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (skK W k + 8) := by positivity
    linarith only [hhalf_H, hpos0]
  have hpow_m : W + k + 7 ≤ 2 ^ (W + k + 4) := add_seven_le_pow2 (W + k)
  have hsq_m : ((W + k + 7 : ℕ) : ℝ) ^ 2 ≤ ((2 ^ (W + k + 4) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left hpow_m 2
  have hcoeff_nat : 2 * (skT W k) ^ 2 + 2 * (skB W k) + 5 ≤ 16 * (W + k + 7) ^ 2 := qft_coeff_bound W k
  have hcoeff : 2 * (skT W k : ℝ) ^ 2 + 2 * (skB W k : ℝ) + 5 ≤ (2 ^ (2 * (W + k) + 12) : ℝ) := by
    have h1 : 2 * (skT W k : ℝ) ^ 2 + 2 * (skB W k : ℝ) + 5 ≤ 16 * ((W + k + 7 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hcoeff_nat
    have h2 : (16 : ℝ) * ((2 ^ (W + k + 4) : ℕ) : ℝ) ^ 2 = (2 ^ (2 * (W + k) + 12) : ℝ) := by
      push_cast
      calc (16 : ℝ) * ((2 : ℝ) ^ (W + k + 4)) ^ 2
          = (2 : ℝ) ^ 4 * (2 : ℝ) ^ ((W + k + 4) * 2) := by rw [← pow_mul]; norm_num
        _ = (2 : ℝ) ^ (4 + (W + k + 4) * 2) := (pow_add _ _ _).symm
        _ = (2 : ℝ) ^ (2 * (W + k) + 12) := by congr 1; linarith only []
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hsq_m (by norm_num : (0 : ℝ) ≤ 16)]
  have hksk_eq : (1 / 2 : ℝ) ^ (skK W k + 8) = (1 / 2 : ℝ) ^ (2 * (W + k) + 12) * (1 / 2 : ℝ) ^ (k + 16) := by
    rw [← pow_add]; congr 1; dsimp only [skK]; ring
  calc (2 * (skT W k : ℝ) ^ 2 + 2 * (skB W k : ℝ) + 5) *
        (28 / (2 : ℝ) ^ (skH W k) + (1 / 2 : ℝ) ^ (skK W k + 8))
      ≤ (2 ^ (2 * (W + k) + 12) : ℝ) * (32 * (1 / 2 : ℝ) ^ (skK W k + 8)) :=
        mul_le_mul hcoeff hε_le (by positivity) (by positivity)
    _ = (2 ^ (2 * (W + k) + 12) * (1 / 2 : ℝ) ^ (2 * (W + k) + 12)) * (32 * (1 / 2 : ℝ) ^ (k + 16)) := by
        rw [hksk_eq]; ring
    _ = 1 * (32 * (1 / 2 : ℝ) ^ (k + 16)) := by rw [← mul_pow]; norm_num
    _ = (1 / 2 : ℝ) ^ (k + 11) := by
        rw [one_mul, show k + 16 = (k + 11) + 5 by linarith only [], pow_add]; ring
    _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) by rw [pow_succ']]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_left (by decide : 1 ≤ 11) k)

private lemma skEnc_eq (W k N : ℕ)
    (hphi_len : (skCPhi W k N).length ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4)
    (hfix_len : (skCFix W k N).length ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4)
    (hrot_len : ∀ j ≤ skT W k + 1, (skRotCirc W k j).length ≤ 50 * l₀ * (skK W k + 8 + C₀) ^ 4) :
    skRotFun (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) =
      encCirc ([skCPhi W k N, skCFix W k N] ++ (List.range (skT W k + 2)).map (skRotCirc W k)) := by
  have hH_pos : 1 ≤ skH W k := by dsimp only [skH]; omega
  have htbl := rotTable_spec (skCap W k) (skH W k) (skT W k) hH_pos (skCap_t W k)
  have hP2_eq : pow2Cap (skCap W k) (2 * skH W k) = skP2 W k := pow2Cap_eq (skCap_P2 W k)
  have hdepth_eq : nOfM (skCap W k) (skK W k + 8 + C₀) = skDepth W k :=
    nOfM_eq_n_of_k (skCap W k) (skK W k) (skCap_nOfM W k)
  rw [skRotFun_eval]
  rw [skCap_def]
  unfold skRotCore
  dsimp only
  rw [hP2_eq, hdepth_eq]
  have hphi_raw : qftModPhiFixP W k N (skCap W k) false = (skCPhi W k N).map rawOfInstr := by
    unfold qftModPhiFixP; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hP2_eq, hdepth_eq, ← wordToRawP_eq]; rfl
  have hfix_raw : qftModPhiFixP W k N (skCap W k) true = (skCFix W k N).map rawOfInstr := by
    unfold qftModPhiFixP; dsimp only; simp only [↓reduceIte]
    rw [hP2_eq, hdepth_eq, ← wordToRawP_eq]; rfl
  have hrots_flat : (rotRawsP (skCap W k) (skP2 W k) (skDepth W k) (skT W k)).flatMap (encRawLayerP (skCap W k)) =
      ((List.range (skT W k + 2)).map (fun j => encLayer (skRotCirc W k j))).flatten := by
    change ((rotRawsP (skCap W k) (skP2 W k) (skDepth W k) (skT W k)).map (encRawLayerP (skCap W k))).flatten = _
    congr 1
    have hrot_len_eq : (rotRawsP (skCap W k) (skP2 W k) (skDepth W k) (skT W k)).length = skT W k + 2 := by
      unfold rotRawsP; rw [List.length_map, htbl.1]
    apply List.ext_getElem
    · rw [List.length_map, hrot_len_eq, List.length_map, List.length_range]
    · intro j hj1 hj2
      have hj_lt : j < skT W k + 2 := by simpa using hj2
      have hj_tbl : j < (rotTable (skCap W k) (skP2 W k) (skT W k)).length := by rw [htbl.1]; exact hj_lt
      have hr_get : (rotRawsP (skCap W k) (skP2 W k) (skDepth W k) (skT W k))[j]'(by rw [hrot_len_eq]; exact hj_lt) =
          (skRotCirc W k j).map rawOfInstr := by
        have hgd := rotRawsP_getD (skCap W k) (skP2 W k) (skDepth W k) (skT W k) j hj_tbl
        rw [List.head?_drop, List.getElem?_eq_getElem (by rw [hrot_len_eq]; exact hj_lt)] at hgd
        simpa [skRotCirc] using hgd
      simp only [List.getElem_map, List.getElem_range, hr_get]
      exact encRawLayerP_eq (skCap W k) (skCap_m1 W k) (skRotCirc W k j) (skCap_len_cap W k _ (hrot_len j (by omega)))
  rw [hphi_raw, hfix_raw, hrots_flat]
  rw [encNatCap_eq (skCap W k) (skT W k + 4) (skCap_t4 W k)]
  rw [encRawLayerP_eq (skCap W k) (skCap_m1 W k) (skCPhi W k N) (skCap_len_cap W k _ hphi_len)]
  rw [encRawLayerP_eq (skCap W k) (skCap_m1 W k) (skCFix W k N) (skCap_len_cap W k _ hfix_len)]
  unfold encCirc encStr
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [show 2 + (skT W k + 2) = skT W k + 4 by omega]

private lemma zRotMat_eq_mat (w z : ℝ) :
    zRotMat w z = Matrix.of fun q1 q2 : Qubits 1 =>
      if q1 = q2 then (if q1 0 then (w : ℂ) + (z : ℂ) * Complex.I else (w : ℂ) - (z : ℂ) * Complex.I) else 0 := by
  ext q1 q2
  by_cases hq : q1 = q2
  · subst hq; cases h0 : q1 0 <;> simp [zRotMat, mat1, h0, mul_comm Complex.I]
  · simp only [Matrix.of_apply, if_neg hq]
    have hq0 : q1 0 ≠ q2 0 := fun h => hq (by ext i; fin_cases i; exact h)
    cases h0 : q1 0 <;> cases h1 : q2 0 <;> simp_all [zRotMat, mat1]

attribute [irreducible] skCPhi skCFix skRotCirc

theorem solution :
    ∃ (f : Str → Str) (C : ℕ), PolyTimeComputable f ∧
      ∀ (W k N : ℕ), 1 ≤ N → N ≤ 2 ^ W →
        ∃ (c_phi c_fix : List (Instr 1)) (rotCircs : ℕ → List (Instr 1)),
          let t := 2 * W + 2 * k + 12
          let b := W + k + 10
          let H := 2 * W + 3 * k + 30
          let k_sk := 2 * W + 3 * k + 20
          let ε_sk : ℝ := 28 / (2 : ℝ) ^ H + (1 / 2 : ℝ) ^ (k_sk + 8)
          let m := Nat.clog 2 (4 * N) - 2
          let M : ℝ := (2 ^ m : ℕ)
          f (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) =
            encCirc ([c_phi, c_fix] ++ (List.range (t + 2)).map rotCircs) ∧
          c_phi.length ≤ C * (W + k + C) ^ 4 ∧
          c_fix.length ≤ C * (W + k + C) ^ 4 ∧
          (∀ j ≤ t + 1, (rotCircs j).length ≤ C * (W + k + C) ^ 4) ∧
          (2 * (t : ℝ) ^ 2 + 2 * (b : ℝ) + 5) * ε_sk ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ∧
          (∀ j ≤ t + 1, Implements (circUnitary (rotCircs j)) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (Real.cos (Real.pi / (2 : ℝ) ^ j) : ℂ) + (Real.sin (Real.pi / (2 : ℝ) ^ j) : ℂ) * Complex.I else (Real.cos (Real.pi / (2 : ℝ) ^ j) : ℂ) - (Real.sin (Real.pi / (2 : ℝ) ^ j) : ℂ) * Complex.I) else 0) ε_sk) ∧
          Implements (circUnitary c_phi) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) + (Real.sqrt (M / (4 * N)) : ℂ) * Complex.I else (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) - (Real.sqrt (M / (4 * N)) : ℂ) * Complex.I) else 0) ε_sk ∧
          Implements (circUnitary c_fix) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (-Real.sqrt (M / (4 * N)) : ℂ) + (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) * Complex.I else (-Real.sqrt (M / (4 * N)) : ℂ) - (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) * Complex.I) else 0) ε_sk := by
  refine ⟨skRotFun, C_sk_out, polyTime_of_poly skRotFun_poly, fun W k N hN1 hNW => ?_⟩
  refine ⟨skCPhi W k N, skCFix W k N, skRotCirc W k, ?_⟩
  dsimp only
  have hrot := skRot_err_bnd W k
  have hpf := skPhiFix_err_bnd W k N hN1 hNW
  have hm_eq : Nat.clog 2 (4 * N) - 2 = prepM N := (prepM_eq_clog N hN1).symm
  refine ⟨skEnc_eq W k N hpf.1.1 hpf.2.1 (fun j hj => (hrot j hj).1),
    skLen_out W k _ hpf.1.1, skLen_out W k _ hpf.2.1, fun j hj => skLen_out W k _ (hrot j hj).1,
    skEps_bnd W k, ?_, ?_, ?_⟩
  · intro j hj
    rw [← zRotMat_eq_mat]
    exact implements_self_of_specNorm_le _ _ _ (hrot j hj).2
  · rw [hm_eq, ← zRotMat_eq_mat]
    exact implements_self_of_specNorm_le _ _ _ hpf.1.2
  · rw [hm_eq]
    have hz := zRotMat_eq_mat (-Real.sqrt (((2 ^ prepM N : ℕ) : ℝ) / (4 * N)))
      (Real.sqrt ((4 * (N : ℝ) - (2 ^ prepM N : ℕ)) / (4 * N)))
    simp only [Complex.ofReal_neg] at hz
    rw [← hz]
    exact implements_self_of_specNorm_le _ _ _ hpf.2.2

