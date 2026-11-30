-- Prove2me | solution 1 for GL2QFT.Circuits.sk_gc_poly_spec
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T17:32:26.82784+00:00
-- url     : https://prove2.me/submissions/5796bdca-d215-4c26-9589-67597ae0ce87

import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator BigOperators
open QAlgorithms SKAlgorithm.Qudit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

namespace GL2QFT_SK_GC_Helper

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

abbrev Q4Z := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZ := Q4Z × ℕ

lemma quatMul_assoc (a b c : Quat) : quatMul (quatMul a b) c = quatMul a (quatMul b c) := by
  ext <;> simp [quatMul] <;> ring

lemma quatMul_one_right (a : Quat) : quatMul a ⟨1, 0, 0, 0⟩ = a := by
  ext <;> simp [quatMul]

lemma quatMul_one_left (a : Quat) : quatMul ⟨1, 0, 0, 0⟩ a = a := by
  ext <;> simp [quatMul]


def quatZOne : QuatZ := (((1, 0), (0, 0)), 1)
def quatZConj (q : QuatZ) : QuatZ := (((q.1.1.1, -q.1.1.2), (-q.1.2.1, -q.1.2.2)), q.2)

def quatZVal (q : QuatZ) : Quat :=
  ⟨(q.1.1.1 : ℝ) / q.2, (q.1.1.2 : ℝ) / q.2, (q.1.2.1 : ℝ) / q.2, (q.1.2.2 : ℝ) / q.2⟩

@[simp] lemma quatZVal_one : quatZVal quatZOne = ⟨1, 0, 0, 0⟩ := by
  simp [quatZVal, quatZOne]

@[simp] lemma quatZVal_conj (q : QuatZ) : quatZVal (quatZConj q) = quatConj (quatZVal q) := by
  ext <;> simp [quatZVal, quatZConj, quatConj] <;> ring

def gcCoreLarge (P R : ℕ) (iq1 iq2 iq3 : ℤ) : QuatZ × QuatZ :=
  let a : ℤ := if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2
  let b : ℤ := if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3
  let c : ℤ := if 0 ≤ iq3 then iq1 else 0
  let d : ℤ := if 0 ≤ iq3 then 0 else iq1
  let D2 : ℤ := a * a + b * b + c * c + d * d
  let u1 : ℤ := a * a + b * b - c * c - d * d
  let u2 : ℤ := 2 * (b * c + a * d)
  let u3 : ℤ := 2 * (b * d - a * c)
  let v1 : ℤ := 2 * (b * c - a * d)
  let v2 : ℤ := a * a - b * b + c * c - d * d
  let v3 : ℤ := 2 * (c * d + a * b)
  let bs : ℕ := 2 * P
  let as : ℕ := Nat.sqrt (2 * R * P)
  let B1 : ℕ := if as < bs then Nat.sqrt (bs * bs - as * as) else 0
  let p : ℤ := (as : ℤ)
  let q : ℤ := ((bs + B1 : ℕ) : ℤ)
  let nc : ℤ := q * q - p * p
  let ns : ℤ := 2 * p * q
  let D1 : ℤ := p * p + q * q
  let den : ℕ := (D1 * D2).natAbs
  ((((nc * D2, ns * u1), (ns * u2, ns * u3)), den),
   (((nc * D2, ns * v1), (ns * v2, ns * v3)), den))

def gcCore (P : ℕ) (iq1 iq2 iq3 : ℤ) : QuatZ × QuatZ :=
  let N : ℕ := (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs
  if N ≤ 16 * P then (quatZOne, quatZOne)
  else gcCoreLarge P (Nat.sqrt N) iq1 iq2 iq3

private lemma gcCoreLarge_D1_D2_pos (P R : ℕ) (hP : 0 < P) (hR : 4 ≤ R) (iq1 iq2 iq3 : ℤ) :
    let a : ℤ := if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2
    let b : ℤ := if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3
    let c : ℤ := if 0 ≤ iq3 then iq1 else 0
    let d : ℤ := if 0 ≤ iq3 then 0 else iq1
    let bs : ℕ := 2 * P
    let as : ℕ := Nat.sqrt (2 * R * P)
    let B1 : ℕ := if as < bs then Nat.sqrt (bs * bs - as * as) else 0
    let p : ℤ := (as : ℤ)
    let q : ℤ := ((bs + B1 : ℕ) : ℤ)
    1 ≤ p * p + q * q ∧ 1 ≤ a * a + b * b + c * c + d * d := by
  dsimp only
  have hD1 : 1 ≤ ((Nat.sqrt (2 * R * P) : ℤ) * (Nat.sqrt (2 * R * P) : ℤ) +
      ((2 * P + if Nat.sqrt (2 * R * P) < 2 * P then Nat.sqrt (2 * P * (2 * P) - Nat.sqrt (2 * R * P) * Nat.sqrt (2 * R * P)) else 0 : ℕ) : ℤ) *
      ((2 * P + if Nat.sqrt (2 * R * P) < 2 * P then Nat.sqrt (2 * P * (2 * P) - Nat.sqrt (2 * R * P) * Nat.sqrt (2 * R * P)) else 0 : ℕ) : ℤ)) := by
    have hq2 : 2 ≤ 2 * P + if Nat.sqrt (2 * R * P) < 2 * P then
        Nat.sqrt (2 * P * (2 * P) - Nat.sqrt (2 * R * P) * Nat.sqrt (2 * R * P)) else 0 :=
      le_trans (by omega) (Nat.le_add_right _ _)
    have hqz : (1 : ℤ) ≤ ((2 * P + if Nat.sqrt (2 * R * P) < 2 * P then
        Nat.sqrt (2 * P * (2 * P) - Nat.sqrt (2 * R * P) * Nat.sqrt (2 * R * P)) else 0 : ℕ) : ℤ) := by
      exact_mod_cast le_trans (by decide : 1 ≤ 2) hq2
    have hqq : (1 : ℤ) ≤ _ * _ := one_le_mul_of_one_le_of_one_le hqz hqz
    linarith only [hqq, mul_self_nonneg (Nat.sqrt (2 * R * P) : ℤ)]
  have hD2 : 1 ≤ (if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2) * (if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2) +
      (if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3) * (if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3) +
      (if 0 ≤ iq3 then iq1 else 0) * (if 0 ≤ iq3 then iq1 else 0) +
      (if 0 ≤ iq3 then 0 else iq1) * (if 0 ≤ iq3 then 0 else iq1) := by
    by_cases hz : 0 ≤ iq3
    · simp only [hz, ↓reduceIte]
      have ha1 : (1 : ℤ) ≤ (R : ℤ) + iq3 := by omega
      have haa : 1 ≤ ((R : ℤ) + iq3) * ((R : ℤ) + iq3) := one_le_mul_of_one_le_of_one_le ha1 ha1
      linarith only [haa, mul_self_nonneg (-iq2), mul_self_nonneg iq1, mul_self_nonneg (0 : ℤ)]
    · simp only [hz, ↓reduceIte]
      have hb1 : (1 : ℤ) ≤ (R : ℤ) - iq3 := by omega
      have hbb : 1 ≤ ((R : ℤ) - iq3) * ((R : ℤ) - iq3) := one_le_mul_of_one_le_of_one_le hb1 hb1
      linarith only [hbb, mul_self_nonneg (-iq2), mul_self_nonneg (0 : ℤ), mul_self_nonneg iq1]
  exact ⟨hD1, hD2⟩

lemma gcCore_denom_pos {P : ℕ} (hP : 0 < P) (iq1 iq2 iq3 : ℤ) :
    0 < (gcCore P iq1 iq2 iq3).1.2 ∧ 0 < (gcCore P iq1 iq2 iq3).2.2 := by
  unfold gcCore
  dsimp only
  split_ifs with hN
  · exact ⟨by simp [quatZOne], by simp [quatZOne]⟩
  · unfold gcCoreLarge
    have hR : 4 ≤ Nat.sqrt (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs := Nat.le_sqrt.mpr (by omega)
    obtain ⟨hD1, hD2⟩ := gcCoreLarge_D1_D2_pos P (Nat.sqrt (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs) hP hR iq1 iq2 iq3
    have hpos := mul_pos (lt_of_lt_of_le Int.zero_lt_one hD1) (lt_of_lt_of_le Int.zero_lt_one hD2)
    exact ⟨Int.natAbs_pos.mpr hpos.ne', Int.natAbs_pos.mpr hpos.ne'⟩

private lemma quatZ_of_S1_S2 (p qZ a b c d : ℤ)
    (hD1 : 0 < p * p + qZ * qZ) (hD2 : 0 < a * a + b * b + c * c + d * d) :
    let D1 := p * p + qZ * qZ
    let D2 := a * a + b * b + c * c + d * d
    let nc := qZ * qZ - p * p
    let ns := 2 * p * qZ
    let u1 := a * a + b * b - c * c - d * d
    let u2 := 2 * (b * c + a * d)
    let u3 := 2 * (b * d - a * c)
    let v1 := 2 * (b * c - a * d)
    let v2 := a * a - b * b + c * c - d * d
    let v3 := 2 * (c * d + a * b)
    let den := (D1 * D2).natAbs
    quatNormSq (quatZVal (((nc * D2, ns * u1), (ns * u2, ns * u3)), den)) = 1 ∧
    quatNormSq (quatZVal (((nc * D2, ns * v1), (ns * v2, ns * v3)), den)) = 1 := by
  dsimp only
  have hpos := mul_pos hD1 hD2
  have hden : (((p * p + qZ * qZ) * (a * a + b * b + c * c + d * d)).natAbs : ℝ) =
      ((p * p + qZ * qZ : ℤ) : ℝ) * ((a * a + b * b + c * c + d * d : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]; push_cast; rfl
  have hne : ((p * p + qZ * qZ : ℤ) : ℝ) * ((a * a + b * b + c * c + d * d : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  constructor <;> · simp only [quatZVal, quatNormSq]; rw [hden]; field_simp; push_cast; ring

lemma gcCore_normSq {P : ℕ} (hP : 0 < P) (iq1 iq2 iq3 : ℤ) :
    quatNormSq (quatZVal (gcCore P iq1 iq2 iq3).1) = 1 ∧
    quatNormSq (quatZVal (gcCore P iq1 iq2 iq3).2) = 1 := by
  unfold gcCore
  dsimp only
  split_ifs with hN
  · simp [quatZOne, quatZVal, quatNormSq]
  · unfold gcCoreLarge
    have hR : 4 ≤ Nat.sqrt (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs := Nat.le_sqrt.mpr (by omega)
    obtain ⟨hD1, hD2⟩ := gcCoreLarge_D1_D2_pos P (Nat.sqrt (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs) hP hR iq1 iq2 iq3
    exact quatZ_of_S1_S2 _ _ _ _ _ _ (lt_of_lt_of_le Int.zero_lt_one hD1) (lt_of_lt_of_le Int.zero_lt_one hD2)

private lemma cs_r3 (a1 a2 a3 b1 b2 b3 : ℝ) :
    (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  have hid : (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
      (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by ring
  linarith only [hid, sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]

private lemma norm3_triangle (a1 a2 a3 b1 b2 b3 : ℝ) :
    |Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)| ≤
      Real.sqrt ((a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2) := by
  have ha : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hb : 0 ≤ b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hab : 0 ≤ (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hcs := cs_r3 a1 a2 a3 b1 b2 b3
  have hprod : a1 * b1 + a2 * b2 + a3 * b3 ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le hcs
  have hneg : -(a1 * b1 + a2 * b2 + a3 * b3) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le (by linarith only [hcs])
  have hdiff : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2 =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - 2 * (a1 * b1 + a2 * b2 + a3 * b3) := by ring
  have hsq : (Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ^ 2 ≤
      (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, hdiff]; linarith only [hprod]
  have hsq2 : (Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ^ 2 ≤
      (Real.sqrt ((a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hab]; exact hsq
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq2 (Real.sqrt_nonneg _))

private lemma norm3_add_le (a1 a2 a3 b1 b2 b3 : ℝ) :
    Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  have ha : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hb : 0 ≤ b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hcs := cs_r3 a1 a2 a3 b1 b2 b3
  have hprod : a1 * b1 + a2 * b2 + a3 * b3 ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le hcs
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hid1 : (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + 2 * (a1 * b1 + a2 * b2 + a3 * b3) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by ring
  have hid2 : (Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ^ 2 =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + 2 * (Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) +
      (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  linarith only [hid1, hid2, hprod]

private lemma quatMul_cs_aux (c s x1 x2 x3 w1 w2 w3 : ℝ) :
    quatMul ⟨c ^ 2, c * s * x1 + s ^ 2 * w1, c * s * x2 + s ^ 2 * w2, c * s * x3 + s ^ 2 * w3⟩
      ⟨c ^ 2, -c * s * x1 + s ^ 2 * w1, -c * s * x2 + s ^ 2 * w2, -c * s * x3 + s ^ 2 * w3⟩ =
    ⟨c ^ 4 + c ^ 2 * s ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) - s ^ 4 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2),
     2 * c ^ 2 * s ^ 2 * w1 - 2 * c * s ^ 3 * (w2 * x3 - w3 * x2),
     2 * c ^ 2 * s ^ 2 * w2 - 2 * c * s ^ 3 * (w3 * x1 - w1 * x3),
     2 * c ^ 2 * s ^ 2 * w3 - 2 * c * s ^ 3 * (w1 * x2 - w2 * x1)⟩ := by
  refine Quat.ext ?_ ?_ ?_ ?_ <;> dsimp only [quatMul] <;> ring

private lemma comm_quat_formula (c s u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1)
    (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1)
    (huv : u1 * v1 + u2 * v2 + u3 * v3 = 0)
    (hw1 : w1 = u2 * v3 - u3 * v2)
    (hw2 : w2 = u3 * v1 - u1 * v3)
    (hw3 : w3 = u1 * v2 - u2 * v1) :
    let V : Quat := ⟨c, s * u1, s * u2, s * u3⟩
    let W : Quat := ⟨c, s * v1, s * v2, s * v3⟩
    quatMul (quatMul (quatMul V W) (quatConj V)) (quatConj W) =
      ⟨1 - 2 * s ^ 4,
       2 * c * s ^ 3 * (u1 - v1) + 2 * c ^ 2 * s ^ 2 * w1,
       2 * c * s ^ 3 * (u2 - v2) + 2 * c ^ 2 * s ^ 2 * w2,
       2 * c * s ^ 3 * (u3 - v3) + 2 * c ^ 2 * s ^ 2 * w3⟩ := by
  dsimp only
  have h1 : quatMul ⟨c, s * u1, s * u2, s * u3⟩ ⟨c, s * v1, s * v2, s * v3⟩ =
      ⟨c ^ 2, c * s * (u1 + v1) + s ^ 2 * w1, c * s * (u2 + v2) + s ^ 2 * w2,
        c * s * (u3 + v3) + s ^ 2 * w3⟩ := by
    refine Quat.ext ?_ ?_ ?_ ?_ <;> dsimp only [quatMul]
    · calc c * c - s * u1 * (s * v1) - s * u2 * (s * v2) - s * u3 * (s * v3)
          = c ^ 2 - s ^ 2 * (u1 * v1 + u2 * v2 + u3 * v3) := by ring
        _ = c ^ 2 := by rw [huv]; ring
    · rw [hw1]; ring
    · rw [hw2]; ring
    · rw [hw3]; ring
  have h2 : quatMul (quatConj ⟨c, s * u1, s * u2, s * u3⟩) (quatConj ⟨c, s * v1, s * v2, s * v3⟩) =
      ⟨c ^ 2, -c * s * (u1 + v1) + s ^ 2 * w1, -c * s * (u2 + v2) + s ^ 2 * w2,
        -c * s * (u3 + v3) + s ^ 2 * w3⟩ := by
    refine Quat.ext ?_ ?_ ?_ ?_ <;> dsimp only [quatMul, quatConj]
    · calc c * c - -(s * u1) * -(s * v1) - -(s * u2) * -(s * v2) - -(s * u3) * -(s * v3)
          = c ^ 2 - s ^ 2 * (u1 * v1 + u2 * v2 + u3 * v3) := by ring
        _ = c ^ 2 := by rw [huv]; ring
    · rw [hw1]; ring
    · rw [hw2]; ring
    · rw [hw3]; ring
  rw [quatMul_assoc, h1, h2, quatMul_cs_aux]
  have hw_sq : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1 := by
    rw [hw1, hw2, hw3]
    calc (u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2
        = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) - (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 := by ring
      _ = 1 := by rw [hu, hv, huv]; ring
  have hx_sq : (u1 + v1) ^ 2 + (u2 + v2) ^ 2 + (u3 + v3) ^ 2 = 2 := by
    calc (u1 + v1) ^ 2 + (u2 + v2) ^ 2 + (u3 + v3) ^ 2
        = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) + (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) + 2 * (u1 * v1 + u2 * v2 + u3 * v3) := by ring
      _ = 2 := by rw [hu, hv, huv]; ring
  have hcross1 : w2 * (u3 + v3) - w3 * (u2 + v2) = v1 - u1 := by
    rw [hw2, hw3]
    calc (u3 * v1 - u1 * v3) * (u3 + v3) - (u1 * v2 - u2 * v1) * (u2 + v2)
        = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * v1 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * u1 +
            (u1 * v1 + u2 * v2 + u3 * v3) * (v1 - u1) := by ring
      _ = v1 - u1 := by rw [hu, hv, huv]; ring
  have hcross2 : w3 * (u1 + v1) - w1 * (u3 + v3) = v2 - u2 := by
    rw [hw3, hw1]
    calc (u1 * v2 - u2 * v1) * (u1 + v1) - (u2 * v3 - u3 * v2) * (u3 + v3)
        = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * v2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * u2 +
            (u1 * v1 + u2 * v2 + u3 * v3) * (v2 - u2) := by ring
      _ = v2 - u2 := by rw [hu, hv, huv]; ring
  have hcross3 : w1 * (u2 + v2) - w2 * (u1 + v1) = v3 - u3 := by
    rw [hw1, hw2]
    calc (u2 * v3 - u3 * v2) * (u2 + v2) - (u3 * v1 - u1 * v3) * (u1 + v1)
        = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * v3 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * u3 +
            (u1 * v1 + u2 * v2 + u3 * v3) * (v3 - u3) := by ring
      _ = v3 - u3 := by rw [hu, hv, huv]; ring
  refine Quat.ext ?_ ?_ ?_ ?_
  · rw [hx_sq, hw_sq]
    calc c ^ 4 + c ^ 2 * s ^ 2 * 2 - s ^ 4 * 1 = (c ^ 2 + s ^ 2) ^ 2 - 2 * s ^ 4 := by ring
      _ = 1 - 2 * s ^ 4 := by rw [hcs]; ring
  · rw [hcross1]; ring
  · rw [hcross2]; ring
  · rw [hcross3]; ring

private lemma floor_coord_err {P : ℕ} (hP : (0 : ℝ) < P) (x : ℝ) :
    |(Int.floor ((P : ℝ) * x) : ℝ) / P - x| ≤ 1 / P := by
  have hlo := Int.floor_le ((P : ℝ) * x)
  have hhi := Int.lt_floor_add_one ((P : ℝ) * x)
  rw [abs_le]
  constructor
  · calc -(1 / (P : ℝ)) = ((P : ℝ) * x - 1) / P - x := by field_simp; ring
      _ ≤ (Int.floor ((P : ℝ) * x) : ℝ) / P - x := by gcongr; linarith
  · calc (Int.floor ((P : ℝ) * x) : ℝ) / P - x ≤ ((P : ℝ) * x) / P - x := by gcongr
      _ = 0 := by field_simp; ring
      _ ≤ 1 / (P : ℝ) := by positivity

private lemma gc_small_eq {P : ℕ} (hP : 0 < P) {iq1 iq2 iq3 : ℤ}
    (hsmall : (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs ≤ 16 * P) :
    quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP iq1 iq2 iq3).1 = 1 ∧
    quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP iq1 iq2 iq3).2 = 1 := by
  have h1 : (gcCore P iq1 iq2 iq3).1 = quatZOne := by simp [gcCore, hsmall]
  have h2 : (gcCore P iq1 iq2 iq3).2 = quatZOne := by simp [gcCore, hsmall]
  constructor <;>
  · ext a b
    change (quatMat (quatZVal _)) a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b
    first | rw [h1] | rw [h2]
    fin_cases a <;> fin_cases b <;> simp [quatMat, quatZVal_one]

private lemma gcCore_large_eq {P N R : ℕ} {iq1 iq2 iq3 : ℤ}
    (hN_def : N = (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs)
    (hsmall : ¬ N ≤ 16 * P) (hR_def : R = N.sqrt)
    (has : Nat.sqrt (2 * R * P) < 2 * P)
    {a b c d D2 u1 u2 u3 v1 v2 v3 : ℤ}
    (ha : a = if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2)
    (hb : b = if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3)
    (hc : c = if 0 ≤ iq3 then iq1 else 0)
    (hd : d = if 0 ≤ iq3 then 0 else iq1)
    (hD2 : D2 = a * a + b * b + c * c + d * d)
    (hu1 : u1 = a * a + b * b - c * c - d * d)
    (hu2 : u2 = 2 * (b * c + a * d))
    (hu3 : u3 = 2 * (b * d - a * c))
    (hv1 : v1 = 2 * (b * c - a * d))
    (hv2 : v2 = a * a - b * b + c * c - d * d)
    (hv3 : v3 = 2 * (c * d + a * b))
    {bs as B1 : ℕ} {p qZ nc ns D1 : ℤ}
    (hbs : bs = 2 * P) (has_eq : as = Nat.sqrt (2 * R * P))
    (hB1 : B1 = Nat.sqrt (bs * bs - as * as))
    (hp : p = (as : ℤ)) (hq : qZ = ((bs + B1 : ℕ) : ℤ))
    (hnc : nc = qZ * qZ - p * p) (hns : ns = 2 * p * qZ) (hD1 : D1 = p * p + qZ * qZ) :
    gcCore P iq1 iq2 iq3 =
      ((((nc * D2, ns * u1), (ns * u2, ns * u3)), (D1 * D2).natAbs),
       (((nc * D2, ns * v1), (ns * v2, ns * v3)), (D1 * D2).natAbs)) := by
  subst hD1 hns hnc hq hp hB1 has_eq hbs hv3 hv2 hv1 hu3 hu2 hu1 hD2 hd hc hb ha
  dsimp only [gcCore]
  rw [← hN_def, if_neg hsmall, ← hR_def]
  dsimp only [gcCoreLarge]
  rw [if_pos has]

private lemma quatSU_congr {a b : Quat} (hab : a = b) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1) :
    quatSU a ha = quatSU b hb := by
  subst hab; rfl

private lemma sq_le_of_abs_le {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs x, sq, sq]
  exact mul_self_le_mul_self (abs_nonneg x) h

private lemma gc_large_R_bounds (P N R : ℕ) (ε r : ℝ) (iq1 iq2 iq3 : ℤ) (qx qy qz : ℝ)
    (hPR_pos : (0 : ℝ) < P) (hPR_ge : (16384 : ℝ) ≤ P)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4)
    (hr_eq : r = Real.sqrt (qx ^ 2 + qy ^ 2 + qz ^ 2)) (hr_lt_eps : r < ε)
    (hN_gt : 16 * P < N) (hR2_le : R ^ 2 ≤ N) (hN_lt_R1 : N < (R + 1) ^ 2)
    (hNR : (N : ℝ) = (iq1 : ℝ) ^ 2 + iq2 ^ 2 + iq3 ^ 2)
    (hd_err : Real.sqrt (((iq1 : ℝ) / P - qx) ^ 2 + ((iq2 : ℝ) / P - qy) ^ 2 + ((iq3 : ℝ) / P - qz) ^ 2) ≤ 2 / P) :
    3 * Real.sqrt P ≤ R ∧ (0 : ℝ) < R ∧ |((R : ℝ) / P) - r| ≤ 3 / P ∧ 0 < r ∧
    (R : ℝ) / P ≤ 1 / 50 ∧ Nat.sqrt (2 * R * P) < 2 * P := by
  have h16_lt : (4 * Real.sqrt P) ^ 2 < ((R : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hPR_pos.le]
    have h1 : (16 * P : ℝ) < N := by exact_mod_cast hN_gt
    have h2 : (N : ℝ) < ((R : ℝ) + 1) ^ 2 := by exact_mod_cast hN_lt_R1
    linarith only [h1, h2]
  have h4_lt : 4 * Real.sqrt P < (R : ℝ) + 1 := by
    have hlo : (0 : ℝ) ≤ 4 * Real.sqrt P := by positivity
    have hhi : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
    exact (sq_lt_sq₀ hlo hhi).mp h16_lt
  have hsqrt_ge : 128 ≤ Real.sqrt P := by
    have hsq128 : (128 : ℝ) ^ 2 ≤ P := by
      calc (128 : ℝ) ^ 2 = 16384 := by norm_num
        _ ≤ P := hPR_ge
    exact Real.le_sqrt_of_sq_le hsq128
  have hR_ge_3sqrt : 3 * Real.sqrt P ≤ R := by linarith only [h4_lt, hsqrt_ge]
  have hRR_pos : (0 : ℝ) < R := by linarith only [hR_ge_3sqrt, Real.sqrt_pos.mpr hPR_pos]
  have hrN_err : |((R : ℝ) / P) - r| ≤ 3 / P := by
    set r_til := Real.sqrt (((iq1 : ℝ) / P) ^ 2 + ((iq2 : ℝ) / P) ^ 2 + ((iq3 : ℝ) / P) ^ 2)
    have hrN_eq : (N : ℝ) / (P : ℝ) ^ 2 = ((iq1 : ℝ) / P) ^ 2 + ((iq2 : ℝ) / P) ^ 2 + ((iq3 : ℝ) / P) ^ 2 := by
      rw [hNR]; ring
    have hrtil_eq : r_til = Real.sqrt N / P := by
      dsimp [r_til]
      rw [← hrN_eq, Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_sq hPR_pos.le]
    have hR_le : (R : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hR2_le)
    have hN_lt : Real.sqrt N < (R : ℝ) + 1 := by
      have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      exact Real.sqrt_lt' hR1_pos |>.mpr (by exact_mod_cast hN_lt_R1)
    have hrtil_err : |((R : ℝ) / P) - r_til| ≤ 1 / P := by
      rw [hrtil_eq, abs_le]
      constructor
      · calc -(1 / (P : ℝ)) = ((R : ℝ) - ((R : ℝ) + 1)) / P := by field_simp; ring
          _ ≤ ((R : ℝ) - Real.sqrt N) / P := by gcongr
          _ = (R : ℝ) / P - Real.sqrt N / P := by ring
      · calc (R : ℝ) / P - Real.sqrt N / P = ((R : ℝ) - Real.sqrt N) / P := by ring
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hR_le) hPR_pos.le
          _ ≤ 1 / (P : ℝ) := by positivity
    have htri := norm3_triangle ((iq1 : ℝ) / P) ((iq2 : ℝ) / P) ((iq3 : ℝ) / P) qx qy qz
    rw [← hr_eq] at htri
    have hr_diff : |r_til - r| ≤ 2 / P := htri.trans hd_err
    have htri2 := abs_sub_le ((R : ℝ) / P) r_til r
    have hsum3 : 1 / (P : ℝ) + 2 / (P : ℝ) = 3 / (P : ℝ) := by ring
    linarith only [hrtil_err, hr_diff, htri2, hsum3]
  have hr_pos : 0 < r := by
    have h1 : 3 / Real.sqrt P ≤ (R : ℝ) / P := by
      rw [le_div_iff₀ hPR_pos]
      calc 3 / Real.sqrt P * P = 3 * (Real.sqrt P * Real.sqrt P / Real.sqrt P) := by
            rw [Real.mul_self_sqrt hPR_pos.le]; ring
        _ = 3 * Real.sqrt P := by have := Real.sqrt_pos.mpr hPR_pos; field_simp
        _ ≤ R := hR_ge_3sqrt
    have h2 : 3 / (P : ℝ) < 3 / Real.sqrt P := by
      have hP_s : 3 / (P : ℝ) = (3 / Real.sqrt P) / Real.sqrt P := by
        rw [div_div, Real.mul_self_sqrt hPR_pos.le]
      rw [hP_s, div_lt_iff₀ (Real.sqrt_pos.mpr hPR_pos)]
      have hs0 : 0 < 3 / Real.sqrt P := by positivity
      nlinarith only [hs0, hsqrt_ge]
    linarith only [h1, h2, (abs_le.mp hrN_err).2]
  have hRP_le : (R : ℝ) / P ≤ 1 / 50 := by
    have h1 : (R : ℝ) / P ≤ r + 3 / P := by linarith only [(abs_le.mp hrN_err).2]
    have h2 : 3 / (P : ℝ) ≤ 3 / 10000 * ε ^ 4 := by
      calc 3 / (P : ℝ) = 3 * (1 / (P : ℝ)) := by ring
        _ ≤ 3 * (1 / 10000 * ε ^ 4) := by gcongr
        _ = 3 / 10000 * ε ^ 4 := by ring
    have h3 : ε ^ 4 ≤ ε := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_le]
      nlinarith only [hε_pos, hε_le, hε2]
    linarith only [h1, h2, h3, hr_lt_eps, hε_le]
  have has_lt_bs : Nat.sqrt (2 * R * P) < 2 * P := by
    have h1 : (2 * R * P : ℝ) < (2 * P : ℝ) ^ 2 := by
      have h2R : (R : ℝ) ≤ 1 / 50 * (P : ℝ) := (div_le_iff₀ hPR_pos).mp hRP_le
      nlinarith only [h2R, hPR_pos, hPR_ge]
    have h1N : 2 * R * P < (2 * P) ^ 2 := by exact_mod_cast h1
    exact Nat.sqrt_lt'.mpr (by simpa [sq] using h1N)
  exact ⟨hR_ge_3sqrt, hRR_pos, hrN_err, hr_pos, hRP_le, has_lt_bs⟩

private lemma geom_int_ids (p qZ a b c d : ℤ) :
    let D1 := p * p + qZ * qZ
    let D2 := a * a + b * b + c * c + d * d
    let nc := qZ * qZ - p * p
    let ns := 2 * p * qZ
    let u1 := a * a + b * b - c * c - d * d
    let u2 := 2 * (b * c + a * d)
    let u3 := 2 * (b * d - a * c)
    let v1 := 2 * (b * c - a * d)
    let v2 := a * a - b * b + c * c - d * d
    let v3 := 2 * (c * d + a * b)
    let w1 := 2 * (b * d + a * c)
    let w2 := 2 * (c * d - a * b)
    let w3 := a * a - b * b - c * c + d * d
    nc * nc + ns * ns = D1 * D1 ∧
    u1 * u1 + u2 * u2 + u3 * u3 = D2 * D2 ∧
    v1 * v1 + v2 * v2 + v3 * v3 = D2 * D2 ∧
    u1 * v1 + u2 * v2 + u3 * v3 = 0 ∧
    w1 * D2 = u2 * v3 - u3 * v2 ∧
    w2 * D2 = u3 * v1 - u1 * v3 ∧
    w3 * D2 = u1 * v2 - u2 * v1 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma gc_comm_bound (P R : ℕ) (ε r cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R : ℝ)
    (Δ : SU 2) (q : Quat)
    (hPR_pos : (0 : ℝ) < P) (hR_ge_3sqrt : 3 * Real.sqrt P ≤ R)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4)
    (hinvSqrtP : 1 / Real.sqrt P ≤ 1 / 100 * ε ^ 2)
    (hq_def : q = suToQuat Δ) (hqnorm : quatNormSq q = 1)
    (hq0_le : q.w ≤ 1) (h2q0_lt : 2 * (1 - q.w) < ε ^ 2)
    (hr_nonneg : 0 ≤ r) (hr_pos : 0 < r) (hr_lt_eps : r < ε)
    (hcsR : cR ^ 2 + sR ^ 2 = 1) (hcR_nonneg : 0 ≤ cR) (hsR_nonneg : 0 ≤ sR)
    (huR : u1R ^ 2 + u2R ^ 2 + u3R ^ 2 = 1) (hvR : v1R ^ 2 + v2R ^ 2 + v3R ^ 2 = 1)
    (huvR : u1R * v1R + u2R * v2R + u3R * v3R = 0)
    (hwR1 : w1R = u2R * v3R - u3R * v2R) (hwR2 : w2R = u3R * v1R - u1R * v3R) (hwR3 : w3R = u1R * v2R - u2R * v1R)
    (hs_sq_err : |sR ^ 2 - r / 2| ≤ 6 / (P : ℝ)) (hs_sq_le_eps : sR ^ 2 ≤ ε)
    (hw_d_err : Real.sqrt ((w1R - q.x / r) ^ 2 + (w2R - q.y / r) ^ 2 + (w3R - q.z / r) ^ 2) ≤ 10 / (R : ℝ))
    (hV_norm : quatNormSq ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ = 1)
    (hW_norm : quatNormSq ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ = 1) :
    opDist (quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm *
        quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm *
        (quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm)⁻¹ *
        (quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm)⁻¹) Δ <
      200 * ε ^ ((3 : ℝ) / 2) := by
  have hcomm_quat : (((quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm *
      quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm *
      (quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm)⁻¹ *
      (quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm)⁻¹) : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      quatMat ⟨1 - 2 * sR ^ 4,
        2 * cR * sR ^ 3 * (u1R - v1R) + 2 * cR ^ 2 * sR ^ 2 * w1R,
        2 * cR * sR ^ 3 * (u2R - v2R) + 2 * cR ^ 2 * sR ^ 2 * w2R,
        2 * cR * sR ^ 3 * (u3R - v3R) + 2 * cR ^ 2 * sR ^ 2 * w3R⟩ := by
    rw [quatSU_inv _ _ ((quatNormSq_conj _).trans hV_norm),
      quatSU_inv _ _ ((quatNormSq_conj _).trans hW_norm)]
    simp only [quatSU, Submonoid.coe_mul, ← quatMat_mul]
    rw [comm_quat_formula cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R hcsR huR hvR huvR hwR1 hwR2 hwR3]
  have hΔ_eq_quat : Δ = quatSU q hqnorm := by
    ext a b; exact hq_def ▸ (congrFun (congrFun (suToQuat_mat Δ) a) b).symm
  obtain ⟨Cq, hCq_def⟩ : ∃ Cq : Quat, Cq = ⟨1 - 2 * sR ^ 4,
    2 * cR * sR ^ 3 * (u1R - v1R) + 2 * cR ^ 2 * sR ^ 2 * w1R,
    2 * cR * sR ^ 3 * (u2R - v2R) + 2 * cR ^ 2 * sR ^ 2 * w2R,
    2 * cR * sR ^ 3 * (u3R - v3R) + 2 * cR ^ 2 * sR ^ 2 * w3R⟩ := ⟨_, rfl⟩
  have hdist_eq : opDist (quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm *
      quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm *
      (quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm)⁻¹ *
      (quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm)⁻¹) Δ =
      Real.sqrt (quatNormSq (quatSub Cq q)) := by
    unfold opDist
    rw [hcomm_quat, ← hCq_def, hΔ_eq_quat]
    dsimp [quatSU]
    rw [← quatMat_sub, specNorm_quatMat]
  rw [hdist_eq]
  have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hε_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq_le_32 : ε ^ 2 ≤ ε ^ ((3 : ℝ) / 2) := by
    rw [hε32]
    have hsqe : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith only [hε_pos, hε_le])
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ ε * Real.sqrt ε := mul_le_mul_of_nonneg_left hsqe hε_pos.le
  have hsc_bound : |1 - 2 * sR ^ 4 - q.w| ≤ 3 * ε ^ ((3 : ℝ) / 2) := by
    have h1qw : 0 ≤ 1 - q.w ∧ 1 - q.w ≤ ε ^ 2 :=
      ⟨by linarith only [hq0_le], by linarith only [h2q0_lt, sq_nonneg ε]⟩
    have hs4 : 0 ≤ 2 * sR ^ 4 ∧ 2 * sR ^ 4 ≤ 2 * ε ^ 2 :=
      ⟨by positivity, by nlinarith only [sq_nonneg sR, hs_sq_le_eps]⟩
    rw [abs_le]; constructor <;> linarith only [h1qw.1, h1qw.2, hs4.1, hs4.2, hsq_le_32]
  have huv_norm : Real.sqrt ((2 * cR * sR ^ 3 * (u1R - v1R)) ^ 2 +
      (2 * cR * sR ^ 3 * (u2R - v2R)) ^ 2 + (2 * cR * sR ^ 3 * (u3R - v3R)) ^ 2) ≤
      4 * ε ^ ((3 : ℝ) / 2) := by
    have hsq : (2 * cR * sR ^ 3 * (u1R - v1R)) ^ 2 + (2 * cR * sR ^ 3 * (u2R - v2R)) ^ 2 +
        (2 * cR * sR ^ 3 * (u3R - v3R)) ^ 2 = 8 * cR ^ 2 * sR ^ 6 := by
      have hid : (2 * cR * sR ^ 3 * (u1R - v1R)) ^ 2 + (2 * cR * sR ^ 3 * (u2R - v2R)) ^ 2 +
          (2 * cR * sR ^ 3 * (u3R - v3R)) ^ 2 =
          (2 * cR * sR ^ 3) ^ 2 * ((u1R ^ 2 + u2R ^ 2 + u3R ^ 2) + (v1R ^ 2 + v2R ^ 2 + v3R ^ 2) -
            2 * (u1R * v1R + u2R * v2R + u3R * v3R)) := by ring
      rw [hid, huR, hvR, huvR]; ring
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg hε_pos.le _), ?_⟩
    have hs6 : sR ^ 6 ≤ ε ^ 3 := by
      have hpow : (sR ^ 2) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (sq_nonneg sR) hs_sq_le_eps 3
      rwa [← pow_mul] at hpow
    have hc2 : cR ^ 2 ≤ 1 := by linarith only [hcsR, sq_nonneg sR]
    have hε3_eq : (ε ^ ((3 : ℝ) / 2)) ^ 2 = ε ^ 3 := by
      rw [hε32, mul_pow, Real.sq_sqrt hε_pos.le]; ring
    rw [hsq, mul_pow, hε3_eq]
    have hc8 : 8 * cR ^ 2 ≤ 8 := by linarith only [hc2]
    have h8 : 8 * cR ^ 2 * sR ^ 6 ≤ 8 * ε ^ 3 :=
      mul_le_mul hc8 hs6 (by positivity) (by norm_num)
    have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
    linarith only [h8, hε3_pos]
  have h2cs_err : |2 * cR ^ 2 * sR ^ 2 - r| ≤ 14 * ε ^ 2 := by
    have h1 : 2 * cR ^ 2 * sR ^ 2 - r = 2 * (sR ^ 2 - r / 2) - 2 * sR ^ 4 := by
      rw [show cR ^ 2 = 1 - sR ^ 2 by linarith only [hcsR]]; ring
    rw [h1]
    have h2 : |2 * (sR ^ 2 - r / 2)| ≤ 12 / (P : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left hs_sq_err (by norm_num)).trans_eq (by ring)
    have h3 : 12 / (P : ℝ) ≤ ε ^ 2 := by
      have hp12 : 12 / (P : ℝ) ≤ 12 / 10000 * ε ^ 4 :=
        (show 12 / (P : ℝ) = 12 * (1 / (P : ℝ)) by ring).symm ▸
          (mul_le_mul_of_nonneg_left hinvP (by norm_num : (0 : ℝ) ≤ 12)).trans_eq (by ring)
      have he2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
      have he42 : ε ^ 4 ≤ ε ^ 2 :=
        (show ε ^ 4 = ε ^ 2 * ε ^ 2 by ring).symm ▸
          (mul_le_mul_of_nonneg_left he2_le1 (sq_nonneg _)).trans_eq (mul_one _)
      have he4_nn : 0 ≤ ε ^ 4 := by positivity
      linarith only [hp12, he42, he4_nn]
    have h4 : 0 ≤ 2 * sR ^ 4 ∧ 2 * sR ^ 4 ≤ 2 * ε ^ 2 :=
      ⟨by positivity, by nlinarith only [sq_nonneg sR, hs_sq_le_eps]⟩
    have h2b := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith only [h2b.1, h2b.2, h3, h4.1, h4.2, sq_nonneg ε]
  have hvec_err : Real.sqrt ((2 * cR ^ 2 * sR ^ 2 * w1R - q.x) ^ 2 +
      (2 * cR ^ 2 * sR ^ 2 * w2R - q.y) ^ 2 + (2 * cR ^ 2 * sR ^ 2 * w3R - q.z) ^ 2) ≤ 15 * ε ^ 2 := by
    have e_gen : ∀ w qx : ℝ, 2 * cR ^ 2 * sR ^ 2 * w - qx =
        (2 * cR ^ 2 * sR ^ 2 - r) * w + r * (w - qx / r) := fun w qx => by
      field_simp [hr_pos.ne']; ring
    rw [e_gen w1R q.x, e_gen w2R q.y, e_gen w3R q.z]
    have ha := norm3_add_le
      ((2 * cR ^ 2 * sR ^ 2 - r) * w1R) ((2 * cR ^ 2 * sR ^ 2 - r) * w2R) ((2 * cR ^ 2 * sR ^ 2 - r) * w3R)
      (r * (w1R - q.x / r)) (r * (w2R - q.y / r)) (r * (w3R - q.z / r))
    have hw_sq1 : w1R ^ 2 + w2R ^ 2 + w3R ^ 2 = 1 := by
      rw [hwR1, hwR2, hwR3]
      have hid : (u2R * v3R - u3R * v2R) ^ 2 + (u3R * v1R - u1R * v3R) ^ 2 + (u1R * v2R - u2R * v1R) ^ 2 =
          (u1R ^ 2 + u2R ^ 2 + u3R ^ 2) * (v1R ^ 2 + v2R ^ 2 + v3R ^ 2) -
            (u1R * v1R + u2R * v2R + u3R * v3R) ^ 2 := by ring
      rw [hid, huR, hvR, huvR]; ring
    have hta : Real.sqrt (((2 * cR ^ 2 * sR ^ 2 - r) * w1R) ^ 2 +
        ((2 * cR ^ 2 * sR ^ 2 - r) * w2R) ^ 2 + ((2 * cR ^ 2 * sR ^ 2 - r) * w3R) ^ 2) ≤ 14 * ε ^ 2 := by
      have hf : ((2 * cR ^ 2 * sR ^ 2 - r) * w1R) ^ 2 + ((2 * cR ^ 2 * sR ^ 2 - r) * w2R) ^ 2 +
          ((2 * cR ^ 2 * sR ^ 2 - r) * w3R) ^ 2 =
          (2 * cR ^ 2 * sR ^ 2 - r) ^ 2 * (w1R ^ 2 + w2R ^ 2 + w3R ^ 2) := by ring
      rw [hf, hw_sq1, mul_one, Real.sqrt_sq_eq_abs]
      exact h2cs_err
    have htb : Real.sqrt ((r * (w1R - q.x / r)) ^ 2 + (r * (w2R - q.y / r)) ^ 2 + (r * (w3R - q.z / r)) ^ 2) ≤
        ε ^ 2 := by
      have hf : (r * (w1R - q.x / r)) ^ 2 + (r * (w2R - q.y / r)) ^ 2 + (r * (w3R - q.z / r)) ^ 2 =
          r ^ 2 * ((w1R - q.x / r) ^ 2 + (w2R - q.y / r) ^ 2 + (w3R - q.z / r) ^ 2) := by ring
      rw [hf, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nonneg]
      have h10R : 10 / (R : ℝ) ≤ 1 / 10 * ε ^ 2 := by
        have h3s : 1 / (R : ℝ) ≤ 1 / (3 * Real.sqrt P) :=
          one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hPR_pos)) hR_ge_3sqrt
        have hp1 : 10 / (R : ℝ) ≤ 10 * (1 / 3 * (1 / Real.sqrt P)) :=
          (show 10 / (R : ℝ) = 10 * (1 / (R : ℝ)) by ring).symm ▸
            mul_le_mul_of_nonneg_left (h3s.trans_eq (by ring)) (by norm_num)
        have hp2 : 10 * (1 / 3 * (1 / Real.sqrt P)) ≤ 10 * (1 / 3 * (1 / 100 * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinvSqrtP (by norm_num)) (by norm_num)
        linarith only [hp1, hp2, sq_nonneg ε]
      have h_prod : r * Real.sqrt ((w1R - q.x / r) ^ 2 + (w2R - q.y / r) ^ 2 + (w3R - q.z / r) ^ 2) ≤
          ε * (10 / R) := mul_le_mul hr_lt_eps.le hw_d_err (Real.sqrt_nonneg _) hε_pos.le
      have h_prod2 : ε * (10 / (R : ℝ)) ≤ ε ^ 2 := by
        have h1 : ε * (10 / (R : ℝ)) ≤ ε * (1 / 10 * ε ^ 2) := mul_le_mul_of_nonneg_left h10R hε_pos.le
        have hε2 : ε ^ 2 ≤ ε :=
          (sq ε).symm ▸ (mul_le_mul_of_nonneg_left (by linarith only [hε_le]) hε_pos.le).trans_eq (mul_one ε)
        have h3 : ε * (1 / 10 * ε ^ 2) ≤ (1 / 10 : ℝ) * ε ^ 2 := by
          rw [show ε * (1 / 10 * ε ^ 2) = (1 / 10 : ℝ) * (ε * ε ^ 2) by ring]
          have hmul : ε * ε ^ 2 ≤ ε * ε := mul_le_mul_of_nonneg_left hε2 hε_pos.le
          rw [← sq] at hmul
          exact mul_le_mul_of_nonneg_left hmul (by norm_num)
        linarith only [h1, h3, sq_nonneg ε]
      exact h_prod.trans h_prod2
    linarith only [ha, hta, htb]
  have htot3 : Real.sqrt ((Cq.x - q.x) ^ 2 + (Cq.y - q.y) ^ 2 + (Cq.z - q.z) ^ 2) ≤
      4 * ε ^ ((3 : ℝ) / 2) + 15 * ε ^ 2 := by
    have ha3 := norm3_add_le
      (2 * cR * sR ^ 3 * (u1R - v1R)) (2 * cR * sR ^ 3 * (u2R - v2R)) (2 * cR * sR ^ 3 * (u3R - v3R))
      (2 * cR ^ 2 * sR ^ 2 * w1R - q.x) (2 * cR ^ 2 * sR ^ 2 * w2R - q.y) (2 * cR ^ 2 * sR ^ 2 * w3R - q.z)
    have h1 : Cq.x - q.x = 2 * cR * sR ^ 3 * (u1R - v1R) + (2 * cR ^ 2 * sR ^ 2 * w1R - q.x) := by
      rw [hCq_def]; ring
    have h2 : Cq.y - q.y = 2 * cR * sR ^ 3 * (u2R - v2R) + (2 * cR ^ 2 * sR ^ 2 * w2R - q.y) := by
      rw [hCq_def]; ring
    have h3 : Cq.z - q.z = 2 * cR * sR ^ 3 * (u3R - v3R) + (2 * cR ^ 2 * sR ^ 2 * w3R - q.z) := by
      rw [hCq_def]; ring
    rw [h1, h2, h3]
    linarith only [ha3, huv_norm, hvec_err]
  have hqnorm_le : Real.sqrt (quatNormSq (quatSub Cq q)) ≤
      |1 - 2 * sR ^ 4 - q.w| + Real.sqrt ((Cq.x - q.x) ^ 2 + (Cq.y - q.y) ^ 2 + (Cq.z - q.z) ^ 2) := by
    have h4 : quatNormSq (quatSub Cq q) = (1 - 2 * sR ^ 4 - q.w) ^ 2 +
        (Real.sqrt ((Cq.x - q.x) ^ 2 + (Cq.y - q.y) ^ 2 + (Cq.z - q.z) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
      dsimp only [quatNormSq, quatSub]; rw [hCq_def]; ring
    rw [h4]
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hsq1 : (1 - 2 * sR ^ 4 - q.w) ^ 2 = |1 - 2 * sR ^ 4 - q.w| ^ 2 := (sq_abs _).symm
    rw [hsq1]
    nlinarith only [abs_nonneg (1 - 2 * sR ^ 4 - q.w),
      Real.sqrt_nonneg ((Cq.x - q.x) ^ 2 + (Cq.y - q.y) ^ 2 + (Cq.z - q.z) ^ 2)]
  have h22 : Real.sqrt (quatNormSq (quatSub Cq q)) ≤ 22 * ε ^ ((3 : ℝ) / 2) := by
    linarith only [hqnorm_le, hsc_bound, htot3, hsq_le_32]
  exact h22.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hε_pos _))

private lemma gc_hw_iq (R N : ℕ) (iq1 iq2 iq3 : ℤ)
    {a_H b_H c_H d_H D2 w1 w2 w3 : ℤ} {w1R w2R w3R : ℝ}
    (ha_H : a_H = if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2)
    (hb_H : b_H = if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3)
    (hc_H : c_H = if 0 ≤ iq3 then iq1 else 0)
    (hd_H : d_H = if 0 ≤ iq3 then 0 else iq1)
    (hD2 : D2 = a_H * a_H + b_H * b_H + c_H * c_H + d_H * d_H)
    (hw1 : w1 = 2 * (b_H * d_H + a_H * c_H))
    (hw2 : w2 = 2 * (c_H * d_H - a_H * b_H))
    (hw3 : w3 = a_H * a_H - b_H * b_H - c_H * c_H + d_H * d_H)
    (hw1R : w1R = (w1 : ℝ) / D2) (hw2R : w2R = (w2 : ℝ) / D2) (hw3R : w3R = (w3 : ℝ) / D2)
    (hR2_le : R ^ 2 ≤ N) (hN_lt_R1 : N < (R + 1) ^ 2)
    (hNR : (N : ℝ) = (iq1 : ℝ) ^ 2 + iq2 ^ 2 + iq3 ^ 2)
    (hRR_pos : (0 : ℝ) < R) (hD2R_pos : (0 : ℝ) < D2) :
    Real.sqrt ((w1R - (iq1 : ℝ) / R) ^ 2 + (w2R - (iq2 : ℝ) / R) ^ 2 + (w3R - (iq3 : ℝ) / R) ^ 2) ≤ 5 / R := by
  have hN_le_R : N ≤ R * R + 2 * R := by
    have h1 : N < (R + 1) * (R + 1) := by rwa [← sq]
    have h2 : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by ring
    omega
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = (N : ℝ) - (R : ℝ) ^ 2 := ⟨_, rfl⟩
  have hδ_nonneg : 0 ≤ δ := by
    have : (R : ℝ) ^ 2 ≤ N := by exact_mod_cast hR2_le
    linarith only [this, hδ_def]
  have hδ_le : δ ≤ 2 * R := by
    have h1 : (N : ℝ) ≤ (R : ℝ) ^ 2 + 2 * R := by
      have hN' : N ≤ R ^ 2 + 2 * R := by rwa [sq]
      exact_mod_cast hN'
    linarith only [h1, hδ_def]
  have hiq_le : |(iq1 : ℝ)| ≤ 2 * R ∧ |(iq2 : ℝ)| ≤ 2 * R ∧ |(iq3 : ℝ)| ≤ 2 * R := by
    have hR1 : (1 : ℝ) ≤ R := by
      have hRposN : 0 < R := by exact_mod_cast hRR_pos
      exact_mod_cast hRposN
    have hN_le4 : (N : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ≤ (R : ℝ) ^ 2 + 2 * R := by
        have hN' : N ≤ R ^ 2 + 2 * R := by rwa [sq]
        exact_mod_cast hN'
      have hR_le : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith only [hR1]
      linarith only [h1, hR_le]
    have h2Rnn : 0 ≤ 2 * (R : ℝ) := mul_nonneg (by norm_num) hRR_pos.le
    have hb1 : (iq1 : ℝ) ^ 2 ≤ (2 * R : ℝ) ^ 2 := by linarith only [hNR, hN_le4, sq_nonneg (iq2 : ℝ), sq_nonneg (iq3 : ℝ)]
    have hb2 : (iq2 : ℝ) ^ 2 ≤ (2 * R : ℝ) ^ 2 := by linarith only [hNR, hN_le4, sq_nonneg (iq1 : ℝ), sq_nonneg (iq3 : ℝ)]
    have hb3 : (iq3 : ℝ) ^ 2 ≤ (2 * R : ℝ) ^ 2 := by linarith only [hNR, hN_le4, sq_nonneg (iq1 : ℝ), sq_nonneg (iq2 : ℝ)]
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hb1 h2Rnn),
      abs_le.mpr (abs_le_of_sq_le_sq' hb2 h2Rnn),
      abs_le.mpr (abs_le_of_sq_le_sq' hb3 h2Rnn)⟩
  obtain ⟨Rz, hRz_def⟩ : ∃ x : ℝ, x = if 0 ≤ iq3 then (R : ℝ) + iq3 else (R : ℝ) - iq3 := ⟨_, rfl⟩
  obtain ⟨sg, hsg_def⟩ : ∃ x : ℝ, x = if 0 ≤ iq3 then -1 else 1 := ⟨_, rfl⟩
  have ⟨hRz_nonneg, hRz_ge, hD2_eq, hw1_eq, hw2_eq, hw3_eq, hiq3_eq⟩ :
      0 ≤ Rz ∧ (R : ℝ) ≤ Rz ∧ (D2 : ℝ) = 2 * (R : ℝ) * Rz + δ ∧
      (w1 : ℝ) = 2 * Rz * iq1 ∧ (w2 : ℝ) = 2 * Rz * iq2 ∧
      (w3 : ℝ) = 2 * Rz * iq3 + sg * δ ∧ (iq3 : ℝ) = -sg * (Rz - R) := by
    by_cases hz : 0 ≤ iq3
    · have hRz : Rz = (R : ℝ) + iq3 := hRz_def.trans (if_pos hz)
      have hsg : sg = -1 := hsg_def.trans (if_pos hz)
      have h0 : (0 : ℝ) ≤ (R : ℝ) + iq3 := by exact_mod_cast (by omega : (0 : ℤ) ≤ R + iq3)
      have hR : (R : ℝ) ≤ (R : ℝ) + iq3 := by exact_mod_cast (by omega : (R : ℤ) ≤ R + iq3)
      rw [hRz, hsg]
      refine ⟨h0, hR, ?_, ?_, ?_, ?_, by ring⟩
      · rw [hD2, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; rw [hδ_def, hNR]; push_cast; ring
      · rw [hw1, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; push_cast; ring
      · rw [hw2, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; push_cast; ring
      · rw [hw3, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; rw [hδ_def, hNR]; push_cast; ring
    · have hRz : Rz = (R : ℝ) - iq3 := hRz_def.trans (if_neg hz)
      have hsg : sg = 1 := hsg_def.trans (if_neg hz)
      have h0 : (0 : ℝ) ≤ (R : ℝ) - iq3 := by exact_mod_cast (by omega : (0 : ℤ) ≤ R - iq3)
      have hR : (R : ℝ) ≤ (R : ℝ) - iq3 := by exact_mod_cast (by omega : (R : ℤ) ≤ R - iq3)
      rw [hRz, hsg]
      refine ⟨h0, hR, ?_, ?_, ?_, ?_, by ring⟩
      · rw [hD2, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; rw [hδ_def, hNR]; push_cast; ring
      · rw [hw1, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; push_cast; ring
      · rw [hw2, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; push_cast; ring
      · rw [hw3, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]; rw [hδ_def, hNR]; push_cast; ring
  have hD2_ge_prod : 2 * (R : ℝ) * Rz ≤ D2 := by rw [hD2_eq]; linarith only [hδ_nonneg]
  have hD2_ge : 2 * (R : ℝ) ^ 2 ≤ D2 := by nlinarith only [hD2_ge_prod, hRz_ge, hRR_pos]
  have h12 : ∀ (w iq : ℤ) (wR : ℝ), (w : ℝ) = 2 * Rz * (iq : ℝ) → wR = (w : ℝ) / D2 →
      |(iq : ℝ)| ≤ 2 * R → |wR - (iq : ℝ) / R| ≤ 2 / R := by
    intro w iq wR hw_eq hwR_eq hiq_b
    have hdiff : wR - (iq : ℝ) / R = -(iq : ℝ) * δ / (R * D2) := by
      rw [hwR_eq, hw_eq]; field_simp [hRR_pos.ne', hD2R_pos.ne']; rw [hD2_eq]; ring
    rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos hRR_pos hD2R_pos),
      abs_of_nonneg hδ_nonneg, div_le_div_iff₀ (mul_pos hRR_pos hD2R_pos) hRR_pos]
    have hprod : |(iq : ℝ)| * δ ≤ (2 * R) * (2 * R) :=
      mul_le_mul hiq_b hδ_le hδ_nonneg (mul_nonneg (by norm_num) hRR_pos.le)
    nlinarith only [hprod, hD2_ge, hRR_pos]
  have he1 : |w1R - (iq1 : ℝ) / R| ≤ 2 / R := h12 w1 iq1 w1R hw1_eq hw1R hiq_le.1
  have he2 : |w2R - (iq2 : ℝ) / R| ≤ 2 / R := h12 w2 iq2 w2R hw2_eq hw2R hiq_le.2.1
  have he3 : |w3R - (iq3 : ℝ) / R| ≤ 1 / R := by
    have hdiff : w3R - (iq3 : ℝ) / R = sg * (Rz * δ) / (R * D2) := by
      rw [hw3R, hw3_eq]; field_simp [hRR_pos.ne', hD2R_pos.ne']; rw [hD2_eq, hiq3_eq]; ring
    have hsg_abs : |sg| = 1 := by
      by_cases hz : 0 ≤ iq3
      · rw [hsg_def, if_pos hz, abs_neg, abs_one]
      · rw [hsg_def, if_neg hz, abs_one]
    rw [hdiff, abs_div, abs_mul, hsg_abs, one_mul, abs_of_pos (mul_pos hRR_pos hD2R_pos),
      abs_of_nonneg (mul_nonneg hRz_nonneg hδ_nonneg), div_le_div_iff₀ (mul_pos hRR_pos hD2R_pos) hRR_pos]
    have hmid : Rz * δ ≤ Rz * (2 * R) := mul_le_mul_of_nonneg_left hδ_le hRz_nonneg
    nlinarith only [hmid, hD2_ge_prod, hRR_pos]
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg (by norm_num) hRR_pos.le, ?_⟩
  have s1 : (w1R - (iq1 : ℝ) / R) ^ 2 ≤ (2 / R) ^ 2 := sq_le_of_abs_le he1
  have s2 : (w2R - (iq2 : ℝ) / R) ^ 2 ≤ (2 / R) ^ 2 := sq_le_of_abs_le he2
  have s3 : (w3R - (iq3 : ℝ) / R) ^ 2 ≤ (1 / R) ^ 2 := sq_le_of_abs_le he3
  have h25 : (2 / (R : ℝ)) ^ 2 + (2 / (R : ℝ)) ^ 2 + (1 / (R : ℝ)) ^ 2 ≤ (5 / R) ^ 2 := by
    calc (2 / (R : ℝ)) ^ 2 + (2 / (R : ℝ)) ^ 2 + (1 / (R : ℝ)) ^ 2
        = 9 * (1 / (R : ℝ) ^ 2) := by ring
      _ ≤ 25 * (1 / (R : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg zero_le_one (sq_nonneg _))
      _ = (5 / (R : ℝ)) ^ 2 := by ring
  exact (add_le_add (add_le_add s1 s2) s3).trans h25

private lemma gc_hs_sq_err (P R : ℕ) (r cR sR : ℝ)
    {bs as B1 : ℕ} {p qZ ns D1 : ℤ}
    (hbs : bs = 2 * P) (has_eq : as = Nat.sqrt (2 * R * P))
    (hB1 : B1 = Nat.sqrt (bs * bs - as * as))
    (hp : p = (as : ℤ)) (hqZ : qZ = ((bs + B1 : ℕ) : ℤ))
    (hns : ns = 2 * p * qZ) (hD1 : D1 = p * p + qZ * qZ)
    (hsR : sR = (ns : ℝ) / D1)
    (hPR_pos : (0 : ℝ) < P) (hPR_ge : (16384 : ℝ) ≤ P)
    (has_lt_bs : as < bs) (hD1R_pos : (0 : ℝ) < D1)
    (hcsR : cR ^ 2 + sR ^ 2 = 1) (hsR_nonneg : 0 ≤ sR)
    (hrN_err : |(R : ℝ) / P - r| ≤ 3 / P) :
    |sR ^ 2 - r / 2| ≤ 6 / (P : ℝ) := by
  have hbs_pos : (0 : ℝ) < bs := by rw [hbs]; push_cast; exact mul_pos (by norm_num) hPR_pos
  have hs_diff : 0 ≤ sR - (as : ℝ) / bs ∧ sR - (as : ℝ) / bs ≤ 1 / (P : ℝ) := by
    have hB1_sq : B1 * B1 ≤ bs * bs - as * as := hB1 ▸ Nat.sqrt_le _
    have hB1_lt : bs * bs - as * as < (B1 + 1) * (B1 + 1) := hB1 ▸ Nat.lt_succ_sqrt _
    have has_le_bs : (as : ℝ) ≤ bs := by exact_mod_cast has_lt_bs.le
    have hB1_N : B1 ≤ bs := by
      by_contra hlt
      have h1 : bs + 1 ≤ B1 := by omega
      have h2 : (bs + 1) * (bs + 1) ≤ B1 * B1 := Nat.mul_le_mul h1 h1
      have h3 : B1 * B1 ≤ bs * bs := hB1_sq.trans (Nat.sub_le _ _)
      have h4 : (bs + 1) * (bs + 1) = bs * bs + 2 * bs + 1 := by ring
      omega
    have hB1_le_bs : (B1 : ℝ) ≤ bs := by exact_mod_cast hB1_N
    have hD1_ge : (bs : ℝ) ^ 2 ≤ D1 := by
      have h1 : (bs : ℝ) ≤ qZ := by rw [hqZ]; exact_mod_cast Nat.le_add_right bs B1
      rw [hD1]; push_cast; nlinarith only [h1, sq_nonneg (p : ℝ)]
    have hrem_nonneg : (0 : ℝ) ≤ (bs : ℝ) ^ 2 - (as : ℝ) ^ 2 - (B1 : ℝ) ^ 2 := by
      have h1 : ((B1 * B1 : ℕ) : ℝ) ≤ ((bs * bs - as * as : ℕ) : ℝ) := Nat.cast_le.mpr hB1_sq
      rw [Nat.cast_sub (Nat.mul_le_mul has_lt_bs.le has_lt_bs.le)] at h1
      push_cast at h1; linarith only [h1]
    have hrem_le : (bs : ℝ) ^ 2 - (as : ℝ) ^ 2 - (B1 : ℝ) ^ 2 ≤ 2 * bs := by
      have hremN : bs * bs - as * as - B1 * B1 ≤ 2 * bs := by
        have h1 : bs * bs - as * as ≤ B1 * B1 + 2 * B1 := by
          have h2 : (B1 + 1) * (B1 + 1) = B1 * B1 + 2 * B1 + 1 := by ring
          omega
        omega
      have hsub1 : ((bs * bs - as * as - B1 * B1 : ℕ) : ℝ) ≤ 2 * (bs : ℝ) := by
        exact_mod_cast hremN
      rw [Nat.cast_sub hB1_sq, Nat.cast_sub (Nat.mul_le_mul has_lt_bs.le has_lt_bs.le)] at hsub1
      push_cast at hsub1
      linarith only [hsub1]
    have hid : sR - (as : ℝ) / bs = (as : ℝ) * ((bs : ℝ) ^ 2 - (as : ℝ) ^ 2 - (B1 : ℝ) ^ 2) / ((bs : ℝ) * D1) := by
      rw [hsR, hns]; field_simp [hbs_pos.ne', hD1R_pos.ne']; rw [hD1, hp, hqZ]; push_cast; ring
    rw [hid]
    have hrem_nn_mul : 0 ≤ (as : ℝ) * ((bs : ℝ) ^ 2 - (as : ℝ) ^ 2 - (B1 : ℝ) ^ 2) :=
      mul_nonneg (Nat.cast_nonneg _) hrem_nonneg
    have hden_pos : 0 < (bs : ℝ) * D1 := mul_pos hbs_pos hD1R_pos
    have hbs3_pos : 0 < (bs : ℝ) * (bs : ℝ) ^ 2 := mul_pos hbs_pos (pow_pos hbs_pos 2)
    constructor
    · exact div_nonneg hrem_nn_mul hden_pos.le
    · calc (as : ℝ) * ((bs : ℝ) ^ 2 - (as : ℝ) ^ 2 - (B1 : ℝ) ^ 2) / ((bs : ℝ) * D1)
          ≤ (bs : ℝ) * (2 * bs) / ((bs : ℝ) * (bs : ℝ) ^ 2) := by
            apply div_le_div₀ (mul_nonneg hbs_pos.le (mul_nonneg (by norm_num) hbs_pos.le))
              (mul_le_mul has_le_bs hrem_le hrem_nonneg hbs_pos.le)
              hbs3_pos (mul_le_mul_of_nonneg_left hD1_ge hbs_pos.le)
        _ = 1 / (P : ℝ) := by rw [hbs]; push_cast; field_simp [hPR_pos.ne']
  have hs0_le : (as : ℝ) / bs ≤ 1 := by
    rw [div_le_one hbs_pos]; exact_mod_cast has_lt_bs.le
  have hs_le : sR ≤ 1 := by
    have : sR ^ 2 ≤ 1 := by linarith only [hcsR, sq_nonneg cR]
    nlinarith only [hsR_nonneg, this]
  have h1 : |sR ^ 2 - ((as : ℝ) / bs) ^ 2| ≤ 2 / (P : ℝ) := by
    rw [show sR ^ 2 - ((as : ℝ) / bs) ^ 2 = (sR + (as : ℝ) / bs) * (sR - (as : ℝ) / bs) by ring, abs_mul]
    have has_nn : 0 ≤ (as : ℝ) / bs := div_nonneg (Nat.cast_nonneg _) hbs_pos.le
    have hsum : |sR + (as : ℝ) / bs| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg hsR_nonneg has_nn)]; linarith only [hs_le, hs0_le]
    have hdiff_abs : |sR - (as : ℝ) / bs| ≤ 1 / (P : ℝ) := by
      rw [abs_of_nonneg hs_diff.1]; exact hs_diff.2
    calc |sR + (as : ℝ) / bs| * |sR - (as : ℝ) / bs|
        ≤ 2 * (1 / (P : ℝ)) := mul_le_mul hsum hdiff_abs (abs_nonneg _) (by norm_num)
      _ = 2 / (P : ℝ) := by ring
  have h2 : |((as : ℝ) / bs) ^ 2 - (R : ℝ) / (2 * (P : ℝ))| ≤ 2 / (P : ℝ) := by
    have has2_le : as * as ≤ 2 * R * P := has_eq ▸ Nat.sqrt_le _
    have has2_lt : 2 * R * P < (as + 1) * (as + 1) := has_eq ▸ Nat.lt_succ_sqrt _
    have hdiff_as : |((as : ℝ) ^ 2 - 2 * (R : ℝ) * P)| ≤ 2 * (as : ℝ) + 1 := by
      rw [abs_le]
      have hlo : (as : ℝ) ^ 2 ≤ 2 * (R : ℝ) * P := by
        rw [sq]; exact_mod_cast has2_le
      have hhi : 2 * (R : ℝ) * P < ((as : ℝ) + 1) ^ 2 := by
        rw [sq]; exact_mod_cast has2_lt
      constructor <;> nlinarith only [hlo, hhi]
    have hcalc : ((as : ℝ) / bs) ^ 2 - (R : ℝ) / (2 * (P : ℝ)) = ((as : ℝ) ^ 2 - 2 * (R : ℝ) * P) / (4 * (P : ℝ) ^ 2) := by
      rw [hbs]; push_cast; field_simp [hPR_pos.ne']; ring
    have h4P2 : 0 < 4 * (P : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hPR_pos 2)
    rw [hcalc, abs_div, abs_of_pos h4P2, div_le_div_iff₀ h4P2 hPR_pos]
    have has_le_bs : (as : ℝ) ≤ 2 * (P : ℝ) := by rw [hbs] at has_lt_bs; exact_mod_cast has_lt_bs.le
    nlinarith only [hdiff_as, has_le_bs, hPR_ge]
  have h3 : |(R : ℝ) / (2 * (P : ℝ)) - r / 2| ≤ 3 / (2 * (P : ℝ)) := by
    rw [show (R : ℝ) / (2 * (P : ℝ)) - r / 2 = (1 / 2) * ((R : ℝ) / P - r) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hrN_err (by norm_num)).trans_eq (by ring)
  have hsum_le : 2 / (P : ℝ) + 2 / (P : ℝ) + 3 / (2 * (P : ℝ)) ≤ 6 / (P : ℝ) := by
    calc (2 : ℝ) / P + 2 / P + 3 / (2 * P)
        = (11 / 2) * (1 / (P : ℝ)) := by ring
      _ ≤ 6 * (1 / (P : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (one_div_nonneg.mpr hPR_pos.le)
      _ = 6 / (P : ℝ) := by ring
  calc |sR ^ 2 - r / 2|
      ≤ |sR ^ 2 - ((as : ℝ) / bs) ^ 2| + |((as : ℝ) / bs) ^ 2 - r / 2| := abs_sub_le _ _ _
    _ ≤ |sR ^ 2 - ((as : ℝ) / bs) ^ 2| + (|((as : ℝ) / bs) ^ 2 - (R : ℝ) / (2 * (P : ℝ))| + |(R : ℝ) / (2 * (P : ℝ)) - r / 2|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ 2 / (P : ℝ) + (2 / (P : ℝ) + 3 / (2 * (P : ℝ))) := add_le_add h1 (add_le_add h2 h3)
    _ ≤ 6 / (P : ℝ) := by linarith only [hsum_le]

private lemma gc_hiq_d (P R : ℕ) (iq1 iq2 iq3 : ℤ) (r w1R w2R w3R : ℝ) (q : Quat)
    (hPR_pos : (0 : ℝ) < P) (hRR_pos : (0 : ℝ) < R)
    (hr_nonneg : 0 ≤ r) (hr_pos : 0 < r) (hr_sq : r ^ 2 = q.x ^ 2 + q.y ^ 2 + q.z ^ 2)
    (hrN_err : |(R : ℝ) / P - r| ≤ 3 / P)
    (hd_err : Real.sqrt (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) ≤ 2 / P)
    (hw_iq : Real.sqrt ((w1R - (iq1 : ℝ) / R) ^ 2 + (w2R - (iq2 : ℝ) / R) ^ 2 + (w3R - (iq3 : ℝ) / R) ^ 2) ≤ 5 / R) :
    Real.sqrt ((w1R - q.x / r) ^ 2 + (w2R - q.y / r) ^ 2 + (w3R - q.z / r) ^ 2) ≤ 10 / (R : ℝ) := by
  have hiq_d : Real.sqrt (((iq1 : ℝ) / R - q.x / r) ^ 2 + ((iq2 : ℝ) / R - q.y / r) ^ 2 + ((iq3 : ℝ) / R - q.z / r) ^ 2) ≤
      5 / R := by
    have hid1 : (iq1 : ℝ) / R - q.x / r = ((iq1 : ℝ) / P - q.x) / ((R : ℝ) / P) +
        q.x * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P)) := by field_simp [hPR_pos.ne', hRR_pos.ne', hr_pos.ne']; ring
    have hid2 : (iq2 : ℝ) / R - q.y / r = ((iq2 : ℝ) / P - q.y) / ((R : ℝ) / P) +
        q.y * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P)) := by field_simp [hPR_pos.ne', hRR_pos.ne', hr_pos.ne']; ring
    have hid3 : (iq3 : ℝ) / R - q.z / r = ((iq3 : ℝ) / P - q.z) / ((R : ℝ) / P) +
        q.z * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P)) := by field_simp [hPR_pos.ne', hRR_pos.ne', hr_pos.ne']; ring
    rw [hid1, hid2, hid3]
    have hadd := norm3_add_le
      (((iq1 : ℝ) / P - q.x) / ((R : ℝ) / P)) (((iq2 : ℝ) / P - q.y) / ((R : ℝ) / P))
      (((iq3 : ℝ) / P - q.z) / ((R : ℝ) / P))
      (q.x * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P)))
      (q.y * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P)))
      (q.z * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P)))
    have ht1 : Real.sqrt ((((iq1 : ℝ) / P - q.x) / ((R : ℝ) / P)) ^ 2 +
        (((iq2 : ℝ) / P - q.y) / ((R : ℝ) / P)) ^ 2 +
        (((iq3 : ℝ) / P - q.z) / ((R : ℝ) / P)) ^ 2) ≤ 2 / R := by
      have hf : (((iq1 : ℝ) / P - q.x) / ((R : ℝ) / P)) ^ 2 +
          (((iq2 : ℝ) / P - q.y) / ((R : ℝ) / P)) ^ 2 +
          (((iq3 : ℝ) / P - q.z) / ((R : ℝ) / P)) ^ 2 =
          (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) / ((R : ℝ) / P) ^ 2 := by ring
      rw [hf, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), div_le_div_iff₀ (by positivity) hRR_pos]
      calc Real.sqrt (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) * R
          ≤ (2 / P) * R := mul_le_mul_of_nonneg_right hd_err hRR_pos.le
        _ = 2 * ((R : ℝ) / P) := by ring
    have ht2 : Real.sqrt ((q.x * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 +
        (q.y * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 +
        (q.z * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2) ≤ 3 / R := by
      have hf : (q.x * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 +
          (q.y * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 +
          (q.z * (r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 =
          r ^ 2 * ((r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 := by
        calc _ = (q.x ^ 2 + q.y ^ 2 + q.z ^ 2) * ((r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 := by ring
          _ = r ^ 2 * ((r - (R : ℝ) / P) / (r * ((R : ℝ) / P))) ^ 2 := by rw [hr_sq]
      rw [hf, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nonneg, Real.sqrt_sq_eq_abs, abs_div,
        abs_of_pos (mul_pos hr_pos (div_pos hRR_pos hPR_pos))]
      have hcalc : r * (|r - (R : ℝ) / P| / (r * ((R : ℝ) / P))) = |((R : ℝ) / P) - r| / ((R : ℝ) / P) := by
        rw [abs_sub_comm]; field_simp [hr_pos.ne', hPR_pos.ne', hRR_pos.ne']
      rw [hcalc, div_le_div_iff₀ (div_pos hRR_pos hPR_pos) hRR_pos]
      calc |((R : ℝ) / P) - r| * R ≤ (3 / P) * R := mul_le_mul_of_nonneg_right hrN_err hRR_pos.le
        _ = 3 * ((R : ℝ) / P) := by ring
    have h23 : (2 : ℝ) / R + 3 / R = 5 / R := by ring
    linarith only [hadd, ht1, ht2, h23]
  have hid1 : w1R - q.x / r = (w1R - (iq1 : ℝ) / R) + ((iq1 : ℝ) / R - q.x / r) := by ring
  have hid2 : w2R - q.y / r = (w2R - (iq2 : ℝ) / R) + ((iq2 : ℝ) / R - q.y / r) := by ring
  have hid3 : w3R - q.z / r = (w3R - (iq3 : ℝ) / R) + ((iq3 : ℝ) / R - q.z / r) := by ring
  rw [hid1, hid2, hid3]
  have h55 : (5 : ℝ) / R + 5 / R = 10 / R := by ring
  exact (norm3_add_le _ _ _ _ _ _).trans (by linarith only [hw_iq, hiq_d, h55])

private lemma geom_real_ids (p qZ a b c d : ℤ) :
    let D1 := p * p + qZ * qZ
    let D2 := a * a + b * b + c * c + d * d
    let nc := qZ * qZ - p * p
    let ns := 2 * p * qZ
    let u1 := a * a + b * b - c * c - d * d
    let u2 := 2 * (b * c + a * d)
    let u3 := 2 * (b * d - a * c)
    let v1 := 2 * (b * c - a * d)
    let v2 := a * a - b * b + c * c - d * d
    let v3 := 2 * (c * d + a * b)
    let w1 := 2 * (b * d + a * c)
    let w2 := 2 * (c * d - a * b)
    let w3 := a * a - b * b - c * c + d * d
    (nc : ℝ) ^ 2 + (ns : ℝ) ^ 2 = (D1 : ℝ) ^ 2 ∧
    (u1 : ℝ) ^ 2 + (u2 : ℝ) ^ 2 + (u3 : ℝ) ^ 2 = (D2 : ℝ) ^ 2 ∧
    (v1 : ℝ) ^ 2 + (v2 : ℝ) ^ 2 + (v3 : ℝ) ^ 2 = (D2 : ℝ) ^ 2 ∧
    (u1 : ℝ) * v1 + u2 * v2 + u3 * v3 = 0 ∧
    (w1 : ℝ) * D2 = u2 * v3 - u3 * v2 ∧
    (w2 : ℝ) * D2 = u3 * v1 - u1 * v3 ∧
    (w3 : ℝ) * D2 = u1 * v2 - u2 * v1 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := geom_int_ids p qZ a b c d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hR := congrArg (Int.cast (R := ℝ)) g1; push_cast at hR ⊢; linear_combination hR
  · have hR := congrArg (Int.cast (R := ℝ)) g2; push_cast at hR ⊢; linear_combination hR
  · have hR := congrArg (Int.cast (R := ℝ)) g3; push_cast at hR ⊢; linear_combination hR
  · have hR := congrArg (Int.cast (R := ℝ)) g4; push_cast at hR ⊢; linear_combination hR
  · have hR := congrArg (Int.cast (R := ℝ)) g5; push_cast at hR ⊢; linear_combination hR
  · have hR := congrArg (Int.cast (R := ℝ)) g6; push_cast at hR ⊢; linear_combination hR
  · have hR := congrArg (Int.cast (R := ℝ)) g7; push_cast at hR ⊢; linear_combination hR

private lemma quatZ_vw_eq (nc ns D1 D2 k1 k2 k3 : ℤ) (den : ℕ)
    (cR sR x1R x2R x3R : ℝ)
    (hden : (den : ℝ) = (D1 : ℝ) * (D2 : ℝ))
    (hcR : cR = (nc : ℝ) / D1) (hsR : sR = (ns : ℝ) / D1)
    (hx1 : x1R = (k1 : ℝ) / D2) (hx2 : x2R = (k2 : ℝ) / D2) (hx3 : x3R = (k3 : ℝ) / D2)
    (hD1 : (D1 : ℝ) ≠ 0) (hD2 : (D2 : ℝ) ≠ 0) :
    quatZVal (((nc * D2, ns * k1), (ns * k2, ns * k3)), den) =
      ⟨cR, sR * x1R, sR * x2R, sR * x3R⟩ := by
  ext <;> simp only [quatZVal, hden, hcR, hsR, hx1, hx2, hx3] <;> push_cast <;> field_simp [hD1, hD2]

private lemma unit_quat_dist_bound {cR sR u1 u2 u3 ε : ℝ}
    (hcsR : cR ^ 2 + sR ^ 2 = 1) (hcR_nonneg : 0 ≤ cR) (hsR_nonneg : 0 ≤ sR)
    (huR : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (hε_pos : 0 < ε) (hs_le_sqrt : sR ≤ Real.sqrt ε)
    (hn : quatNormSq ⟨cR, sR * u1, sR * u2, sR * u3⟩ = 1) :
    opDist 1 (quatSU ⟨cR, sR * u1, sR * u2, sR * u3⟩ hn) < 10 * Real.sqrt ε := by
  have h1 : (1 : SU 2) = quatSU ⟨1, 0, 0, 0⟩ (by simp [quatNormSq]) := quatSU_one.symm
  rw [h1, opDist_quatSU]
  have hnorm : quatNormSq (quatSub ⟨1, 0, 0, 0⟩ ⟨cR, sR * u1, sR * u2, sR * u3⟩) = 2 * (1 - cR) := by
    simp only [quatNormSq, quatSub]
    calc (1 - cR) ^ 2 + (0 - sR * u1) ^ 2 + (0 - sR * u2) ^ 2 + (0 - sR * u3) ^ 2
        = (1 - 2 * cR + cR ^ 2) + sR ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by ring
      _ = 1 - 2 * cR + (cR ^ 2 + sR ^ 2) := by rw [huR, mul_one]; ring
      _ = 2 * (1 - cR) := by rw [hcsR]; ring
  rw [hnorm]
  have h2c : 2 * (1 - cR) ≤ 2 * sR ^ 2 := by
    have hc_le : cR ≤ 1 := by nlinarith only [hcsR, sq_nonneg sR]
    nlinarith only [hcsR, hcR_nonneg, hc_le]
  have hlt : Real.sqrt (2 * (1 - cR)) ≤ Real.sqrt 2 * sR := by
    calc Real.sqrt (2 * (1 - cR)) ≤ Real.sqrt (2 * sR ^ 2) := Real.sqrt_le_sqrt h2c
      _ = Real.sqrt 2 * Real.sqrt (sR ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * sR := by rw [Real.sqrt_sq hsR_nonneg]
  have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqe : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  calc Real.sqrt (2 * (1 - cR)) ≤ Real.sqrt 2 * sR := hlt
    _ ≤ Real.sqrt 2 * Real.sqrt ε := mul_le_mul_of_nonneg_left hs_le_sqrt (Real.sqrt_nonneg 2)
    _ < 2 * Real.sqrt ε := mul_lt_mul_of_pos_right hsqrt2 hsqe
    _ < 10 * Real.sqrt ε := by linarith only [hsqe]

private lemma gc_geom_ratios
    (a_H b_H c_H d_H D2 u1 u2 u3 v1 v2 v3 w1 w2 w3 p qZ nc ns D1 : ℤ)
    (cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R : ℝ)
    (hD2 : D2 = a_H * a_H + b_H * b_H + c_H * c_H + d_H * d_H)
    (hu1 : u1 = a_H * a_H + b_H * b_H - c_H * c_H - d_H * d_H)
    (hu2 : u2 = 2 * (b_H * c_H + a_H * d_H))
    (hu3 : u3 = 2 * (b_H * d_H - a_H * c_H))
    (hv1 : v1 = 2 * (b_H * c_H - a_H * d_H))
    (hv2 : v2 = a_H * a_H - b_H * b_H + c_H * c_H - d_H * d_H)
    (hv3 : v3 = 2 * (c_H * d_H + a_H * b_H))
    (hw1 : w1 = 2 * (b_H * d_H + a_H * c_H))
    (hw2 : w2 = 2 * (c_H * d_H - a_H * b_H))
    (hw3 : w3 = a_H * a_H - b_H * b_H - c_H * c_H + d_H * d_H)
    (hnc : nc = qZ * qZ - p * p) (hns : ns = 2 * p * qZ) (hD1 : D1 = p * p + qZ * qZ)
    (hD1_ne : (D1 : ℝ) ≠ 0) (hD2_ne : (D2 : ℝ) ≠ 0)
    (hcR : cR = (nc : ℝ) / D1) (hsR : sR = (ns : ℝ) / D1)
    (hu1R : u1R = (u1 : ℝ) / D2) (hu2R : u2R = (u2 : ℝ) / D2) (hu3R : u3R = (u3 : ℝ) / D2)
    (hv1R : v1R = (v1 : ℝ) / D2) (hv2R : v2R = (v2 : ℝ) / D2) (hv3R : v3R = (v3 : ℝ) / D2)
    (hw1R : w1R = (w1 : ℝ) / D2) (hw2R : w2R = (w2 : ℝ) / D2) (hw3R : w3R = (w3 : ℝ) / D2) :
    cR ^ 2 + sR ^ 2 = 1 ∧
    u1R ^ 2 + u2R ^ 2 + u3R ^ 2 = 1 ∧
    v1R ^ 2 + v2R ^ 2 + v3R ^ 2 = 1 ∧
    u1R * v1R + u2R * v2R + u3R * v3R = 0 ∧
    w1R = u2R * v3R - u3R * v2R ∧
    w2R = u3R * v1R - u1R * v3R ∧
    w3R = u1R * v2R - u2R * v1R ∧
    quatNormSq ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ = 1 ∧
    quatNormSq ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ = 1 := by
  obtain ⟨hid1R, hid2R, hid3R, hid4R, hid5R, hid6R, hid7R⟩ := geom_real_ids p qZ a_H b_H c_H d_H
  have hcsR : cR ^ 2 + sR ^ 2 = 1 := by
    rw [hcR, hsR]; field_simp [hD1_ne]; rw [hnc, hns, hD1]; exact hid1R
  have huR : u1R ^ 2 + u2R ^ 2 + u3R ^ 2 = 1 := by
    rw [hu1R, hu2R, hu3R]; field_simp [hD2_ne]; rw [hu1, hu2, hu3, hD2]; exact hid2R
  have hvR : v1R ^ 2 + v2R ^ 2 + v3R ^ 2 = 1 := by
    rw [hv1R, hv2R, hv3R]; field_simp [hD2_ne]; rw [hv1, hv2, hv3, hD2]; exact hid3R
  have huvR : u1R * v1R + u2R * v2R + u3R * v3R = 0 := by
    rw [hu1R, hu2R, hu3R, hv1R, hv2R, hv3R]
    field_simp [hD2_ne]; rw [hu1, hu2, hu3, hv1, hv2, hv3, hid4R, mul_zero]
  have hwR1 : w1R = u2R * v3R - u3R * v2R := by
    rw [hw1R, hu2R, hu3R, hv2R, hv3R]
    field_simp [hD2_ne]; rw [hw1, hu2, hu3, hv2, hv3, hD2]; exact hid5R
  have hwR2 : w2R = u3R * v1R - u1R * v3R := by
    rw [hw2R, hu1R, hu3R, hv1R, hv3R]
    field_simp [hD2_ne]; rw [hw2, hu1, hu3, hv1, hv3, hD2]; exact hid6R
  have hwR3 : w3R = u1R * v2R - u2R * v1R := by
    rw [hw3R, hu1R, hu2R, hv1R, hv2R]
    field_simp [hD2_ne]; rw [hw3, hu1, hu2, hv1, hv2, hD2]; exact hid7R
  have hV_norm : quatNormSq ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ = 1 := by
    simp only [quatNormSq]; nlinarith only [hcsR, huR]
  have hW_norm : quatNormSq ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ = 1 := by
    simp only [quatNormSq]; nlinarith only [hcsR, hvR]
  exact ⟨hcsR, huR, hvR, huvR, hwR1, hwR2, hwR3, hV_norm, hW_norm⟩

private lemma gc_spec_large_quat (P N R : ℕ) (iq1 iq2 iq3 : ℤ)
    (hP_pos : 0 < P) (hN_def : N = (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs)
    (hsmall : ¬ N ≤ 16 * P) (hR_def : R = Nat.sqrt N)
    (hN_lt_R1 : N < (R + 1) ^ 2) (has_lt_bs : Nat.sqrt (2 * R * P) < 2 * P)
    (a_H b_H c_H d_H D2 u1 u2 u3 v1 v2 v3 : ℤ)
    (bs as B1 : ℕ) (p qZ nc ns D1 : ℤ)
    (ha_H : a_H = if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2)
    (hb_H : b_H = if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3)
    (hc_H : c_H = if 0 ≤ iq3 then iq1 else 0)
    (hd_H : d_H = if 0 ≤ iq3 then 0 else iq1)
    (hD2 : D2 = a_H * a_H + b_H * b_H + c_H * c_H + d_H * d_H)
    (hu1 : u1 = a_H * a_H + b_H * b_H - c_H * c_H - d_H * d_H)
    (hu2 : u2 = 2 * (b_H * c_H + a_H * d_H))
    (hu3 : u3 = 2 * (b_H * d_H - a_H * c_H))
    (hv1 : v1 = 2 * (b_H * c_H - a_H * d_H))
    (hv2 : v2 = a_H * a_H - b_H * b_H + c_H * c_H - d_H * d_H)
    (hv3 : v3 = 2 * (c_H * d_H + a_H * b_H))
    (hbs : bs = 2 * P) (has_eq : as = Nat.sqrt (2 * R * P))
    (hB1 : B1 = Nat.sqrt (bs * bs - as * as))
    (hp : p = (as : ℤ)) (hqZ : qZ = ((bs + B1 : ℕ) : ℤ))
    (hnc : nc = qZ * qZ - p * p) (hns : ns = 2 * p * qZ) (hD1 : D1 = p * p + qZ * qZ)
    (cR sR u1R u2R u3R v1R v2R v3R : ℝ)
    (hcR : cR = (nc : ℝ) / D1) (hsR : sR = (ns : ℝ) / D1)
    (hu1R : u1R = (u1 : ℝ) / D2) (hu2R : u2R = (u2 : ℝ) / D2) (hu3R : u3R = (u3 : ℝ) / D2)
    (hv1R : v1R = (v1 : ℝ) / D2) (hv2R : v2R = (v2 : ℝ) / D2) (hv3R : v3R = (v3 : ℝ) / D2)
    (hD1_pos : 1 ≤ D1) (hD2_pos : 1 ≤ D2)
    (hV_norm : quatNormSq ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ = 1)
    (hW_norm : quatNormSq ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ = 1) :
    quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1 =
      quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm ∧
    quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2 =
      quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm := by
  have _ := hN_lt_R1
  have hden_eq : (((D1 * D2).natAbs : ℕ) : ℝ) = (D1 : ℝ) * (D2 : ℝ) := by
    have hnat : ((D1 * D2).natAbs : ℤ) = D1 * D2 := Int.natAbs_of_nonneg (mul_pos hD1_pos hD2_pos).le
    rw [← Int.cast_natCast, hnat, Int.cast_mul]
  have hD1_ne : (D1 : ℝ) ≠ 0 := (by exact_mod_cast hD1_pos : (0 : ℝ) < D1).ne'
  have hD2_ne : (D2 : ℝ) ≠ 0 := (by exact_mod_cast hD2_pos : (0 : ℝ) < D2).ne'
  have hL := @gcCore_large_eq P N R iq1 iq2 iq3 hN_def hsmall hR_def has_lt_bs
    a_H b_H c_H d_H D2 u1 u2 u3 v1 v2 v3
    ha_H hb_H hc_H hd_H hD2 hu1 hu2 hu3 hv1 hv2 hv3
    bs as B1 p qZ nc ns D1
    hbs has_eq hB1 hp hqZ hnc hns hD1
  have hV_quat : quatZVal (((nc * D2, ns * u1), (ns * u2, ns * u3)), (D1 * D2).natAbs) =
      ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ :=
    quatZ_vw_eq nc ns D1 D2 u1 u2 u3 (D1 * D2).natAbs cR sR u1R u2R u3R
      hden_eq hcR hsR hu1R hu2R hu3R hD1_ne hD2_ne
  have hW_quat : quatZVal (((nc * D2, ns * v1), (ns * v2, ns * v3)), (D1 * D2).natAbs) =
      ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ :=
    quatZ_vw_eq nc ns D1 D2 v1 v2 v3 (D1 * D2).natAbs cR sR v1R v2R v3R
      hden_eq hcR hsR hv1R hv2R hv3R hD1_ne hD2_ne
  have hV1 : quatZVal (gcCore P iq1 iq2 iq3).1 = ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ := by
    have hL1 : (gcCore P iq1 iq2 iq3).1 = (((nc * D2, ns * u1), (ns * u2, ns * u3)), (D1 * D2).natAbs) :=
      congrArg Prod.fst hL
    rw [hL1]; exact hV_quat
  have hW1 : quatZVal (gcCore P iq1 iq2 iq3).2 = ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ := by
    have hL2 : (gcCore P iq1 iq2 iq3).2 = (((nc * D2, ns * v1), (ns * v2, ns * v3)), (D1 * D2).natAbs) :=
      congrArg Prod.snd hL
    rw [hL2]; exact hW_quat
  have h1 := @quatSU_congr (quatZVal (gcCore P iq1 iq2 iq3).1) ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩
    hV1 (gcCore_normSq hP_pos iq1 iq2 iq3).1 hV_norm
  have h2 := @quatSU_congr (quatZVal (gcCore P iq1 iq2 iq3).2) ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩
    hW1 (gcCore_normSq hP_pos iq1 iq2 iq3).2 hW_norm
  exact ⟨h1, h2⟩

private lemma gc_spec_large_bounds (P R : ℕ) (ε r cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R : ℝ)
    (Δ : SU 2) (q : Quat) (V W : SU 2)
    (hPR_pos : (0 : ℝ) < P) (hR_ge_3sqrt : 3 * Real.sqrt P ≤ R)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4)
    (hinvSqrtP : 1 / Real.sqrt P ≤ 1 / 100 * ε ^ 2)
    (hq_def : q = suToQuat Δ) (hqnorm : quatNormSq q = 1)
    (hq0_le : q.w ≤ 1) (h2q0_lt : 2 * (1 - q.w) < ε ^ 2)
    (hr_nonneg : 0 ≤ r) (hr_pos : 0 < r) (hr_lt_eps : r < ε)
    (hcsR : cR ^ 2 + sR ^ 2 = 1) (hcR_nonneg : 0 ≤ cR) (hsR_nonneg : 0 ≤ sR)
    (huR : u1R ^ 2 + u2R ^ 2 + u3R ^ 2 = 1) (hvR : v1R ^ 2 + v2R ^ 2 + v3R ^ 2 = 1)
    (huvR : u1R * v1R + u2R * v2R + u3R * v3R = 0)
    (hwR1 : w1R = u2R * v3R - u3R * v2R) (hwR2 : w2R = u3R * v1R - u1R * v3R)
    (hwR3 : w3R = u1R * v2R - u2R * v1R)
    (hs_sq_err : |sR ^ 2 - r / 2| ≤ 6 / (P : ℝ))
    (hw_d_err : Real.sqrt ((w1R - q.x / r) ^ 2 + (w2R - q.y / r) ^ 2 + (w3R - q.z / r) ^ 2) ≤ 10 / R)
    (hV_norm : quatNormSq ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ = 1)
    (hW_norm : quatNormSq ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ = 1)
    (hV_eq : V = quatSU ⟨cR, sR * u1R, sR * u2R, sR * u3R⟩ hV_norm)
    (hW_eq : W = quatSU ⟨cR, sR * v1R, sR * v2R, sR * v3R⟩ hW_norm) :
    opDist (V * W * V⁻¹ * W⁻¹) Δ < 200 * ε ^ ((3 : ℝ) / 2) ∧
    opDist 1 V < 10 * Real.sqrt ε ∧
    opDist 1 W < 10 * Real.sqrt ε := by
  have hs_sq_le_eps : sR ^ 2 ≤ ε := by
    have hp6 : 6 / (P : ℝ) ≤ 6 / 10000 * ε ^ 4 := by
      linarith only [show (6 : ℝ) / (P : ℝ) = 6 * (1 / (P : ℝ)) by ring, hinvP]
    have he4 : ε ^ 4 ≤ ε := by
      calc ε ^ 4 = ε * ε ^ 3 := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε_pos.le (by linarith only [hε_le])) hε_pos.le
        _ = ε := mul_one ε
    have he4_nn : 0 ≤ ε ^ 4 := Even.pow_nonneg (by decide : Even 4) ε
    linarith only [abs_le.mp hs_sq_err, hp6, he4, he4_nn, hr_lt_eps, hε_pos]
  have hs_le_sqrt : sR ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le hs_sq_le_eps
  subst hV_eq hW_eq
  refine ⟨?_, ?_, ?_⟩
  · exact gc_comm_bound P R ε r cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R Δ q
      hPR_pos hR_ge_3sqrt hε_pos hε_le hinvP hinvSqrtP hq_def hqnorm hq0_le h2q0_lt
      hr_nonneg hr_pos hr_lt_eps hcsR hcR_nonneg hsR_nonneg huR hvR huvR hwR1 hwR2 hwR3
      hs_sq_err hs_sq_le_eps hw_d_err hV_norm hW_norm
  · exact unit_quat_dist_bound hcsR hcR_nonneg hsR_nonneg huR hε_pos hs_le_sqrt hV_norm
  · exact unit_quat_dist_bound hcsR hcR_nonneg hsR_nonneg hvR hε_pos hs_le_sqrt hW_norm

private lemma gc_spec_large_core (P N R : ℕ) (ε r : ℝ) (iq1 iq2 iq3 : ℤ) (Δ : SU 2) (q : Quat)
    (hP_pos : 0 < P) (hPR_pos : (0 : ℝ) < P) (hPR_ge : (16384 : ℝ) ≤ P)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4)
    (hinvSqrtP : 1 / Real.sqrt P ≤ 1 / 100 * ε ^ 2)
    (hq_def : q = suToQuat Δ) (hqnorm : quatNormSq q = 1)
    (hq0_le : q.w ≤ 1) (h2q0_lt : 2 * (1 - q.w) < ε ^ 2)
    (hr_nonneg : 0 ≤ r) (hr_lt_eps : r < ε)
    (hr_eq_xyz : r = Real.sqrt (q.x ^ 2 + q.y ^ 2 + q.z ^ 2)) (hr_sq : r ^ 2 = q.x ^ 2 + q.y ^ 2 + q.z ^ 2)
    (hN_def : N = (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs)
    (hNR : (N : ℝ) = (iq1 : ℝ) ^ 2 + iq2 ^ 2 + iq3 ^ 2)
    (hd_err : Real.sqrt (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) ≤ 2 / P)
    (hsmall : ¬ N ≤ 16 * P) (hR_def : R = Nat.sqrt N)
    (hR2_le : R ^ 2 ≤ N) (hN_lt_R1 : N < (R + 1) ^ 2)
    (hR_ge_3sqrt : 3 * Real.sqrt P ≤ R) (hRR_pos : (0 : ℝ) < R)
    (hrN_err : |((R : ℝ) / P) - r| ≤ 3 / P) (hr_pos : 0 < r)
    (has_lt_bs : Nat.sqrt (2 * R * P) < 2 * P)
    (a_H b_H c_H d_H D2 u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℤ)
    (bs as B1 : ℕ) (p qZ nc ns D1 : ℤ)
    (ha_H : a_H = if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2)
    (hb_H : b_H = if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3)
    (hc_H : c_H = if 0 ≤ iq3 then iq1 else 0)
    (hd_H : d_H = if 0 ≤ iq3 then 0 else iq1)
    (hD2 : D2 = a_H * a_H + b_H * b_H + c_H * c_H + d_H * d_H)
    (hu1 : u1 = a_H * a_H + b_H * b_H - c_H * c_H - d_H * d_H)
    (hu2 : u2 = 2 * (b_H * c_H + a_H * d_H))
    (hu3 : u3 = 2 * (b_H * d_H - a_H * c_H))
    (hv1 : v1 = 2 * (b_H * c_H - a_H * d_H))
    (hv2 : v2 = a_H * a_H - b_H * b_H + c_H * c_H - d_H * d_H)
    (hv3 : v3 = 2 * (c_H * d_H + a_H * b_H))
    (hw1 : w1 = 2 * (b_H * d_H + a_H * c_H))
    (hw2 : w2 = 2 * (c_H * d_H - a_H * b_H))
    (hw3 : w3 = a_H * a_H - b_H * b_H - c_H * c_H + d_H * d_H)
    (hbs : bs = 2 * P) (has_eq : as = Nat.sqrt (2 * R * P))
    (hB1 : B1 = Nat.sqrt (bs * bs - as * as))
    (hp : p = (as : ℤ)) (hqZ : qZ = ((bs + B1 : ℕ) : ℤ))
    (hnc : nc = qZ * qZ - p * p) (hns : ns = 2 * p * qZ) (hD1 : D1 = p * p + qZ * qZ)
    (cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R : ℝ)
    (hcR : cR = (nc : ℝ) / D1) (hsR : sR = (ns : ℝ) / D1)
    (hu1R : u1R = (u1 : ℝ) / D2) (hu2R : u2R = (u2 : ℝ) / D2) (hu3R : u3R = (u3 : ℝ) / D2)
    (hv1R : v1R = (v1 : ℝ) / D2) (hv2R : v2R = (v2 : ℝ) / D2) (hv3R : v3R = (v3 : ℝ) / D2)
    (hw1R : w1R = (w1 : ℝ) / D2) (hw2R : w2R = (w2 : ℝ) / D2) (hw3R : w3R = (w3 : ℝ) / D2) :
    opDist (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1 *
        quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2 *
        (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1)⁻¹ *
        (quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2)⁻¹) Δ <
      200 * ε ^ ((3 : ℝ) / 2) ∧
    opDist 1 (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1) < 10 * Real.sqrt ε ∧
    opDist 1 (quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2) < 10 * Real.sqrt ε := by
  have _ := hr_eq_xyz
  have hR1_Z : (1 : ℤ) ≤ R := by
    have hR1N : 1 ≤ R := by
      by_contra h0
      have : R = 0 := by omega
      rw [this] at hN_lt_R1
      omega
    exact_mod_cast hR1N
  have hD2_pos : 1 ≤ D2 := by
    by_cases hz : 0 ≤ iq3
    · rw [hD2, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]
      nlinarith only [hR1_Z, hz, sq_nonneg iq1, sq_nonneg iq2]
    · have hz_lt : iq3 < 0 := not_le.mp hz
      rw [hD2, ha_H, hb_H, hc_H, hd_H]; simp only [hz, ↓reduceIte]
      nlinarith only [hR1_Z, hz_lt, sq_nonneg iq1, sq_nonneg iq2]
  have hD1_pos : 1 ≤ D1 := by
    have hqZ_ge2 : (2 : ℤ) ≤ qZ := by rw [hqZ, hbs]; omega
    rw [hD1]; nlinarith only [hqZ_ge2, sq_nonneg p]
  have hD1R_pos : (0 : ℝ) < D1 := by exact_mod_cast hD1_pos
  have hD2R_pos : (0 : ℝ) < D2 := by exact_mod_cast hD2_pos
  have hcR_nonneg : 0 ≤ cR := by
    have hB1_le : as ≤ bs + B1 := by omega
    have hnc_ge : 0 ≤ nc := by
      have hp_le : p ≤ qZ := by rw [hp, hqZ]; exact_mod_cast hB1_le
      have hp0 : (0 : ℤ) ≤ p := by rw [hp]; omega
      rw [hnc]; nlinarith only [hp_le, hp0]
    rw [hcR]; exact div_nonneg (by exact_mod_cast hnc_ge) hD1R_pos.le
  have hsR_nonneg : 0 ≤ sR := by rw [hsR, hns, hp, hqZ]; positivity
  obtain ⟨hcsR, huR, hvR, huvR, hwR1, hwR2, hwR3, hV_norm, hW_norm⟩ :=
    gc_geom_ratios a_H b_H c_H d_H D2 u1 u2 u3 v1 v2 v3 w1 w2 w3 p qZ nc ns D1
      cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R
      hD2 hu1 hu2 hu3 hv1 hv2 hv3 hw1 hw2 hw3 hnc hns hD1
      hD1R_pos.ne' hD2R_pos.ne' hcR hsR hu1R hu2R hu3R hv1R hv2R hv3R hw1R hw2R hw3R
  obtain ⟨hgc1', hgc2'⟩ :=
    gc_spec_large_quat P N R iq1 iq2 iq3 hP_pos hN_def hsmall hR_def hN_lt_R1 has_lt_bs
      a_H b_H c_H d_H D2 u1 u2 u3 v1 v2 v3 bs as B1 p qZ nc ns D1
      ha_H hb_H hc_H hd_H hD2 hu1 hu2 hu3 hv1 hv2 hv3
      hbs has_eq hB1 hp hqZ hnc hns hD1 cR sR u1R u2R u3R v1R v2R v3R
      hcR hsR hu1R hu2R hu3R hv1R hv2R hv3R hD1_pos hD2_pos hV_norm hW_norm
  have hs_sq_err : |sR ^ 2 - r / 2| ≤ 6 / (P : ℝ) :=
    gc_hs_sq_err P R r cR sR hbs has_eq hB1 hp hqZ hns hD1 hsR hPR_pos hPR_ge
      (by rw [has_eq, hbs]; exact has_lt_bs) hD1R_pos hcsR hsR_nonneg hrN_err
  have hw_iq : Real.sqrt ((w1R - (iq1 : ℝ) / R) ^ 2 + (w2R - (iq2 : ℝ) / R) ^ 2 + (w3R - (iq3 : ℝ) / R) ^ 2) ≤ 5 / R :=
    gc_hw_iq R N iq1 iq2 iq3 ha_H hb_H hc_H hd_H hD2 hw1 hw2 hw3 hw1R hw2R hw3R hR2_le hN_lt_R1 hNR hRR_pos hD2R_pos
  have hw_d_err : Real.sqrt ((w1R - q.x / r) ^ 2 + (w2R - q.y / r) ^ 2 + (w3R - q.z / r) ^ 2) ≤ 10 / R :=
    gc_hiq_d P R iq1 iq2 iq3 r w1R w2R w3R q hPR_pos hRR_pos hr_nonneg hr_pos hr_sq hrN_err hd_err hw_iq
  exact gc_spec_large_bounds P R ε r cR sR u1R u2R u3R v1R v2R v3R w1R w2R w3R Δ q
    (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1)
    (quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2)
    hPR_pos hR_ge_3sqrt hε_pos hε_le hinvP hinvSqrtP hq_def hqnorm hq0_le h2q0_lt
    hr_nonneg hr_pos hr_lt_eps hcsR hcR_nonneg hsR_nonneg huR hvR huvR hwR1 hwR2 hwR3
    hs_sq_err hw_d_err hV_norm hW_norm hgc1' hgc2'

private lemma gc_spec_large (P N : ℕ) (ε r : ℝ) (iq1 iq2 iq3 : ℤ) (Δ : SU 2) (q : Quat)
    (hP_pos : 0 < P) (hPR_pos : (0 : ℝ) < P) (hPR_ge : (16384 : ℝ) ≤ P)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4)
    (hinvSqrtP : 1 / Real.sqrt P ≤ 1 / 100 * ε ^ 2)
    (hq_def : q = suToQuat Δ) (hqnorm : quatNormSq q = 1)
    (hq0_le : q.w ≤ 1) (h2q0_lt : 2 * (1 - q.w) < ε ^ 2)
    (hr_nonneg : 0 ≤ r) (hr_lt_eps : r < ε)
    (hr_eq_xyz : r = Real.sqrt (q.x ^ 2 + q.y ^ 2 + q.z ^ 2))
    (hN_def : N = (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs)
    (hNR : (N : ℝ) = (iq1 : ℝ) ^ 2 + iq2 ^ 2 + iq3 ^ 2)
    (hd_err : Real.sqrt (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) ≤ 2 / P)
    (hsmall : ¬ N ≤ 16 * P) :
    opDist (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1 *
        quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2 *
        (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1)⁻¹ *
        (quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2)⁻¹) Δ <
      200 * ε ^ ((3 : ℝ) / 2) ∧
    opDist 1 (quatSU (quatZVal (gcCore P iq1 iq2 iq3).1) (gcCore_normSq hP_pos iq1 iq2 iq3).1) < 10 * Real.sqrt ε ∧
    opDist 1 (quatSU (quatZVal (gcCore P iq1 iq2 iq3).2) (gcCore_normSq hP_pos iq1 iq2 iq3).2) < 10 * Real.sqrt ε := by
  have hN_gt : 16 * P < N := not_le.mp hsmall
  obtain ⟨R, hR_def⟩ : ∃ R, R = Nat.sqrt N := ⟨_, rfl⟩
  have hR2_le : R ^ 2 ≤ N := by rw [hR_def, sq]; exact Nat.sqrt_le N
  have hN_lt_R1 : N < (R + 1) ^ 2 := by rw [hR_def, sq]; exact Nat.lt_succ_sqrt N
  have hr_sq : r ^ 2 = q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
    rw [hr_eq_xyz, Real.sq_sqrt (by positivity)]
  obtain ⟨hR_ge_3sqrt, hRR_pos, hrN_err, hr_pos, hRP_le, has_lt_bs⟩ :=
    gc_large_R_bounds P N R ε r iq1 iq2 iq3 q.x q.y q.z hPR_pos hPR_ge hε_pos hε_le hinvP
      hr_eq_xyz hr_lt_eps hN_gt hR2_le hN_lt_R1 hNR hd_err
  exact gc_spec_large_core P N R ε r iq1 iq2 iq3 Δ q
    hP_pos hPR_pos hPR_ge hε_pos hε_le hinvP hinvSqrtP hq_def hqnorm hq0_le h2q0_lt
    hr_nonneg hr_lt_eps hr_eq_xyz hr_sq hN_def hNR hd_err hsmall hR_def hR2_le hN_lt_R1
    hR_ge_3sqrt hRR_pos hrN_err hr_pos has_lt_bs
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma gc_spec_small (P N : ℕ) (ε r : ℝ) (iq1 iq2 iq3 : ℤ) (Δ : SU 2) (q : Quat)
    (hPR_pos : (0 : ℝ) < P) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4) (hinvSqrtP : 1 / Real.sqrt P ≤ 1 / 100 * ε ^ 2)
    (hqnorm : quatNormSq q = 1) (hq0_ge : 99 / 100 ≤ q.w) (hq0_le : q.w ≤ 1)
    (hΔ_eq : opDist 1 Δ = Real.sqrt (quatNormSq (quatSub ⟨1, 0, 0, 0⟩ q)))
    (h1q0 : quatNormSq (quatSub ⟨1, 0, 0, 0⟩ q) = 2 * (1 - q.w))
    (hr_nonneg : 0 ≤ r) (hr_eq : r = Real.sqrt (q.x ^ 2 + q.y ^ 2 + q.z ^ 2))
    (hNR : (N : ℝ) = (iq1 : ℝ) ^ 2 + iq2 ^ 2 + iq3 ^ 2)
    (hd_err : Real.sqrt (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) ≤ 2 / P)
    (hsmall : N ≤ 16 * P) :
    opDist 1 Δ < 200 * ε ^ ((3 : ℝ) / 2) := by
  have hr_bound : r ≤ 4 / Real.sqrt P + 2 / P := by
    have htri := norm3_triangle q.x q.y q.z ((iq1 : ℝ) / P) ((iq2 : ℝ) / P) ((iq3 : ℝ) / P)
    have hrN : Real.sqrt (((iq1 : ℝ) / P) ^ 2 + ((iq2 : ℝ) / P) ^ 2 + ((iq3 : ℝ) / P) ^ 2) ≤ 4 / Real.sqrt P := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨div_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
      have hN_le : (N : ℝ) ≤ 16 * P := by exact_mod_cast hsmall
      calc ((iq1 : ℝ) / P) ^ 2 + ((iq2 : ℝ) / P) ^ 2 + ((iq3 : ℝ) / P) ^ 2
          = (N : ℝ) / (P : ℝ) ^ 2 := by rw [hNR]; ring
        _ ≤ (16 * P) / (P : ℝ) ^ 2 := div_le_div_of_nonneg_right hN_le (sq_nonneg _)
        _ = (4 / Real.sqrt P) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hPR_pos.le]; field_simp [hPR_pos.ne']; norm_num
    have hdiff : Real.sqrt ((q.x - iq1 / P) ^ 2 + (q.y - iq2 / P) ^ 2 + (q.z - iq3 / P) ^ 2) ≤ 2 / P := by
      have hsq_eq : (q.x - (iq1 : ℝ) / P) ^ 2 + (q.y - (iq2 : ℝ) / P) ^ 2 + (q.z - (iq3 : ℝ) / P) ^ 2 =
          ((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2 := by ring
      rw [hsq_eq]; exact hd_err
    rw [← hr_eq] at htri
    linarith only [hrN, (abs_le.mp (htri.trans hdiff)).2]
  have h1 : 2 * (1 - q.w) ≤ 2 * r ^ 2 := by
    have hge1 : 1 + q.w ≥ 1 := by linarith only [hq0_ge]
    have hr_sq : r ^ 2 = q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
      rw [hr_eq, Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
    have h1_sq : 1 - q.w ^ 2 = r ^ 2 := by
      unfold quatNormSq at hqnorm; rw [hr_sq]; linarith only [hqnorm]
    nlinarith only [hge1, h1_sq, hq0_le]
  have hop : opDist 1 Δ ≤ Real.sqrt 2 * r := by
    rw [hΔ_eq, h1q0]
    calc Real.sqrt (2 * (1 - q.w)) ≤ Real.sqrt (2 * r ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Real.sqrt (r ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * r := by rw [Real.sqrt_sq hr_nonneg]
  have hε_le_1 : ε ≤ 1 := by linarith only [hε_le]
  have hε2_le_1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le_1
  have hr_small : r ≤ 5 / 100 * ε ^ 2 := by
    have h2p : 2 / (P : ℝ) ≤ 2 / 10000 * ε ^ 4 :=
      (show 2 / (P : ℝ) = 2 * (1 / (P : ℝ)) by ring).symm ▸
        (mul_le_mul_of_nonneg_left hinvP (by norm_num)).trans_eq (by ring)
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε2_le_1 (sq_nonneg _)
        _ = ε ^ 2 := mul_one _
    have h_step : 4 * (1 / Real.sqrt P) + 2 / (P : ℝ) ≤ 4 * (1 / 100 * ε ^ 2) + 2 / 10000 * ε ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hinvSqrtP (by norm_num)) h2p
    have h_r : r ≤ 4 * (1 / Real.sqrt P) + 2 / (P : ℝ) := by
      have : 4 / Real.sqrt P = 4 * (1 / Real.sqrt P) := by ring
      linarith only [hr_bound, this]
    have h2 : 2 / 10000 * ε ^ 4 ≤ 2 / 10000 * ε ^ 2 := mul_le_mul_of_nonneg_left hε4 (by norm_num)
    linarith only [h_r, h_step, h2, sq_nonneg ε]
  have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hε2_le : ε ^ 2 ≤ ε ^ ((3 : ℝ) / 2) := by
    have h12 : ε ^ ((1 : ℝ) / 2) ≤ 1 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_one.mpr hε_le_1
    rw [show (3 : ℝ) / 2 = 2 - 1 / 2 by norm_num, Real.rpow_sub hε_pos, Real.rpow_two]
    exact le_div_iff₀ (Real.rpow_pos_of_pos hε_pos _) |>.mpr (mul_le_of_le_one_right (sq_nonneg _) h12)
  calc opDist 1 Δ ≤ Real.sqrt 2 * r := hop
    _ ≤ 2 * (5 / 100 * ε ^ 2) := mul_le_mul hsqrt2.le hr_small hr_nonneg (by norm_num)
    _ ≤ 2 * (5 / 100 * ε ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε2_le (by norm_num)) (by norm_num)
    _ = (1 / 10 : ℝ) * ε ^ ((3 : ℝ) / 2) := by ring
    _ < 200 * ε ^ ((3 : ℝ) / 2) := mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hε_pos _)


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


abbrev Q4ZP := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZP := Q4ZP × ℕ

def quatZOneP : QuatZP := (((1, 0), (0, 0)), 1)

def gcCoreLargeP (x : ℕ × (ℕ × (ℤ × (ℤ × ℤ)))) : QuatZP × QuatZP :=
  let P := x.1; let R := x.2.1; let iq1 := x.2.2.1; let iq2 := x.2.2.2.1; let iq3 := x.2.2.2.2
  let a : ℤ := if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2
  let b : ℤ := if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3
  let c : ℤ := if 0 ≤ iq3 then iq1 else 0
  let d : ℤ := if 0 ≤ iq3 then 0 else iq1
  let D2 : ℤ := a * a + b * b + c * c + d * d
  let u1 : ℤ := a * a + b * b - c * c - d * d
  let u2 : ℤ := 2 * (b * c + a * d)
  let u3 : ℤ := 2 * (b * d - a * c)
  let v1 : ℤ := 2 * (b * c - a * d)
  let v2 : ℤ := a * a - b * b + c * c - d * d
  let v3 : ℤ := 2 * (c * d + a * b)
  let bs : ℕ := 2 * P
  let as : ℕ := sqrtNat (2 * R * P)
  let B1 : ℕ := if as < bs then sqrtNat (bs * bs - as * as) else 0
  let p : ℤ := (as : ℤ)
  let q : ℤ := ((bs + B1 : ℕ) : ℤ)
  let nc : ℤ := q * q - p * p
  let ns : ℤ := 2 * p * q
  let D1 : ℤ := p * p + q * q
  let den : ℕ := (D1 * D2).natAbs
  ((((nc * D2, ns * u1), (ns * u2, ns * u3)), den),
   (((nc * D2, ns * v1), (ns * v2, ns * v3)), den))

@[fun_prop] theorem gcCoreLargeP_poly : Poly gcCoreLargeP := by unfold gcCoreLargeP; fun_prop

def gcCoreP (x : ℕ × (ℤ × (ℤ × ℤ))) : QuatZP × QuatZP :=
  let P := x.1; let iq1 := x.2.1; let iq2 := x.2.2.1; let iq3 := x.2.2.2
  let N : ℕ := (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs
  if N ≤ 16 * P then (quatZOneP, quatZOneP)
  else gcCoreLargeP (P, (sqrtNat N, (iq1, (iq2, iq3))))

@[fun_prop] theorem gcCoreP_poly : Poly gcCoreP := by unfold gcCoreP; fun_prop

def quatZBitsOk (x : ℕ × QuatZP) : Bool :=
  let lim := x.1; let q := x.2
  decide (q.1.1.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.1.2.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.2.natAbs.bits.length ≤ lim) &&
  decide (q.2.bits.length ≤ lim)

@[fun_prop] theorem quatZBitsOk_poly : Poly quatZBitsOk := by unfold quatZBitsOk; fun_prop

lemma bits_len_le_of_lt (m K : ℕ) (h : m < 2 ^ K) : m.bits.length ≤ K := by
  have : m.size ≤ K := Nat.size_le.mpr h
  rw [← Nat.size_eq_bits_len] at this
  exact this


lemma gcCore_bits_bound (P M : ℕ) (hP : P = 2 ^ M) (iq1 iq2 iq3 : ℤ)
    (hiq : iq1.natAbs ≤ P ∧ iq2.natAbs ≤ P ∧ iq3.natAbs ≤ P) :
    quatZBitsOk (4 * M + 12, (gcCore P iq1 iq2 iq3).1) = true ∧
    quatZBitsOk (4 * M + 12, (gcCore P iq1 iq2 iq3).2) = true := by
  have h_le_pow : ∀ n : ℕ, n ≤ 2 ^ (4 * M + 11) → n.bits.length ≤ 4 * M + 12 := by
    intro n hn
    have hlt : n < 2 ^ (4 * M + 12) := by
      have hpos : 0 < 2 ^ (4 * M + 11) := Nat.pow_pos (by decide)
      rw [show 4 * M + 12 = (4 * M + 11) + 1 by omega, pow_succ']
      omega
    exact bits_len_le_of_lt n (4 * M + 12) hlt
  have hP12 : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow M 2 (by decide)
  have h_one : quatZBitsOk (4 * M + 12, quatZOne) = true := by
    have h0 : (0 : ℤ).natAbs.bits.length ≤ 4 * M + 12 := by
      have : (0 : ℕ).bits.length = 0 := rfl
      rw [Int.natAbs_zero, this]; exact Nat.zero_le _
    have h1_nat : (1 : ℕ).bits.length ≤ 4 * M + 12 := by
      have : (1 : ℕ).bits.length = 1 := rfl
      rw [this]; omega
    have h1 : (1 : ℤ).natAbs.bits.length ≤ 4 * M + 12 := by
      rw [Int.natAbs_one]; exact h1_nat
    simp only [quatZBitsOk, quatZOne, Bool.and_eq_true]
    exact ⟨⟨⟨⟨decide_eq_true h1, decide_eq_true h0⟩, decide_eq_true h0⟩, decide_eq_true h0⟩, decide_eq_true h1_nat⟩
  dsimp only [gcCore]
  split_ifs with hN
  · exact ⟨h_one, h_one⟩
  · dsimp only [gcCoreLarge]
    obtain ⟨N, hN_def⟩ : ∃ x : ℕ, x = (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs := ⟨_, rfl⟩
    obtain ⟨R, hR_def⟩ : ∃ x : ℕ, x = Nat.sqrt N := ⟨_, rfl⟩
    rw [← hN_def, ← hR_def]
    have hN_le : N ≤ 3 * (P * P) := by
      have ha := Int.natAbs_add_le (iq1 * iq1 + iq2 * iq2) (iq3 * iq3)
      have hb := Int.natAbs_add_le (iq1 * iq1) (iq2 * iq2)
      simp only [Int.natAbs_mul] at ha hb
      have hp1 := Nat.mul_le_mul hiq.1 hiq.1
      have hp2 := Nat.mul_le_mul hiq.2.1 hiq.2.1
      have hp3 := Nat.mul_le_mul hiq.2.2 hiq.2.2
      rw [hN_def]; omega
    have hR_le : R ≤ 2 * P := by
      by_contra hlt
      have h1 : 2 * P + 1 ≤ R := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : R * R ≤ N := hR_def ▸ Nat.sqrt_le N
      have h4 : (2 * P + 1) * (2 * P + 1) = 4 * (P * P) + 4 * P + 1 := by ring
      omega
    obtain ⟨a, ha_def⟩ : ∃ x : ℤ, x = if 0 ≤ iq3 then (R : ℤ) + iq3 else -iq2 := ⟨_, rfl⟩
    obtain ⟨b, hb_def⟩ : ∃ x : ℤ, x = if 0 ≤ iq3 then -iq2 else (R : ℤ) - iq3 := ⟨_, rfl⟩
    obtain ⟨c, hc_def⟩ : ∃ x : ℤ, x = if 0 ≤ iq3 then iq1 else 0 := ⟨_, rfl⟩
    obtain ⟨d, hd_def⟩ : ∃ x : ℤ, x = if 0 ≤ iq3 then 0 else iq1 := ⟨_, rfl⟩
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def]
    have ha : a.natAbs ≤ 3 * P := by
      rw [ha_def]; split_ifs
      · have := Int.natAbs_add_le (R : ℤ) iq3; rw [Int.natAbs_natCast] at this; omega
      · rw [Int.natAbs_neg]; omega
    have hb : b.natAbs ≤ 3 * P := by
      rw [hb_def]; split_ifs
      · rw [Int.natAbs_neg]; omega
      · have := Int.natAbs_sub_le (R : ℤ) iq3; rw [Int.natAbs_natCast] at this; omega
    have hc3 : c.natAbs ≤ 3 * P := by
      rw [hc_def]; split_ifs <;> [omega; (rw [Int.natAbs_zero]; exact Nat.zero_le _)]
    have hd3 : d.natAbs ≤ 3 * P := by
      rw [hd_def]; split_ifs <;> [(rw [Int.natAbs_zero]; exact Nat.zero_le _); omega]
    have h4sum : (a * a + b * b + c * c + d * d).natAbs ≤ 36 * (P * P) ∧
        (a * a + b * b - c * c - d * d).natAbs ≤ 36 * (P * P) ∧
        (a * a - b * b + c * c - d * d).natAbs ≤ 36 * (P * P) := by
      have ha2 : (a * a).natAbs ≤ 9 * (P * P) := by
        rw [Int.natAbs_mul]; exact (Nat.mul_le_mul ha ha).trans_eq (by ring)
      have hb2 : (b * b).natAbs ≤ 9 * (P * P) := by
        rw [Int.natAbs_mul]; exact (Nat.mul_le_mul hb hb).trans_eq (by ring)
      have hc2 : (c * c).natAbs ≤ 9 * (P * P) := by
        rw [Int.natAbs_mul]; exact (Nat.mul_le_mul hc3 hc3).trans_eq (by ring)
      have hd2 : (d * d).natAbs ≤ 9 * (P * P) := by
        rw [Int.natAbs_mul]; exact (Nat.mul_le_mul hd3 hd3).trans_eq (by ring)
      have h1a := Int.natAbs_add_le (a * a + b * b + c * c) (d * d)
      have h2a := Int.natAbs_add_le (a * a + b * b) (c * c)
      have h3a := Int.natAbs_add_le (a * a) (b * b)
      have h1b := Int.natAbs_sub_le (a * a + b * b - c * c) (d * d)
      have h2b := Int.natAbs_sub_le (a * a + b * b) (c * c)
      have h1c := Int.natAbs_sub_le (a * a - b * b + c * c) (d * d)
      have h2c := Int.natAbs_add_le (a * a - b * b) (c * c)
      have h3c := Int.natAbs_sub_le (a * a) (b * b)
      exact ⟨by omega, by omega, by omega⟩
    have h2bc : ∀ x1 y1 x2 y2 : ℤ, x1.natAbs ≤ 3 * P → y1.natAbs ≤ 3 * P → x2.natAbs ≤ 3 * P → y2.natAbs ≤ 3 * P →
        (2 * (x1 * y1 + x2 * y2)).natAbs ≤ 36 * (P * P) ∧ (2 * (x1 * y1 - x2 * y2)).natAbs ≤ 36 * (P * P) := by
      intro x1 y1 x2 y2 hx1 hy1 hx2 hy2
      have hadd := Int.natAbs_add_le (x1 * y1) (x2 * y2)
      have hsub := Int.natAbs_sub_le (x1 * y1) (x2 * y2)
      simp only [Int.natAbs_mul] at hadd hsub
      have hm1 := (Nat.mul_le_mul hx1 hy1).trans_eq (by ring : 3 * P * (3 * P) = 9 * (P * P))
      have hm2 := (Nat.mul_le_mul hx2 hy2).trans_eq (by ring : 3 * P * (3 * P) = 9 * (P * P))
      have hmul1 : (2 * (x1 * y1 + x2 * y2)).natAbs = 2 * (x1 * y1 + x2 * y2).natAbs := by rw [Int.natAbs_mul]; rfl
      have hmul2 : (2 * (x1 * y1 - x2 * y2)).natAbs = 2 * (x1 * y1 - x2 * y2).natAbs := by rw [Int.natAbs_mul]; rfl
      exact ⟨by omega, by omega⟩
    obtain ⟨D2, hD2_def⟩ : ∃ x : ℤ, x = a * a + b * b + c * c + d * d := ⟨_, rfl⟩
    obtain ⟨u1, hu1_def⟩ : ∃ x : ℤ, x = a * a + b * b - c * c - d * d := ⟨_, rfl⟩
    obtain ⟨u2, hu2_def⟩ : ∃ x : ℤ, x = 2 * (b * c + a * d) := ⟨_, rfl⟩
    obtain ⟨u3, hu3_def⟩ : ∃ x : ℤ, x = 2 * (b * d - a * c) := ⟨_, rfl⟩
    obtain ⟨v1, hv1_def⟩ : ∃ x : ℤ, x = 2 * (b * c - a * d) := ⟨_, rfl⟩
    obtain ⟨v2, hv2_def⟩ : ∃ x : ℤ, x = a * a - b * b + c * c - d * d := ⟨_, rfl⟩
    obtain ⟨v3, hv3_def⟩ : ∃ x : ℤ, x = 2 * (c * d + a * b) := ⟨_, rfl⟩
    rw [← hD2_def, ← hu1_def, ← hu2_def, ← hu3_def, ← hv1_def, ← hv2_def, ← hv3_def]
    have hD2 : D2.natAbs ≤ 36 * (P * P) := hD2_def ▸ h4sum.1
    have hu1 : u1.natAbs ≤ 36 * (P * P) := hu1_def ▸ h4sum.2.1
    have hv2 : v2.natAbs ≤ 36 * (P * P) := hv2_def ▸ h4sum.2.2
    have hu2 : u2.natAbs ≤ 36 * (P * P) := hu2_def ▸ (h2bc b c a d hb hc3 ha hd3).1
    have hu3 : u3.natAbs ≤ 36 * (P * P) := hu3_def ▸ (h2bc b d a c hb hd3 ha hc3).2
    have hv1 : v1.natAbs ≤ 36 * (P * P) := hv1_def ▸ (h2bc b c a d hb hc3 ha hd3).2
    have hv3 : v3.natAbs ≤ 36 * (P * P) := hv3_def ▸ (h2bc c d a b hc3 hd3 ha hb).1
    obtain ⟨bs, hbs_def⟩ : ∃ x : ℕ, x = 2 * P := ⟨_, rfl⟩
    obtain ⟨as, has_def⟩ : ∃ x : ℕ, x = Nat.sqrt (2 * R * P) := ⟨_, rfl⟩
    obtain ⟨B1, hB1_def⟩ : ∃ x : ℕ, x = if as < bs then Nat.sqrt (bs * bs - as * as) else 0 := ⟨_, rfl⟩
    rw [← hbs_def, ← has_def, ← hB1_def]
    have has : as ≤ 2 * P := by
      by_contra hlt
      have h1 : 2 * P + 1 ≤ as := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : as * as ≤ 2 * R * P := has_def ▸ Nat.sqrt_le _
      have h4 : 2 * R * P ≤ 4 * (P * P) := by
        have h' := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right P hR_le)
        rw [show 2 * (R * P) = 2 * R * P by ring, show 2 * (2 * P * P) = 4 * (P * P) by ring] at h'
        exact h'
      have hr : (2 * P + 1) * (2 * P + 1) = 4 * (P * P) + 4 * P + 1 := by ring
      omega
    have hB1 : B1 ≤ 2 * P := by
      rw [hB1_def]; split_ifs with hlt
      · by_contra hb_gt
        have h1 : 2 * P + 1 ≤ Nat.sqrt (bs * bs - as * as) := by omega
        have h2 := Nat.mul_le_mul h1 h1
        have h3 := Nat.sqrt_le (bs * bs - as * as)
        have h4 : bs * bs - as * as ≤ 4 * (P * P) :=
          (Nat.sub_le (bs * bs) (as * as)).trans_eq (by rw [hbs_def]; ring)
        have hr : (2 * P + 1) * (2 * P + 1) = 4 * (P * P) + 4 * P + 1 := by ring
        omega
      · exact Nat.zero_le _
    obtain ⟨p, hp_def⟩ : ∃ x : ℤ, x = (as : ℤ) := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ x : ℤ, x = ((bs + B1 : ℕ) : ℤ) := ⟨_, rfl⟩
    obtain ⟨nc, hnc_def⟩ : ∃ x : ℤ, x = q * q - p * p := ⟨_, rfl⟩
    obtain ⟨ns, hns_def⟩ : ∃ x : ℤ, x = 2 * p * q := ⟨_, rfl⟩
    obtain ⟨D1, hD1_def⟩ : ∃ x : ℤ, x = p * p + q * q := ⟨_, rfl⟩
    rw [← hp_def, ← hq_def, ← hnc_def, ← hns_def, ← hD1_def]
    have hp : p.natAbs ≤ 2 * P := by rw [hp_def, Int.natAbs_natCast]; exact has
    have hq : q.natAbs ≤ 4 * P := by rw [hq_def, Int.natAbs_natCast, hbs_def]; omega
    have hp2 := (Nat.mul_le_mul hp hp).trans_eq (by ring : 2 * P * (2 * P) = 4 * (P * P))
    have hq2 := (Nat.mul_le_mul hq hq).trans_eq (by ring : 4 * P * (4 * P) = 16 * (P * P))
    have hpq := (Nat.mul_le_mul hp hq).trans_eq (by ring : 2 * P * (4 * P) = 8 * (P * P))
    have hnc : nc.natAbs ≤ 20 * (P * P) := by
      have h1 := Int.natAbs_sub_le (q * q) (p * p)
      simp only [Int.natAbs_mul] at h1
      rw [hnc_def]; omega
    have hns : ns.natAbs ≤ 20 * (P * P) := by
      have h1 : ns.natAbs = 2 * (p.natAbs * q.natAbs) := by
        rw [hns_def, Int.natAbs_mul, Int.natAbs_mul, mul_assoc]; rfl
      omega
    have hD1 : D1.natAbs ≤ 20 * (P * P) := by
      have h1 := Int.natAbs_add_le (p * p) (q * q)
      simp only [Int.natAbs_mul] at h1
      rw [hD1_def]; omega
    have hP4 : P * P * (P * P) = 2 ^ (4 * M) := by rw [hP]; ring
    have hprod_le : ∀ x y : ℤ, x.natAbs ≤ 20 * (P * P) → y.natAbs ≤ 36 * (P * P) →
        (x * y).natAbs.bits.length ≤ 4 * M + 12 := by
      intro x y hx hy
      apply h_le_pow
      rw [Int.natAbs_mul]
      have h1 := (Nat.mul_le_mul hx hy).trans_eq (by ring : (20 * (P * P)) * (36 * (P * P)) = 720 * (P * P * (P * P)))
      have h2 : 720 * (P * P * (P * P)) ≤ 2048 * 2 ^ (4 * M) := by
        rw [hP4]; exact Nat.mul_le_mul_right _ (by decide)
      have h3 : 2048 * 2 ^ (4 * M) = 2 ^ (4 * M + 11) := by
        rw [pow_add, mul_comm]; rfl
      exact h1.trans (h2.trans_eq h3)
    have hden_le : (D1 * D2).natAbs.bits.length ≤ 4 * M + 12 := hprod_le D1 D2 hD1 hD2
    simp only [quatZBitsOk, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨decide_eq_true (hprod_le nc D2 hnc hD2), decide_eq_true (hprod_le ns u1 hns hu1)⟩,
        decide_eq_true (hprod_le ns u2 hns hu2)⟩, decide_eq_true (hprod_le ns u3 hns hu3)⟩,
        decide_eq_true hden_le⟩,
      ⟨⟨⟨⟨decide_eq_true (hprod_le nc D2 hnc hD2), decide_eq_true (hprod_le ns v1 hns hv1)⟩,
        decide_eq_true (hprod_le ns v2 hns hv2)⟩, decide_eq_true (hprod_le ns v3 hns hv3)⟩,
        decide_eq_true hden_le⟩⟩



lemma gcCoreP_eq (P : ℕ) (iq1 iq2 iq3 : ℤ) :
    gcCoreP (P, (iq1, (iq2, iq3))) = gcCore P iq1 iq2 iq3 := by
  dsimp only [gcCoreP, gcCore]
  split_ifs with h
  · rfl
  · dsimp only [gcCoreLargeP, gcCoreLarge]
    simp only [sqrtNat_eq]

end GL2QFT_SK_GC_Helper

theorem solution :
    let qnorm : (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) → ℝ := fun q =>
      ((q.1.1.1 : ℝ) / q.2) ^ 2 + ((q.1.1.2 : ℝ) / q.2) ^ 2 +
      ((q.1.2.1 : ℝ) / q.2) ^ 2 + ((q.1.2.2 : ℝ) / q.2) ^ 2
    let qmat : (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
      !![(((q.1.1.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.2.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I,
         -(((q.1.2.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.1.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I;
         (((q.1.2.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.1.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I,
         (((q.1.1.1 : ℝ) / q.2 : ℝ) : ℂ) + (((q.1.2.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I]
    ∃ f : ℕ × (ℤ × (ℤ × ℤ)) →
        (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ),
      OAI.MetricKMedian.Binary.Automatic.Poly f ∧
      (∀ (P : ℕ) (iq1 iq2 iq3 : ℤ), 0 < P →
        0 < (f (P, (iq1, (iq2, iq3)))).1.2 ∧ 0 < (f (P, (iq1, (iq2, iq3)))).2.2 ∧
        qnorm (f (P, (iq1, (iq2, iq3)))).1 = 1 ∧ qnorm (f (P, (iq1, (iq2, iq3)))).2 = 1) ∧
      (∀ (P M : ℕ) (iq1 iq2 iq3 : ℤ), P = 2 ^ M →
        iq1.natAbs ≤ P ∧ iq2.natAbs ≤ P ∧ iq3.natAbs ≤ P →
        let res := f (P, (iq1, (iq2, iq3)))
        (res.1.1.1.1.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.1.1.1.2.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.1.1.2.1.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.1.1.2.2.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.1.2.bits.length ≤ 4 * M + 12) ∧
        (res.2.1.1.1.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.2.1.1.2.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.2.1.2.1.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.2.1.2.2.natAbs.bits.length ≤ 4 * M + 12 ∧
         res.2.2.bits.length ≤ 4 * M + 12)) ∧
      (∀ (M : ℕ) (ε : ℝ) (Δ : SU 2), 14 ≤ M → 0 < ε → ε ≤ 1 / 100 →
        (1 / 2 : ℝ) ^ M ≤ 1 / 10000 * ε ^ 4 → opDist 1 Δ < ε →
        let P : ℕ := 2 ^ M
        let iq1 : ℤ := Int.floor ((P : ℝ) * (-(Δ.1 0 1).im))
        let iq2 : ℤ := Int.floor ((P : ℝ) * (-(Δ.1 0 1).re))
        let iq3 : ℤ := Int.floor ((P : ℝ) * (-(Δ.1 0 0).im))
        let res := f (P, (iq1, (iq2, iq3)))
        ∃ (V W : SU 2), V.1 = qmat res.1 ∧ W.1 = qmat res.2 ∧
          opDist (V * W * V⁻¹ * W⁻¹) Δ < 200 * ε ^ ((3 : ℝ) / 2) ∧
          opDist 1 V < 10 * Real.sqrt ε ∧ opDist 1 W < 10 * Real.sqrt ε) := by
  classical
  dsimp only
  refine ⟨GL2QFT_SK_GC_Helper.gcCoreP, GL2QFT_SK_GC_Helper.gcCoreP_poly, ?_, ?_, ?_⟩
  · intro P iq1 iq2 iq3 hP
    rw [GL2QFT_SK_GC_Helper.gcCoreP_eq]
    exact ⟨(GL2QFT_SK_GC_Helper.gcCore_denom_pos hP iq1 iq2 iq3).1,
           (GL2QFT_SK_GC_Helper.gcCore_denom_pos hP iq1 iq2 iq3).2,
           (GL2QFT_SK_GC_Helper.gcCore_normSq hP iq1 iq2 iq3).1,
           (GL2QFT_SK_GC_Helper.gcCore_normSq hP iq1 iq2 iq3).2⟩
  · intro P M iq1 iq2 iq3 hP hiq
    rw [GL2QFT_SK_GC_Helper.gcCoreP_eq]
    have hbits := GL2QFT_SK_GC_Helper.gcCore_bits_bound P M hP iq1 iq2 iq3 hiq
    simp only [GL2QFT_SK_GC_Helper.quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq] at hbits
    exact ⟨⟨hbits.1.1.1.1.1, hbits.1.1.1.1.2, hbits.1.1.1.2, hbits.1.1.2, hbits.1.2⟩,
           ⟨hbits.2.1.1.1.1, hbits.2.1.1.1.2, hbits.2.1.1.2, hbits.2.1.2, hbits.2.2⟩⟩
  · intro M ε Δ hM_ge14 hε_pos hε_le hpowM hΔ
    obtain ⟨P, hP_def⟩ : ∃ P : ℕ, P = 2 ^ M := ⟨_, rfl⟩
    have hP_ge : 16384 ≤ P := by
      calc 16384 = 2 ^ 14 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM_ge14
        _ = P := hP_def.symm
    have hP_pos : 0 < P := by omega
    have hPR_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
    have hPR_ge : (16384 : ℝ) ≤ P := by exact_mod_cast hP_ge
    have hinvP : 1 / (P : ℝ) ≤ 1 / 10000 * ε ^ 4 := by
      have h1 : (1 : ℝ) / (P : ℝ) = (1 / 2 : ℝ) ^ M := by
        rw [hP_def]
        calc (1 : ℝ) / ((2 ^ M : ℕ) : ℝ) = 1 / (2 : ℝ) ^ M := by push_cast; rfl
          _ = (1 / 2 : ℝ) ^ M := (one_div_pow (2 : ℝ) M).symm
      exact h1 ▸ hpowM
    have hinvSqrtP : 1 / Real.sqrt P ≤ 1 / 100 * ε ^ 2 := by
      have hsq : (1 / Real.sqrt P) ^ 2 ≤ (1 / 100 * ε ^ 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hPR_pos.le, mul_pow]
        linarith only [hinvP]
      exact (sq_le_sq₀ (div_nonneg zero_le_one (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) (sq_nonneg _))).mp hsq
    obtain ⟨q, hq_def⟩ : ∃ q, q = GL2QFT_SK_GC_Helper.suToQuat Δ := ⟨_, rfl⟩
    have hqnorm : GL2QFT_SK_GC_Helper.quatNormSq q = 1 :=
      hq_def ▸ GL2QFT_SK_GC_Helper.suToQuat_normSq Δ
    have hΔ_eq : opDist 1 Δ = Real.sqrt (GL2QFT_SK_GC_Helper.quatNormSq (GL2QFT_SK_GC_Helper.quatSub ⟨1, 0, 0, 0⟩ q)) := by
      have h1 : (1 : SU 2) = GL2QFT_SK_GC_Helper.quatSU ⟨1, 0, 0, 0⟩ (by simp [GL2QFT_SK_GC_Helper.quatNormSq]) :=
        GL2QFT_SK_GC_Helper.quatSU_one.symm
      have h2 : Δ = GL2QFT_SK_GC_Helper.quatSU q hqnorm := by
        ext r c; exact hq_def ▸ (congrFun (congrFun (GL2QFT_SK_GC_Helper.suToQuat_mat Δ) r) c).symm
      rw [h1, h2]
      exact GL2QFT_SK_GC_Helper.opDist_quatSU _ _ _ _
    have h1q0 : GL2QFT_SK_GC_Helper.quatNormSq (GL2QFT_SK_GC_Helper.quatSub ⟨1, 0, 0, 0⟩ q) = 2 * (1 - q.w) := by
      simp only [GL2QFT_SK_GC_Helper.quatNormSq, GL2QFT_SK_GC_Helper.quatSub] at hqnorm ⊢
      linarith only [hqnorm]
    have h2q0_lt : 2 * (1 - q.w) < ε ^ 2 := by
      have hlt := hΔ_eq ▸ hΔ
      have hsq := sq_lt_sq₀ (Real.sqrt_nonneg _) hε_pos.le |>.mpr hlt
      rw [Real.sq_sqrt (GL2QFT_SK_GC_Helper.quatNormSq_nonneg _), h1q0] at hsq
      exact hsq
    have hq0_ge : 99 / 100 ≤ q.w := by nlinarith only [h2q0_lt, hε_le, hε_pos]
    have hq0_le : q.w ≤ 1 := by
      have : q.w ^ 2 ≤ 1 := by
        unfold GL2QFT_SK_GC_Helper.quatNormSq at hqnorm
        nlinarith only [hqnorm, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
      nlinarith only [this]
    obtain ⟨r2, hr2_def⟩ : ∃ r2, r2 = q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := ⟨_, rfl⟩
    obtain ⟨r, hr_def⟩ : ∃ r, r = Real.sqrt r2 := ⟨_, rfl⟩
    have hr2_eq : r2 = (1 - q.w) * (1 + q.w) := by
      unfold GL2QFT_SK_GC_Helper.quatNormSq at hqnorm; rw [hr2_def]; linarith only [hqnorm]
    have hr_nonneg : 0 ≤ r := hr_def ▸ Real.sqrt_nonneg _
    have hr_lt_eps : r < ε := by
      have hr2_lt : r2 < ε ^ 2 := by rw [hr2_eq]; nlinarith only [h2q0_lt, hq0_le]
      rw [hr_def]; exact Real.sqrt_lt' hε_pos |>.mpr hr2_lt
    obtain ⟨iq1, hiq1_def⟩ : ∃ iq1, iq1 = Int.floor ((P : ℝ) * q.x) := ⟨_, rfl⟩
    obtain ⟨iq2, hiq2_def⟩ : ∃ iq2, iq2 = Int.floor ((P : ℝ) * q.y) := ⟨_, rfl⟩
    obtain ⟨iq3, hiq3_def⟩ : ∃ iq3, iq3 = Int.floor ((P : ℝ) * q.z) := ⟨_, rfl⟩
    have hd_err : Real.sqrt (((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2) ≤
        2 / P := by
      have h1P_nn : 0 ≤ 1 / (P : ℝ) := one_div_nonneg.mpr hPR_pos.le
      have hsq_le : ∀ z : ℝ, |z| ≤ 1 / P → z ^ 2 ≤ (1 / P) ^ 2 := fun z hz => by
        rw [← sq_abs z]
        exact (sq_le_sq₀ (abs_nonneg _) h1P_nn).mpr hz
      have s1 := hsq_le _ (hiq1_def ▸ GL2QFT_SK_GC_Helper.floor_coord_err hPR_pos q.x)
      have s2 := hsq_le _ (hiq2_def ▸ GL2QFT_SK_GC_Helper.floor_coord_err hPR_pos q.y)
      have s3 := hsq_le _ (hiq3_def ▸ GL2QFT_SK_GC_Helper.floor_coord_err hPR_pos q.z)
      apply Real.sqrt_le_iff.mpr
      refine ⟨div_nonneg (by norm_num) hPR_pos.le, ?_⟩
      have hsum : ((iq1 : ℝ) / P - q.x) ^ 2 + ((iq2 : ℝ) / P - q.y) ^ 2 + ((iq3 : ℝ) / P - q.z) ^ 2 ≤
          3 * (1 / (P : ℝ)) ^ 2 :=
        (add_le_add (add_le_add s1 s2) s3).trans_eq (by ring)
      have h4 : 3 * (1 / (P : ℝ)) ^ 2 ≤ (2 / (P : ℝ)) ^ 2 :=
        (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4) (sq_nonneg _)).trans_eq (by ring)
      exact hsum.trans h4
    obtain ⟨N, hN_def⟩ : ∃ N, N = (iq1 * iq1 + iq2 * iq2 + iq3 * iq3).natAbs := ⟨_, rfl⟩
    have hNR : (N : ℝ) = (iq1 : ℝ) ^ 2 + iq2 ^ 2 + iq3 ^ 2 := by
      have hnn : 0 ≤ iq1 * iq1 + iq2 * iq2 + iq3 * iq3 := by
        nlinarith only [sq_nonneg iq1, sq_nonneg iq2, sq_nonneg iq3]
      have hnat : (N : ℤ) = iq1 * iq1 + iq2 * iq2 + iq3 * iq3 := hN_def ▸ Int.natAbs_of_nonneg hnn
      have hR : (N : ℝ) = ((iq1 * iq1 + iq2 * iq2 + iq3 * iq3 : ℤ) : ℝ) := by exact_mod_cast hnat
      rw [hR]; push_cast; ring
    have hiq1_eq : Int.floor ((P : ℝ) * -(Δ.1 0 1).im) = iq1 := by
      rw [hiq1_def, hq_def]; rfl
    have hiq2_eq : Int.floor ((P : ℝ) * -(Δ.1 0 1).re) = iq2 := by
      rw [hiq2_def, hq_def]; rfl
    have hiq3_eq : Int.floor ((P : ℝ) * -(Δ.1 0 0).im) = iq3 := by
      rw [hiq3_def, hq_def]; rfl
    rw [GL2QFT_SK_GC_Helper.gcCoreP_eq]
    simp_rw [← hP_def]
    rw [hiq1_eq, hiq2_eq, hiq3_eq]
    have hnorm := GL2QFT_SK_GC_Helper.gcCore_normSq hP_pos iq1 iq2 iq3
    refine ⟨GL2QFT_SK_GC_Helper.quatSU (GL2QFT_SK_GC_Helper.quatZVal (GL2QFT_SK_GC_Helper.gcCore P iq1 iq2 iq3).1) hnorm.1,
            GL2QFT_SK_GC_Helper.quatSU (GL2QFT_SK_GC_Helper.quatZVal (GL2QFT_SK_GC_Helper.gcCore P iq1 iq2 iq3).2) hnorm.2,
            rfl, rfl, ?_⟩
    by_cases hsmall : N ≤ 16 * P
    · obtain ⟨hgc1, hgc2⟩ := GL2QFT_SK_GC_Helper.gc_small_eq hP_pos (hN_def ▸ hsmall)
      rw [hgc1, hgc2, inv_one, mul_one, mul_one, mul_one, GL2QFT_SK_GC_Helper.opDist_self]
      exact ⟨GL2QFT_SK_GC_Helper.gc_spec_small P N ε r iq1 iq2 iq3 Δ q hPR_pos hε_pos hε_le hinvP hinvSqrtP
        hqnorm hq0_ge hq0_le hΔ_eq h1q0 hr_nonneg (by rw [hr_def, hr2_def]) hNR hd_err hsmall,
        mul_pos (by norm_num) (Real.sqrt_pos.mpr hε_pos), mul_pos (by norm_num) (Real.sqrt_pos.mpr hε_pos)⟩
    · exact GL2QFT_SK_GC_Helper.gc_spec_large P N ε r iq1 iq2 iq3 Δ q hP_pos hPR_pos hPR_ge
        hε_pos hε_le hinvP hinvSqrtP hq_def hqnorm hq0_le h2q0_lt
        hr_nonneg hr_lt_eps (by rw [hr_def, hr2_def]) hN_def hNR hd_err hsmall
