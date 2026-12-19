-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P52.figure5_four_measurements
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T13:44:27.527513+00:00
-- url     : https://prove2.me/submissions/1455bdff-7486-46d9-b569-747830e63419

import Definitions.hex_2a.hex_1d.Def_QAlgorithms_Papers_Independent_Intakenext100_P52
noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P52

open QAlgorithms.Papers.Independent.Information100.P21 (Vec)

open QAlgorithms.Papers.Independent.Gap20.P01 (applyRect)

namespace Wire
open Matrix
set_option maxHeartbeats 1600000
def step (t : ℝ) (s : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => (Real.sqrt 2 : ℂ)⁻¹ * czPhase x y * conj (equatorial t s x)

theorem recBranch (m : ℕ) (t : Fin (m+1) → ℝ) (s : Fin (m+1) → Bool) (ψ : Vec Bool) :
    lineBranch (m+1) t s ψ =
      lineBranch m (fun i => t i.succ) (fun i => s i.succ) (act (step (t 0) (s 0)) ψ) := by
  ext b
  unfold lineBranch
  dsimp only
  rw [← (Fin.consEquiv (fun _ : Fin (m+1+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hlast : (⟨m+1,Nat.lt_succ_self _⟩ : Fin (m+1+1)) = (⟨m,Nat.lt_succ_self _⟩ : Fin (m+1)).succ := rfl
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_succ, hlast, Fin.castSucc_zero, act, Matrix.mulVec, dotProduct, step, Matrix.of_apply]
  simp only [← Finset.ite_sum_zero, Finset.sum_mul]
  split <;> try rfl
  exact Finset.sum_congr rfl fun i _ => by ring

theorem zeroBranch (t : Fin 0 → ℝ) (s : Fin 0 → Bool) (ψ : Vec Bool) : lineBranch 0 t s ψ = ψ := by
  ext b
  unfold lineBranch
  dsimp only
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Bool)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, show (⟨0,Nat.lt_succ_self 0⟩:Fin 1) = 0 by rfl]

def r : ℂ := (Real.sqrt 2 : ℂ)⁻¹
theorem rr : r*r = 1/2 := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [r,← mul_inv,← sq,hs,one_div]
@[simp] theorem cr : conj r = r := by simp [r]
local notation "H" => QAlgorithms.hadamard
def E (t : ℝ) := Complex.exp (Complex.I * t)
theorem base (s : Bool) (t : ℝ) :
    step (-2*t) s = (r * E t) • (pauliByproduct s false * (H * rz t)) := by
  have h : conj (Complex.exp (Complex.I * ↑(-2*t))) = E t * E t := by
    rw [← Complex.exp_conj, map_mul,Complex.conj_I,Complex.conj_ofReal,E,← Complex.exp_add]
    push_cast
    congr 1
    ring
  have g : Complex.exp (-Complex.I * t) = (E t)⁻¹ := by rw [neg_mul,Complex.exp_neg]; rfl
  have ne : E t ≠ 0 := Complex.exp_ne_zero _
  ext i j
  cases s <;> cases i <;> cases j <;>
    simp [step,czPhase,equatorial,pauliByproduct,Matrix.mul_apply,pauliX,rz,QAlgorithms.hadamard,
      -Complex.ofReal_mul,-neg_mul,h,g,← show E t = Complex.exp (Complex.I * t) from rfl,r] <;>
    field_simp

theorem rot (x z : Bool) (t : ℝ) :
    rz (t * angleSign x) * pauliByproduct x z = pauliByproduct x z * rz t := by
  ext i j
  cases x <;> cases z <;> cases i <;> cases j <;>
    simp [rz,angleSign,pauliByproduct,Matrix.mul_apply,pauliX,pauliZ]

theorem swap (s x z : Bool) :
    pauliByproduct s false * H * pauliByproduct x z =
      czPhase x z • (pauliByproduct (xor z s) x * H) := by
  ext i j
  cases s <;> cases x <;> cases z <;> cases i <;> cases j <;>
    simp [czPhase,pauliByproduct,Matrix.mul_apply,pauliX,pauliZ,QAlgorithms.hadamard]

def c (t : ℝ) (x z : Bool) := r * E (t * angleSign x) * czPhase x z

theorem move (s x z : Bool) (t : ℝ) :
    step (-2*t*angleSign x) s * pauliByproduct x z =
      c t x z • (pauliByproduct (xor z s) x * (H * rz t)) := by
  rw [mul_assoc,base, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, rot,
    ← Matrix.mul_assoc H, ← Matrix.mul_assoc, ← Matrix.mul_assoc, swap,
    Matrix.smul_mul, Matrix.mul_assoc, smul_smul,c]

theorem conjugate (t : ℝ) : H * rz t * H = rx t := by
  have he : Complex.exp (Complex.I * t) = Real.cos t + Real.sin t * Complex.I := by
    rw [mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  have hn : Complex.exp (-Complex.I * t) = Real.cos t - Real.sin t * Complex.I := by
    rw [neg_mul,← mul_neg,mul_comm,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  have ht := rr
  unfold r at ht
  ext i j
  cases i <;> cases j <;>
    simp [rx,rz,Matrix.mul_apply,pauliX,QAlgorithms.hadamard,-neg_mul,he,hn] <;> ring_nf <;> rw [sq,ht] <;> ring

theorem first (s : Bool) : step 0 s = r • (pauliByproduct s false * H) := by
  have hz : rz 0 = 1 := by ext i j; simp [rz,Matrix.diagonal_apply,Matrix.one_apply]
  simpa [hz,E] using base s 0

theorem nextGate (a : ℂ) (V : Matrix Bool Bool ℂ) (s x z : Bool) (t : ℝ) :
    step (-2*t*angleSign x) s * (a • (pauliByproduct x z * V)) =
    (a * c t x z) • (pauliByproduct (xor z s) x * (H * rz t * V)) := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc,move,Matrix.smul_mul,Matrix.mul_assoc
    (pauliByproduct _ _),smul_smul]

def amp (x y z : ℝ) (s : Fin 4 → Bool) :=
  r * c x (s 0) false * c y (s 1) (s 0) * c z (xor (s 0) (s 2)) (s 1)

theorem circuit (x y z : ℝ) (s : Fin 4 → Bool) :
    step (-2*z*angleSign (xor (s 0) (s 2))) (s 3) *
    (step (-2*y*angleSign (s 1)) (s 2) *
    (step (-2*x*angleSign (s 0)) (s 1) * step 0 (s 0))) =
    amp x y z s • (pauliByproduct (xor (s 1) (s 3)) (xor (s 0) (s 2)) *
      (rx z * rz y * rx x)) := by
  rw [first,nextGate,Bool.false_xor,conjugate,nextGate,nextGate,
    Matrix.mul_assoc H (rz y),← Matrix.mul_assoc _ H,conjugate, Matrix.mul_assoc (rx z)]
  rfl

theorem comp (A B : Matrix Bool Bool ℂ) (v : Vec Bool) :
    act A (act B v) = act (A * B) v := by
  unfold act
  simp only [Matrix.mulVec_mulVec]

theorem result (x y z : ℝ) (s : Fin 4 → Bool) (ψ : Vec Bool) :
    lineBranch 4 (figure5Angles x y z s) s ψ =
    amp x y z s • act (pauliByproduct (xor (s 1) (s 3)) (xor (s 0) (s 2)) *
      (rx z * rz y * rx x)) ψ := by
  rw [recBranch 3,recBranch 2,recBranch 1,recBranch 0,zeroBranch,comp,comp,comp]
  simp only [Matrix.mul_assoc]
  refine (congrArg (fun a => act a ψ) (circuit x y z s)).trans ?_
  ext i
  simp [act,Matrix.mul_assoc,Matrix.smul_mulVec]
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] [DecidableEq I] in
theorem tr (x : Vec I) :
    (pureDensity x).trace = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change x i * conj (x i) = ((‖x i‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [Nonempty I] [DecidableEq I] in
theorem den (A : Matrix I I ℂ) (x : Vec I) :
    A * pureDensity x * Aᴴ = pureDensity (act A x) := by
  change A * vecMulVec x.ofLp (star x.ofLp) * Aᴴ = _
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star]
  rfl

omit [Nonempty I] in
theorem iso (A : Matrix I I ℂ) (h : Aᴴ * A = 1) (x : Vec I) : ‖act A x‖^2 = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [← tr, ← tr, ← den, trace_mul_cycle, h, Matrix.one_mul]

theorem un (a b : Bool) (x y z : ℝ) :
    (pauliByproduct a b * (rx z * rz y * rx x))ᴴ *
    (pauliByproduct a b * (rx z * rz y * rx x)) = 1 := by
  have h (m n : Bool) : (pauliByproduct m n)ᴴ * pauliByproduct m n = 1 := by
    ext i j
    cases m <;> cases n <;> cases i <;> cases j <;>
      simp [pauliByproduct,pauliX,pauliZ,Matrix.mul_apply, Matrix.one_apply]
  have hh : QAlgorithms.hadamardᴴ * QAlgorithms.hadamard = 1 := by
    have ht := rr
    unfold r at ht
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply,QAlgorithms.hadamard,
        ← starRingEnd_apply] <;>
      linear_combination 2 * ht
  have prod (U V : Matrix Bool Bool ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
      (U * V)ᴴ * (U * V) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hv]
  have hz (t : ℝ) : (rz t)ᴴ * rz t = 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [rz,Matrix.mul_apply,← starRingEnd_apply,← Complex.exp_conj,Complex.conj_I,
        ← Complex.exp_add]
  have hx (t : ℝ) : (rx t)ᴴ * rx t = 1 := by
    rw [← conjugate]
    exact prod _ _ (prod _ _ hh (hz t)) hh
  exact prod _ _ (h a b) (prod _ _ (prod _ _ (hx z) (hz y)) (hx x))

theorem weight (x y z : ℝ) (s : Fin 4 → Bool) : ‖amp x y z s‖ ^ 2 = (1/16:ℝ) := by
  have hc (t : ℝ) (a b : Bool) : ‖c t a b‖ = ‖r‖ := by
    cases a <;> cases b <;> simp [c,E,czPhase,norm_mul,Complex.norm_exp,Complex.mul_re]
  have hr : ‖r‖^2 = (1/2 : ℝ) := by rw [sq,← norm_mul,rr]; norm_num
  rw [amp,norm_mul,norm_mul,norm_mul,hc,hc,hc,mul_pow,mul_pow,mul_pow,hr]
  norm_num

end Wire

theorem solution (xi eta zeta : ℝ) (psi : Vec Bool)
    (hpsi : IsState psi) (s : Fin 4 → Bool) :
    let b := lineBranch 4 (figure5Angles xi eta zeta s) s psi
    let target := act (pauliByproduct (xor (s 1) (s 3)) (xor (s 0) (s 2)) *
      (rx zeta * rz eta * rx xi)) psi
    pureDensity b = (1 / 16 : ℝ) • pureDensity target ∧ ‖b‖ ^ 2 = (1 / 16 : ℝ) := by
  dsimp only
  rw [Wire.result, norm_smul, mul_pow, Wire.weight, Wire.iso _ (Wire.un _ _ _ _ _),
    show ‖psi‖ = 1 from hpsi,one_pow,mul_one]
  refine ⟨?_,rfl⟩
  rw [← Wire.weight xi eta zeta s]
  generalize Wire.amp xi eta zeta s = a
  generalize act _ psi = v
  ext i j
  change (a * v i) * conj (a * v j) = (‖a‖^2 : ℝ) • (v i * conj (v j))
  rw [map_mul,Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

end
