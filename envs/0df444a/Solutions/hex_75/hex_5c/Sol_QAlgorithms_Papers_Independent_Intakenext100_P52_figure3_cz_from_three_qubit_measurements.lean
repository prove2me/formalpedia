-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P52.figure3_cz_from_three_qubit_measurements
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T13:42:49.818806+00:00
-- url     : https://prove2.me/submissions/5253be45-6fb7-4059-99f0-960e57fcb887

import Definitions.hex_2a.hex_1d.Def_QAlgorithms_Papers_Independent_Intakenext100_P52
noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P52

open QAlgorithms.Papers.Independent.Information100.P21 (Vec)

open QAlgorithms.Papers.Independent.Gap20.P01 (applyRect)

namespace Cluster
open Matrix
set_option maxHeartbeats 1200000
abbrev B := Fin 4 × Bool
abbrev Q := Bool × Bool
def sgn (b : Bool) : ℂ := if b then -1 else 1
def r : ℂ := (Real.sqrt 2 : ℂ)⁻¹
theorem rr : r*r = 1/2 := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [r,← mul_inv,← sq,hs,one_div]
@[simp] theorem cr : conj r = r := by simp [r]
@[simp] theorem cs (b : Bool) : conj (sgn b) = sgn b := by cases b <;> simp [sgn]
theorem mulsgn (a b : Bool) : sgn a * sgn b = sgn (xor a b) := by
  cases a <;> cases b <;> norm_num [sgn]

def u (a : Fin 4) := xor (ghzSeed a 0) (ghzSeed a 1)
def v (a : Fin 4) := xor (ghzSeed a 0) (ghzSeed a 2)
def bits (a : Fin 4) (x : Bool) : Qubits 3 := ![x,xor x (u a),xor x (v a)]
def neg (a : B) (x : Bool) := a.2 && xor x (ghzSeed a.1 0)

theorem bell (a : B) (z : Qubits 3) :
    threeQubitBellKet a.1 a.2 z =
    if z = bits a.1 (z 0) then sgn (neg a (z 0)) * r else 0 := by
  have h : ∀ i : Fin 4, ∀ w : Qubits 3,
      bits i (w 0) = if w 0 = ghzSeed i 0 then ghzSeed i else (fun j => !(ghzSeed i j)) := by
    intro i w
    generalize w 0 = x
    fin_cases i <;> cases x <;> decide
  rw [h]
  unfold threeQubitBellKet
  dsimp only
  by_cases he : z 0 = ghzSeed a.1 0
  · have hn : z ≠ (fun j => !(ghzSeed a.1 j)) := by
      intro hz
      have hh := congrFun hz 0
      simp [he] at hh
    simp [hn,he,neg,sgn,r]
  · have hn : z ≠ ghzSeed a.1 := fun hz => he (congrFun hz 0)
    have hx : xor (z 0) (ghzSeed a.1 0) = true := by revert he; generalize z 0 = x; generalize ghzSeed a.1 0 = y; decide +revert
    simp [hn,he,neg,sgn,r,hx]

theorem integrate (a : B) (f : Qubits 3 → ℂ) :
    ∑ z, conj (threeQubitBellKet a.1 a.2 z) * f z =
      ∑ x, sgn (neg a x) * r * f (bits a.1 x) := by
  calc
    _ = ∑ z : Qubits 3, ∑ x : Bool, if z = bits a.1 x then sgn (neg a x) * r * f z else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (z 0),bell]
      · split <;> simp
      · intro x _ hx
        exact if_neg fun he => hx (congrFun he 0).symm
      · simp
    _ = _ := by rw [Finset.sum_comm]; simp

theorem orth : Orthonormal ℂ (fun a : B => threeQubitBellKet a.1 a.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,s⟩ ⟨j,t⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change ∑ z, conj (threeQubitBellKet i s z) * threeQubitBellKet j t z = _
  rw [integrate (i,s) (threeQubitBellKet j t)]
  have he (x : Bool) : bits j x = bits i x ↔ i = j := by
    have e : ∀ (i j : Fin 4) (x : Bool), bits j x = bits i x ↔ i = j := by decide
    exact e i j x
  have hb (x : Bool) : threeQubitBellKet j t (bits i x) =
      if i = j then sgn (neg (j,t) x) * r else 0 := by
    rw [bell (j,t)]
    change (if bits i x = bits j x then _ else _) = _
    simp only [← he x,eq_comm]; rfl
  simp only [hb]
  by_cases h : i = j
  · subst j
    simp only [Fintype.sum_bool,Prod.mk.injEq,true_and,neg]
    cases s <;> cases t <;> cases ghzSeed i 0 <;> norm_num [sgn] <;> linear_combination 2 * rr
  · simp [h]

def wire : (Qubits 3 × Qubits 3 × Q) ≃ Qubits 8 where
  toFun p := ![p.1 0,p.2.1 0,p.1 1,p.2.1 1,p.1 2,p.2.1 2,p.2.2.1,p.2.2.2]
  invFun z := (![z 0,z 2,z 4],![z 1,z 3,z 5],z 6,z 7)
  left_inv p := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
  right_inv z := by funext i; fin_cases i <;> rfl

theorem bond (x y : Bool) : hBond (x,y) = sgn (x && y) * (1/2) := by
  cases x <;> cases y <;>
    simp [hBond,act,controlled,pauliZ,tensorVec,ket,QAlgorithms.hadamard,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply,sgn] <;>
    try norm_num [show ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 from rr]

def amp (ψ : Vec Q) (y : Q) (p q : Qubits 3) : ℂ :=
  ψ (p 0,q 0) * hBond (p 1,q 1) * hBond (p 2,y.1) * hBond (q 2,y.2)

theorem collapse (a b : B) (ψ : Vec Q) (y : Q) :
    figure3Branch a b ψ y = ∑ x : Bool, ∑ t : Bool,
      sgn (neg a x) * r * (sgn (neg b t) * r * amp ψ y (bits a.1 x) (bits b.1 t)) := by
  let L := fun (p : Qubits 3) => ∑ q : Qubits 3,
    conj (threeQubitBellKet b.1 b.2 q) * amp ψ y p q
  calc
    _ = ∑ p : Qubits 3, conj (threeQubitBellKet a.1 a.2 p) * L p := by
      unfold figure3Branch
      dsimp only
      rw [← wire.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold L
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h (p : Qubits 3) : ![p 0,p 1,p 2] = p := by funext i; fin_cases i <;> rfl
      change ∑ z : Q, (if z = y then
        conj (threeQubitBellKet a.1 a.2 ![p 0,p 1,p 2]) *
        conj (threeQubitBellKet b.1 b.2 ![q 0,q 1,q 2]) * amp ψ z p q else 0) = _
      rw [h p,h q, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), mul_assoc]
    _ = _ := by
      rw [integrate a L]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold L
      rw [integrate b (amp ψ y _), Finset.mul_sum]

def corr (a b : B) : Q := (xor a.2 (u b.1), v a.1)

def gate (a b : B) := Matrix.kronecker
    (pauliByproduct (corr a b).1 (corr a b).2)
    (pauliByproduct (corr b a).1 (corr b a).2) *
    Matrix.kronecker QAlgorithms.hadamard QAlgorithms.hadamard * controlled pauliZ

theorem ph (x z y i : Bool) :
    (pauliByproduct x z * QAlgorithms.hadamard) y i =
      sgn (xor (z && xor y x) (xor y x && i)) * r := by
  cases x <;> cases z <;> cases y <;> cases i <;>
    simp [pauliByproduct,Matrix.mul_apply,QAlgorithms.hadamard,pauliX,
      pauliZ,Matrix.one_apply,sgn,r]

theorem cz (x y : Q) : controlled pauliZ x y = if x = y then sgn (y.1 && y.2) else 0 := by
  rcases x with ⟨x,z⟩
  rcases y with ⟨i,j⟩
  cases x <;> cases z <;> cases i <;> cases j <;>
    simp [controlled,pauliZ,Matrix.one_apply,sgn]

def pw (a b : B) (y i : Bool) :=
  xor ((corr a b).2 && xor y (corr a b).1) (xor y (corr a b).1 && i)

def global (a b : B) := xor (xor (neg a false) (neg b false))
    (xor (u a.1 && u b.1) (xor (v a.1 && (corr a b).1) (v b.1 && (corr b a).1)))

theorem signs (a b : B) (y z x t : Bool) :
    xor (neg a x) (xor (neg b t) (xor (xor x (u a.1) && xor t (u b.1))
      (xor (xor x (v a.1) && y) (xor t (v b.1) && z)))) =
    xor (global a b) (xor (pw a b y x) (xor (pw b a z t) (x && t))) := by
  unfold global pw neg corr
  simp only [Bool.false_xor]
  generalize ghzSeed a.1 0 = p
  generalize ghzSeed b.1 0 = q
  generalize u a.1 = r₁
  generalize u b.1 = r₂
  generalize v a.1 = s₁
  generalize v b.1 = s₂
  generalize a.2 = m
  generalize b.2 = n
  let w := xor (s₁ && xor m r₂) (s₂ && xor n r₁)
  refine (Bool.xor_false _).symm.trans ?_
  rw [← Bool.xor_self w]
  unfold w
  simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  letI : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
  letI : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  ac_rfl

theorem entry (a b : B) (y : Q) (x t : Bool) :
    gate a b y (x,t) = (sgn (pw a b y.1 x) * r) * (sgn (pw b a y.2 t) * r) * sgn (x && t) := by
  unfold gate Matrix.kronecker
  rw [← mul_kronecker_mul,Matrix.mul_apply]
  simp only [cz,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Matrix.kronecker_apply,ph,ph]
  rfl

theorem amplitude (a b : B) (ψ : Vec Q) :
    figure3Branch a b ψ = (sgn (global a b)/8) • act (gate a b) ψ := by
  ext y
  rw [collapse]
  change _ = sgn (global a b)/8 * ∑ i, gate a b y i * ψ i
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [amp,bond,entry]
  change sgn (neg a x) * r * (sgn (neg b t) * r *
    (ψ (x,t) * (sgn (xor x (u a.1) && xor t (u b.1)) * (1/2)) *
      (sgn (xor x (v a.1) && y.1) * (1/2)) * (sgn (xor t (v b.1) && y.2) * (1/2)))) = _
  have h := congrArg sgn (signs a b y.1 y.2 x t)
  simp only [← mulsgn] at h
  linear_combination (ψ (x,t) * r^2 / 8) * h

theorem un (a b : B) : (gate a b)ᴴ * gate a b = 1 := by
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
  have hc : (controlled pauliZ)ᴴ * controlled pauliZ = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,cz,ite_mul,mul_ite,
      apply_ite star,star_zero,mul_zero,zero_mul]
    rcases i with ⟨i,j'⟩
    rcases j with ⟨k,l⟩
    cases i <;> cases j' <;> cases k <;> cases l <;>
      simp [sgn]
  have prod (U V : Matrix Q Q ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
      (U * V)ᴴ * (U * V) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hv]
  unfold gate Matrix.kronecker
  refine prod _ _ (prod _ _ ?_ ?_) hc
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,h,h,one_kronecker_one]
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,hh,one_kronecker_one]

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

end Cluster

theorem solution :
    Orthonormal ℂ (fun a : Fin 4 × Bool => threeQubitBellKet a.1 a.2) ∧
    ∃ correction : ((Fin 4 × Bool) × (Fin 4 × Bool)) → (QubitPair × QubitPair),
      ∀ (psi : Vec QubitPair), IsState psi → ∀ a b : Fin 4 × Bool,
        let f := correction (a,b)
        let v := figure3Branch a b psi
        pureDensity v = (‖v‖ ^ 2 : ℝ) • pureDensity
          (act (Matrix.kronecker (pauliByproduct f.1.1 f.1.2) (pauliByproduct f.2.1 f.2.2) *
            Matrix.kronecker hadamard hadamard * controlled pauliZ) psi) := by
  refine ⟨Cluster.orth, fun p => (Cluster.corr p.1 p.2,Cluster.corr p.2 p.1), ?_⟩
  intro ψ hψ a b
  change pureDensity (figure3Branch a b ψ) =
    (‖figure3Branch a b ψ‖ ^ 2 : ℝ) • pureDensity (act (Cluster.gate a b) ψ)
  rw [Cluster.amplitude, norm_smul, mul_pow, Cluster.iso _ (Cluster.un a b),
      show ‖ψ‖ = 1 from hψ,one_pow,mul_one]
  generalize Cluster.sgn (Cluster.global a b)/8 = z
  generalize act (Cluster.gate a b) ψ = y
  ext i j
  change (z * y i) * conj (z * y j) = (‖z‖^2 : ℝ) • (y i * conj (y j))
  rw [map_mul,Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

end
