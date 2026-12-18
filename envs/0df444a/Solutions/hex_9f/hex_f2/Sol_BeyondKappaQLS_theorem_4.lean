-- Prove2me | solution 1 for BeyondKappaQLS.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T06:13:20.12004+00:00
-- url     : https://prove2.me/submissions/15d3ba32-bee4-48e3-95c7-547185017fe5

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
import Definitions.hex_d6.hex_18.Def_BeyondKappaQLS_Augmented
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet
import Definitions.hex_d7.hex_28.Def_BeyondKappaQLS_PhaseCalc
import Mathlib.Data.List.Nodup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
import Mathlib.Tactic.Abel

namespace T4Eq122

open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator Kronecker

open Matrix BeyondKappaQLS
open scoped Kronecker
set_option maxHeartbeats 1500000

noncomputable section

def vp_coord {ι J : Type*} [DecidableEq J] (e : ι → J) : Matrix J ι ℂ :=
  Matrix.of fun p i => if p = e i then 1 else 0

theorem vp_coord_adj_mul {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix J K ℂ) (i : ι) (j : K) : ((vp_coord e)ᴴ * M) i j = M (e i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

theorem vp_coord_isometry {ι J : Type*} [DecidableEq ι] [Fintype J] [DecidableEq J]
    (e : ι → J) (he : Function.Injective e) : (vp_coord e)ᴴ * vp_coord e = 1 := by
  ext i j
  rw [vp_coord_adj_mul]
  simp [vp_coord, Matrix.one_apply, he.eq_iff]

theorem vp_augG0_isometry (N nA : ℕ) [NeZero N] [NeZero nA] :
    (augG0 N nA)ᴴ * augG0 N nA = 1 := by
  let e : Fin N ⊕ Unit → (Fin nA × Fin N) ⊕ (Fin nA × Fin N) :=
    Sum.elim (fun j => Sum.inl (0,j)) (fun _ => Sum.inr (0,0))
  have he : Function.Injective e := by
    intro x y h
    cases x <;> cases y <;> simp_all [e]
  have hJ : augG0 N nA = vp_coord e := by
    ext (_ | _) (_ | _) <;> simp [augG0, vp_coord, e, Prod.ext_iff]
  rw [hJ]
  exact vp_coord_isometry e he

theorem vp_aug_factor {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ) :
    ∃ F : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ, Fᴴ * F = 1 ∧
      ∀ (OA' : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob' : Matrix (Fin N) (Fin N) ℂ),
        augG1adj β OA' Ob' = Fᴴ * Matrix.fromBlocks OA' 0 0 ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob') := by
  let e : Fin N → Fin nA × Fin N := fun i => (0,i)
  let E := vp_coord e
  let s : ℂ := (Real.sqrt (β^2+1) : ℂ)
  let R := Matrix.fromCols ((β : ℂ) • Eᴴ) (-Eᴴ)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have hE : Eᴴ * E = 1 := vp_coord_isometry e he
  have hR : R * Rᴴ = (((β:ℂ)^2+1) : ℂ) • 1 := by
    dsimp [R]
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul, pow_two, add_smul, one_smul]
    rw [← Complex.ofReal_mul]
    rfl
  have hs0r : 0 < Real.sqrt (β^2+1) := Real.sqrt_pos.2 (by positivity)
  have hs0 : s ≠ 0 := by
    change (↑(Real.sqrt (β^2+1)) : ℂ) ≠ 0
    exact_mod_cast hs0r.ne'
  have hs : s^2 = (β:ℂ)^2+1 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ β^2+1 by positivity)
  have hstar : star s⁻¹ = s⁻¹ := by simp [s, Complex.star_def]
  refine ⟨(s⁻¹ • R)ᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hstar,
      Matrix.smul_mul, Matrix.mul_smul, hR, ← hs, smul_smul, smul_smul]
    have hh : s⁻¹ * s⁻¹ * s^2 = 1 := by field_simp
    rw [hh, one_smul]
  · intro OA Ob
    rw [Matrix.conjTranspose_conjTranspose, Matrix.smul_mul]
    unfold augG1adj
    congr 1
    dsimp [R]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.neg_mul]
    have hA : Eᴴ * OA = Matrix.of (fun i q => OA (0,i) q) := by
      ext i j
      exact vp_coord_adj_mul e OA i j
    have hb : Eᴴ * ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob) =
        Matrix.of (fun i (q : Fin nA × Fin N) => if q.1 = 0 then Ob i q.2 else 0) := by
      ext i j
      rw [vp_coord_adj_mul]
      simp [e, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
    rw [hA,hb]
    rfl

theorem vp_augG1_isometry {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hA : OA * OAᴴ = 1) (hb : Ob * Obᴴ = 1) :
    (augG1 β OA Ob)ᴴ * augG1 β OA Ob = 1 := by
  let K := (1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob
  have hK : K * Kᴴ = 1 := by
    dsimp [K]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hb, Matrix.one_kronecker_one]
  let D := Matrix.fromBlocks OA 0 0 K
  have hD : D * Dᴴ = 1 := by
    dsimp [D]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      hA,hK,Matrix.fromBlocks_one]
  obtain ⟨F,hF,hfac⟩ := vp_aug_factor (N := N) (nA := nA) β
  unfold augG1
  rw [Matrix.conjTranspose_conjTranspose, show augG1adj β OA Ob = Fᴴ * D from hfac OA Ob,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    (Fᴴ * D) * (Dᴴ * F) = Fᴴ * (D * Dᴴ) * F := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hF]

theorem vp_mul_coord {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix K J ℂ) (i : K) (j : ι) : (M * vp_coord e) i j = M i (e j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

theorem vp_aug_encodes {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, OA (0,i) (0,j) = A i j) (hb : ∀ i, Ob i 0 = b i) :
    augG1adj β OA Ob * augG0 N nA = augMatrix β A b := by
  let L : Matrix (Fin N) (Fin nA × Fin N) ℂ := Matrix.of (fun i q => OA (0,i) q)
  let M : Matrix (Fin N) (Fin nA × Fin N) ℂ := Matrix.of (fun i q => if q.1=0 then Ob i q.2 else 0)
  let e : Fin N → Fin nA × Fin N := fun i => (0,i)
  let k : Unit → Fin nA × Fin N := fun _ => (0,0)
  have hJ : augG0 N nA = Matrix.fromBlocks (vp_coord e) 0 0 (vp_coord k) := by
    unfold augG0
    congr 1
    ext i j
    simp [vp_coord,e,Prod.ext_iff]
  have hL : L * vp_coord e = A := by
    ext i j
    rw [vp_mul_coord]
    exact hA i j
  have hM : M * vp_coord k = Matrix.of (fun i _ => b i) := by
    ext i j
    rw [vp_mul_coord]
    simpa [M,k] using hb i
  rw [hJ]
  change (((Real.sqrt (β ^ 2 + 1) : ℂ))⁻¹ • Matrix.fromCols ((β : ℂ) • L) (-M)) *
      Matrix.fromBlocks (vp_coord e) 0 0 (vp_coord k) = _
  rw [Matrix.smul_mul, Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
    Matrix.neg_mul,hL,hM]
  rfl

theorem vp_aug_own {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hinst : IsQLSInstance A b OA Ob) (β : ℝ) (hβ : 0 < β) :
    -- isometries and the block encoding of the augmented matrix
    (augG0 N nA)ᴴ * augG0 N nA = 1 ∧ (augG1 β OA Ob)ᴴ * augG1 β OA Ob = 1 ∧
    augG1adj β OA Ob * augG0 N nA = augMatrix β A b ∧
    -- one controlled query to `O_A` and `O_b`
    (∃ F : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ, Fᴴ * F = 1 ∧
      ∀ (OA' : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob' : Matrix (Fin N) (Fin N) ℂ),
        augG1adj β OA' Ob' = Fᴴ * Matrix.fromBlocks OA' 0 0 ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob')) ∧
    -- (101), first line
    augG0 N nA *ᵥ augVec 0 1 =
      (((β / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) *
          (1 / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) -
      (((vnorm (BeyondKappaQLS.solution A b) / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) *
          (β / (vnorm (BeyondKappaQLS.solution A b) * Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2))) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) (((-(vnorm (BeyondKappaQLS.solution A b) ^ 2 / β)) : ℝ) : ℂ)) ∧
    -- (101), second line
    augG0 N nA *ᵥ augVec 0 1 =
      (((β / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) *
          (1 / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) -
      ((vnorm (BeyondKappaQLS.solution A b) / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2) : ℝ) : ℂ) •
        ((augPi0 N nA * augPi1 β OA Ob) *ᵥ
          (((Real.sqrt (β ^ 2 + 1) / (vnorm (BeyondKappaQLS.solution A b) *
              Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
            (augG1 β OA Ob *ᵥ ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b)))) ∧
    -- the first term lies in `Im(Π₀) ∩ Ker(Π₁)`
    augPi0 N nA *ᵥ (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) = augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β ∧
    augPi1 β OA Ob *ᵥ (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) = 0 ∧
    -- the two terms are orthogonal (the second lies in `Im(Π₀Π₁)` by its form)
    star (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) ⬝ᵥ
      ((augPi0 N nA * augPi1 β OA Ob) *ᵥ (augG1 β OA Ob *ᵥ ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b))) = 0 := by
  classical
  obtain ⟨hA, hA1, hb, hOA, hOb⟩ := hinst
  have hOA' : OA * OAᴴ = 1 := Unitary.mul_star_self_of_mem hOA.1
  have hOb' : Ob * Obᴴ = 1 := Unitary.mul_star_self_of_mem hOb.1
  have hb0 (i : Fin N) : Ob i 0 = b i := by
    have h := congrFun hOb.2 i
    simpa only [ket0, Matrix.mulVec_single_one, Matrix.col_apply] using h
  let J := augG0 N nA
  let B := augG1adj β OA Ob
  let C := augMatrix β A b
  have hJ : Jᴴ * J = 1 := vp_augG0_isometry N nA
  have hB : B * Bᴴ = 1 := by
    simpa only [augG1, Matrix.conjTranspose_conjTranspose] using vp_augG1_isometry β OA Ob hOA' hOb'
  have hC : B * J = C := vp_aug_encodes β A b OA Ob hOA.2 hb0
  have hfac := vp_aug_factor (N := N) (nA := nA) β
  let x := BeyondKappaQLS.solution A b
  let n := vnorm x
  let D : ℝ := n^2+β^2
  let d := Real.sqrt D
  let s := Real.sqrt (β^2+1)
  have hAx : A *ᵥ x = b := by
    rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
  have hxn : x ≠ 0 := by
    intro hx
    rw [hx, mulVec_zero] at hAx
    rw [← hAx] at hb
    simp [vnorm] at hb
  have hn : 0 < n := by
    change 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin N))‖
    simpa using hxn
  have hD : 0 < D := by dsimp [D]; positivity
  have hd0 : 0 < d := Real.sqrt_pos.mpr hD
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hd : d^2 = D := Real.sq_sqrt hD.le
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  let q := augVec x (β:ℂ)
  let r := augVec x ((-(n^2/β):ℝ):ℂ)
  let y := (A⁻¹)ᴴ *ᵥ x
  let c : ℂ := ((β/D : ℝ):ℂ)
  have hc0 : (((β/d)*(1/d):ℝ):ℂ) = c := by
    dsimp [c]
    rw [div_mul_div_comm, mul_one, ← pow_two, hd]
  have hc1 : (((n/d)*(β/(n*d)):ℝ):ℂ) = c := by
    dsimp [c]; congr 1
    rw [div_mul_div_comm]
    have hd2 : d * (n*d) = n * D := by rw [← hd]; ring
    rw [hd2, mul_div_mul_left _ _ hn.ne']
  have hc2r : (n/d) * (s/(n*d)) * (β/s) = β/D := by
    rw [div_mul_div_comm, div_mul_div_comm]
    have h : d * (n*d) * s = (n*s) * D := by rw [← hd]; ring
    rw [h, show n*s*β = (n*s)*β from rfl, mul_div_mul_left _ _ (mul_ne_zero hn.ne' hs0.ne')]
  have hc2 : ((n/d:ℝ):ℂ) * ((s/(n*d):ℝ):ℂ) * ((β:ℂ)/(s:ℂ)) = c := by
    dsimp [c]
    exact_mod_cast hc2r
  have hsmall : augVec (0 : Fin N → ℂ) 1 = c • q - c • r := by
    funext i
    cases i with
    | inl i => simp [q,r,augVec]
    | inr u =>
      change (1:ℂ) = c * (β:ℂ) - c * (((-(n^2/β)):ℝ):ℂ)
      dsimp [c]
      have hh : (1:ℝ) = (β/D)*β - (β/D)*(-(n^2/β)) := by
        field_simp [hβ.ne',hD.ne']; dsimp [D]; ring
      exact_mod_cast hh
  have hfirst : J *ᵥ augVec 0 1 = c • (J *ᵥ q) - c • (J *ᵥ r) := by
    rw [hsmall, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hzero : C *ᵥ q = 0 := by
    change (((s : ℂ))⁻¹ • Matrix.fromCols ((β : ℂ) • A) (Matrix.of fun i (_ : Unit) => -b i)) *ᵥ
      Sum.elim x (fun _ => (β:ℂ)) = _
    rw [Matrix.smul_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.smul_mulVec, hAx]
    have hz : (Matrix.of fun i (_ : Unit) => -b i) *ᵥ (fun _ : Unit => (β:ℂ)) = -(β:ℂ) • b := by
      funext i
      simp [Matrix.mulVec,dotProduct,mul_comm]
    rw [hz, neg_smul, add_neg_cancel, smul_zero]
  have hAy : Aᴴ *ᵥ y = x := by
    change Aᴴ *ᵥ ((A⁻¹)ᴴ *ᵥ x) = x
    rw [mulVec_mulVec, ← Matrix.conjTranspose_mul,
      A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA), Matrix.conjTranspose_one, one_mulVec]
  have hinner : star b ⬝ᵥ y = (n : ℂ)^2 := by
    rw [← hAx, star_mulVec, ← dotProduct_mulVec, hAy, dotProduct_comm,
      ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
    rfl
  have hCy : Cᴴ *ᵥ y = ((β:ℂ)/(s:ℂ)) • r := by
    change ((s:ℂ)⁻¹ • Matrix.fromCols ((β:ℂ) • A) (Matrix.of fun i (_ : Unit) => -b i))ᴴ *ᵥ y = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.smul_mulVec, Matrix.fromRows_mulVec,
      Matrix.smul_mulVec, hAy]
    funext i
    cases i with
    | inl i =>
      change star ((s:ℂ)⁻¹) * (star (β:ℂ) * x i) = ((β:ℂ)/(s:ℂ))*x i
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      ring
    | inr i =>
      have hh : ((Matrix.of fun j (_ : Unit) => -b j)ᴴ *ᵥ y) i = -(n:ℂ)^2 := by
        rw [← hinner]
        simp [Matrix.mulVec,dotProduct, Finset.sum_neg_distrib]
      change star ((s:ℂ)⁻¹) * (((Matrix.of fun j (_ : Unit) => -b j)ᴴ *ᵥ y) i) =
        ((β:ℂ)/(s:ℂ)) * (((-(n^2/β)):ℝ):ℂ)
      rw [hh]
      have hβC : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_pow]
      field_simp
  let P := augPi0 N nA
  let Q := augPi1 β OA Ob
  have hmap : (P*Q) *ᵥ (Bᴴ *ᵥ y) = ((β:ℂ)/(s:ℂ)) • (J *ᵥ r) := by
    change ((J*Jᴴ)*(Bᴴ*B)) *ᵥ (Bᴴ *ᵥ y) = _
    rw [mulVec_mulVec]
    have H : J*Jᴴ*(Bᴴ*B)*Bᴴ = J*Cᴴ := by
      rw [← hC, Matrix.conjTranspose_mul]
      calc
        J*Jᴴ*(Bᴴ*B)*Bᴴ = (J*Jᴴ)*Bᴴ*(B*Bᴴ) := by simp [Matrix.mul_assoc]
        _ = J*(Jᴴ*Bᴴ) := by rw [hB, Matrix.mul_one, Matrix.mul_assoc]
    rw [H, ← mulVec_mulVec, hCy, Matrix.mulVec_smul]
  have hP : P *ᵥ (J *ᵥ q) = J *ᵥ q := by
    change (J*Jᴴ) *ᵥ (J *ᵥ q) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hQ : Q *ᵥ (J *ᵥ q) = 0 := by
    change (Bᴴ*B) *ᵥ (J *ᵥ q) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hC, ← mulVec_mulVec, hzero, mulVec_zero]
  have hort : star (J *ᵥ q) ⬝ᵥ ((P*Q) *ᵥ (Bᴴ *ᵥ y)) = 0 := by
    rw [hmap, dotProduct_smul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hJ, one_mulVec]
    have hh : star q ⬝ᵥ (Cᴴ *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, ← star_mulVec, hzero]
      simp
    rw [hCy, dotProduct_smul] at hh
    exact hh
  refine ⟨hJ,?_,hC,hfac,?_,?_,hP,hQ,hort⟩
  · simpa only [augG1, Matrix.conjTranspose_conjTranspose] using hB
  · change J *ᵥ augVec 0 1 = (((β/d)*(1/d):ℝ):ℂ) • (J *ᵥ q) -
      (((n/d)*(β/(n*d)):ℝ):ℂ) • (J *ᵥ r)
    rwa [hc0,hc1]
  · change J *ᵥ augVec 0 1 = (((β/d)*(1/d):ℝ):ℂ) • (J *ᵥ q) -
      ((n/d:ℝ):ℂ) • ((P*Q) *ᵥ (((s/(n*d):ℝ):ℂ) • (Bᴴ *ᵥ y)))
    rw [hc0, Matrix.mulVec_smul, hmap, smul_smul, smul_smul, hc2]
    exact hfirst



set_option autoImplicit false

open Finset

open BeyondKappaQLS

theorem sum_sin_symm (m : ℕ) (θ : ℝ) :
    (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), Real.sin (θ * (k : ℝ))) = 0 := by
  have heq :
      (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), Real.sin (θ * (k : ℝ))) =
      ∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), -Real.sin (θ * (k : ℝ)) := by
    refine sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc] at *
      omega
    · intro a _ b _ hab
      omega
    · intro b hb
      refine ⟨-b, ?_, neg_neg b⟩
      simp only [mem_Icc] at *
      omega
    · intro k _
      simp
  rw [sum_neg_distrib] at heq
  linarith

theorem exp_zpow_re (θ : ℝ) (k : ℤ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re = Real.cos (θ * (k : ℝ)) := by
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ) (θ : ℂ),
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem exp_zpow_im (θ : ℝ) (k : ℤ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).im = Real.sin (θ * (k : ℝ)) := by
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ) (θ : ℂ),
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem sum_cos_weighted (m : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), Real.cos (θ * (k : ℝ))) =
      Real.sin ((2 * (m : ℝ) + 1) * θ / 2) := by
  rw [Int.Icc_eq_finset_map, sum_map]
  have hd : ((m : ℤ) + 1 - (-(m : ℤ))).toNat = 2 * m + 1 := by omega
  rw [hd]
  have hsum :
      (∑ i ∈ range (2 * m + 1),
        Real.cos (θ * (((Nat.castEmbedding.trans (addLeftEmbedding (-(m : ℤ)))) i : ℤ) : ℝ))) =
      ∑ i ∈ range (2 * m + 1), Real.cos (θ * (i : ℝ) + -(θ * (m : ℝ))) := by
    apply sum_congr rfl
    intro i _
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
    push_cast
    congr 1
    ring
  rw [hsum, Real.sin_mul_sum_cos]
  push_cast
  have harg : (2 * (m : ℝ) + 1 - 1) * θ / 2 + -(θ * (m : ℝ)) = 0 := by ring
  rw [harg, Real.cos_zero, mul_one]

theorem vp_dirichlet_own (m : ℕ) :
    (∀ θ : ℝ, (dirichletFn m (Complex.exp (θ * Complex.I))).im = 0) ∧
    dirichletFn m 1 = 1 ∧
    IsGreatest ((fun θ : ℝ => ‖dirichletFn m (Complex.exp (θ * Complex.I))‖) ''
      Set.Icc (-Real.pi) Real.pi) 1 ∧
    circleSup (dirichletFn m) = 1 ∧
    IsGreatest ((fun θ : ℝ => ‖dirichletFn m (Complex.exp (θ * Complex.I))‖ *
      |Real.sin (θ / 2)|) '' Set.Icc (-Real.pi) Real.pi) (1 / (2 * m + 1)) ∧
    gval (dirichletFn m) = 1 / (2 * m + 1) := by
  let d : ℝ := 2 * (m : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    dsimp [d]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let s := Icc (-(m : ℤ)) (m : ℤ)
  let q (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let T (θ : ℝ) : ℂ := ∑ k ∈ s, q θ ^ k
  have hcard : s.card = 2 * m + 1 := by dsimp [s]; rw [Int.card_Icc]; omega
  have hnormconst : ‖((d⁻¹ : ℝ) : ℂ)‖ = d⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le)]
  have hD (θ : ℝ) : dirichletFn m (q θ) = ((d⁻¹ : ℝ) : ℂ) * T θ := by
    simp only [dirichletFn, T, s, d, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_natCast]
  have hTim (θ : ℝ) : (T θ).im = 0 := by
    simp only [T, s, q, Complex.im_sum, exp_zpow_im, sum_sin_symm]
  have him (θ : ℝ) : (dirichletFn m (q θ)).im = 0 := by
    rw [hD, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hTim]
    ring
  have hone : dirichletFn m 1 = 1 := by
    unfold dirichletFn
    change (2 * (m : ℂ) + 1)⁻¹ * (∑ k ∈ s, (1 : ℂ) ^ k) = 1
    simp only [_root_.one_zpow, sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have hc : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      simpa [d] using this
    exact inv_mul_cancel₀ hc
  have hnorm (θ : ℝ) : ‖dirichletFn m (q θ)‖ ≤ 1 := by
    rw [hD, norm_mul, hnormconst]
    have hb : ‖T θ‖ ≤ d := by
      calc
        ‖T θ‖ ≤ ∑ k ∈ s, ‖q θ ^ k‖ := norm_sum_le _ _
        _ = d := by
          simp [q, hcard, d, norm_zpow]
    calc
      d⁻¹ * ‖T θ‖ ≤ d⁻¹ * d := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  have hTw (θ : ℝ) :
      Real.sin (θ / 2) * (T θ).re = Real.sin (d * θ / 2) := by
    simp only [T, s, q, Complex.re_sum, exp_zpow_re, d]
    exact sum_cos_weighted m θ
  have hw (θ : ℝ) :
      ‖dirichletFn m (q θ)‖ * |Real.sin (θ / 2)| = d⁻¹ * |Real.sin (d * θ / 2)| := by
    have hreal : (((T θ).re : ℝ) : ℂ) = T θ := by
      simpa only [hTim θ, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im (T θ)
    have ha := congrArg abs (hTw θ)
    rw [abs_mul] at ha
    rw [hD, norm_mul, hnormconst, ← hreal, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc, mul_comm |(T θ).re|, ha]
  have hfirst : IsGreatest ((fun θ : ℝ => ‖dirichletFn m (q θ)‖) ''
      Set.Icc (-Real.pi) Real.pi) 1 := by
    constructor
    · refine ⟨0, ⟨?_, Real.pi_pos.le⟩, ?_⟩
      · linarith [Real.pi_pos]
      · simp [q, hone]
    · rintro _ ⟨θ, _, rfl⟩
      exact hnorm θ
  have hsecond : IsGreatest ((fun θ : ℝ => ‖dirichletFn m (q θ)‖ *
      |Real.sin (θ / 2)|) '' Set.Icc (-Real.pi) Real.pi) (1 / d) := by
    constructor
    · have hp : 0 ≤ Real.pi / d := div_nonneg Real.pi_pos.le hd.le
      refine ⟨Real.pi / d, ⟨?_, ?_⟩, ?_⟩
      · linarith [Real.pi_pos]
      · apply (div_le_iff₀ hd).mpr
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd1)]
      · change ‖dirichletFn m (q (Real.pi / d))‖ * |Real.sin ((Real.pi / d) / 2)| = 1 / d
        rw [hw, mul_div_cancel₀ _ hd.ne', Real.sin_pi_div_two, abs_one, mul_one, one_div]
    · rintro _ ⟨θ, _, rfl⟩
      change ‖dirichletFn m (q θ)‖ * |Real.sin (θ / 2)| ≤ 1 / d
      rw [hw, one_div]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (d * θ / 2)) (inv_nonneg.mpr hd.le)
  exact ⟨him, hone, hfirst, hfirst.csSup_eq, hsecond, hsecond.csSup_eq⟩



open BeyondKappaQLS
set_option maxHeartbeats 1500000
theorem vp_reflect_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (h : IsStarProjection P) :
    ((2 : ℂ) • P - 1) ∈ unitary (E →L[ℂ] E) := by
  let R := (2 : ℂ) • P - 1
  have hR : star R = R := by
    change star ((2 : ℂ) • P - 1) = _
    rw [two_smul, star_sub, star_add, h.isSelfAdjoint.star_eq, star_one]
    simp [R, two_smul]
  have hi : P*P = P := h.isIdempotentElem.eq
  have hsq : R*R = 1 := by
    calc
      R*R = (P*P-P)+(P*P-P)+(P*P-P)+(P*P-P)+1 := by
        simp only [R, two_smul]
        noncomm_ring
      _ = 1 := by simp [hi]
  exact ⟨by rw [hR]; exact hsq, by rw [hR]; exact hsq⟩

theorem vp_half_chord (θ : ℝ) :
    ‖((1:ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ = |Real.sin (θ/2)| := by
  rw [norm_div, norm_sub_rev, mul_comm (θ : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs]
  norm_num

theorem vp_walk_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (P₀ P₁ : E →L[ℂ] E) (h₀ : IsStarProjection P₀)
    (h₁ : IsStarProjection P₁) (f : ℂ → ℂ)
    (hf : ∀ θ : ℝ, ‖f (Complex.exp (θ * Complex.I))‖ ≤ 1) :
    (∀ y : E, ‖phaseApply f (walkCLM P₀ P₁) y‖ ≤
      circleSup f * ‖y‖) ∧
    (∀ y : E, P₀ y = y → P₁ y = 0 →
      phaseApply f (walkCLM P₀ P₁) y = (f 1) • y) ∧
    (∀ z : E, ‖phaseApply f (walkCLM P₀ P₁) (P₀ (P₁ z))‖ ≤
      gval f * ‖P₁ z‖) := by
  classical
  let W := walkCLM P₀ P₁
  let F := f
  let d : ℂ → ℂ := fun z => (1-z)/2
  have hneg : (1 - (2:ℂ) • P₁) ∈ unitary (E →L[ℂ] E) := by
    have h := vp_reflect_unitary P₁ h₁
    have he : 1 - (2:ℂ) • P₁ = -((2:ℂ) • P₁ - 1) := (neg_sub _ _).symm
    rw [he]
    change star (-((2:ℂ) • P₁ - 1)) * (-((2:ℂ) • P₁ - 1)) = 1 ∧
      (-((2:ℂ) • P₁ - 1)) * star (-((2:ℂ) • P₁ - 1)) = 1
    simp only [star_neg, neg_mul_neg]
    exact h
  have hW : W ∈ unitary (E →L[ℂ] E) :=
    (unitary _).mul_mem (vp_reflect_unitary P₀ h₀) hneg
  have hn : IsStarNormal W := isStarNormal_of_mem_unitary hW
  have hfinite : (spectrum ℂ W).Finite := by
    let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) E
    rw [← show e (e.symm W) = W from e.apply_symm_apply W, AlgEquiv.spectrum_eq]
    exact Module.End.finite_spectrum (e.symm W)
  have hcont (g : ℂ → ℂ) : ContinuousOn g (spectrum ℂ W) := hfinite.continuousOn _
  have harg (x : ℂ) (hx : x ∈ spectrum ℂ W) :
      ∃ θ : ℝ, θ ∈ Set.Icc (-Real.pi) Real.pi ∧ Complex.exp ((θ:ℂ)*Complex.I) = x := by
    have h := spectrum.norm_eq_one_of_unitary hW hx
    refine ⟨x.arg, ⟨(Complex.neg_pi_lt_arg x).le, Complex.arg_le_pi x⟩, ?_⟩
    simpa [h] using Complex.norm_mul_exp_arg_mul_I x
  have hF (θ : ℝ) : ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖ ≤ 1 := by
    exact hf θ
  have hB₁ : BddAbove ((fun θ : ℝ => ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖) '' Set.Icc (-Real.pi) Real.pi) :=
    ⟨1, by rintro _ ⟨θ, hθ, rfl⟩; exact hF θ⟩
  let g : ℝ → ℝ := fun θ => ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖ * |Real.sin (θ/2)|
  have hB₂ : BddAbove (g '' Set.Icc (-Real.pi) Real.pi) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ,hθ,rfl⟩
    change _ * _ ≤ 1
    exact (mul_le_mul (hF θ) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hS : 0 ≤ circleSup F := (norm_nonneg _).trans (le_csSup hB₁ ⟨0,h0,rfl⟩)
  have hg : 0 ≤ gval F := (mul_nonneg (norm_nonneg _) (abs_nonneg _)).trans (le_csSup hB₂ ⟨0,h0,rfl⟩)
  have hnormF : ‖cfc F W‖ ≤ circleSup F := by
    apply norm_cfc_le hS
    intro x hx
    obtain ⟨θ,hθ,rfl⟩ := harg x hx
    exact le_csSup hB₁ ⟨θ,hθ,rfl⟩
  have hnormG : ‖cfc (fun x => F x * d x) W‖ ≤ gval F := by
    apply norm_cfc_le hg
    intro x hx
    obtain ⟨θ,hθ,rfl⟩ := harg x hx
    rw [norm_mul, show ‖d _‖ = |Real.sin (θ/2)| from vp_half_chord θ]
    exact le_csSup hB₂ ⟨θ,hθ,rfl⟩
  have hfix (y : E) (hy : W y = y) : cfc F W y = F 1 • y := by
    let K : ℂ → ℂ := fun x => (F x - F 1)/(x-1)
    have heq : cfc F W = cfc K W * (W-1) + F 1 • (1 : E →L[ℂ] E) := by
      have hcan : cfc (fun x : ℂ => x-1) W = W-1 := by
        rw [cfc_sub (f := fun x : ℂ => x) (g := fun _ => 1) (a := W) (hcont _) (hcont _),
          cfc_id' ℂ W hn, cfc_const_one ℂ W hn]
      have hconst : cfc (fun _ : ℂ => F 1 * 1) W = F 1 • (1 : E →L[ℂ] E) := by
        rw [cfc_const_mul _ _ W (hcont _), cfc_const_one ℂ W hn]
      rw [← hcan, ← cfc_mul _ _ W (hcont _) (hcont _),
        ← hconst, ← cfc_add W _ _ (hcont _) (hcont _)]
      apply cfc_congr
      intro x hx
      change F x = K x * (x-1) + F 1 * 1
      by_cases h : x=1
      · simp [h]
      · rw [show K x * (x-1) = F x - F 1 from div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
        ring
    rw [heq]
    change (cfc K W) (W y-y) + F 1 • y = _
    rw [hy, sub_self, map_zero, zero_add]
  have hd : cfc d W = (1/2:ℂ) • (1-W) := by
    have hcan : cfc (fun x : ℂ => 1-x) W = 1-W := by
      rw [cfc_sub (f := fun _ => 1) (g := fun x : ℂ => x) (a := W) (hcont _) (hcont _),
        cfc_id' ℂ W hn, cfc_const_one ℂ W hn]
    rw [← hcan, ← cfc_const_mul (1/2:ℂ) _ W (hcont _)]
    apply cfc_congr
    intro x _
    dsimp [d]
    ring
  refine ⟨?_,?_,?_⟩
  · intro y
    exact ((cfc F W).le_opNorm y).trans (mul_le_mul_of_nonneg_right hnormF (norm_nonneg _))
  · intro y hy₀ hy₁
    apply hfix y
    change (2:ℂ) • P₀ (y - (2:ℂ) • P₁ y) - (y - (2:ℂ) • P₁ y) = y
    rw [hy₁, smul_zero, sub_zero, hy₀, two_smul, add_sub_cancel_right]
  · intro z
    let u := P₁ z
    have h1 : P₁ u = u := by
      change (P₁*P₁) z = P₁ z
      rw [h₁.isIdempotentElem.eq]
    have hWu : W u = u - (2:ℂ) • P₀ u := by
      change (2:ℂ) • P₀ (u - (2:ℂ) • P₁ u) - (u - (2:ℂ) • P₁ u) = _
      rw [h1, show u - (2:ℂ) • u = -u by rw [two_smul]; abel, map_neg, smul_neg]
      abel
    have hu : cfc d W u = P₀ u := by
      rw [hd]
      change (1/2:ℂ) • (u-W u) = _
      rw [hWu, sub_sub_cancel, smul_smul]
      norm_num
    change ‖cfc F W (P₀ u)‖ ≤ gval F * ‖u‖
    rw [← hu]
    change ‖(cfc F W * cfc d W) u‖ ≤ _
    rw [← cfc_mul _ _ W (hcont _) (hcont _)]
    exact ((cfc (fun x => F x * d x) W).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hnormG (norm_nonneg _))



open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator

theorem vp_mat_units_zpow {h : Type*} [Fintype h] [DecidableEq h]
    (U : (Matrix h h ℂ)ˣ) (k : ℤ) :
    ((U^k : (Matrix h h ℂ)ˣ) : Matrix h h ℂ) = (U : Matrix h h ℂ)^k := by
  cases k with
  | ofNat k =>
    change ((U ^ k : (Matrix h h ℂ)ˣ) : Matrix h h ℂ) = (U : Matrix h h ℂ) ^ k
    exact Units.val_pow_eq_pow_val U k
  | negSucc k =>
    simp only [zpow_negSucc, Matrix.nonsing_inv_eq_ringInverse, ← Units.val_pow_eq_pow_val,
      Ring.inverse_unit]

theorem vp_cfc_dirichlet_mat {h : Type*} [Fintype h] [DecidableEq h]
    (W : Matrix h h ℂ) (hu : W ∈ unitary (Matrix h h ℂ)) (m : ℕ) :
    cfc (dirichletFn m) W = dirichletOp m W := by
  let U := Unitary.toUnits ⟨W,hu⟩
  have hU : (U : Matrix h h ℂ) = W := rfl
  have hn : IsStarNormal W := isStarNormal_of_mem_unitary hu
  let S := Finset.Icc (-(m:ℤ)) (m:ℤ)
  let f : ℤ → ℂ → ℂ := fun k z => z^k
  have hcont (g : ℂ → ℂ) : ContinuousOn g (spectrum ℂ W) :=
    (Matrix.finite_spectrum W).continuousOn _
  have hf : (fun z : ℂ => ∑ k ∈ S, z^k) = ∑ k ∈ S, f k := by
    funext z
    simp [f]
  unfold dirichletFn dirichletOp
  change cfc (fun z : ℂ => ((2*m+1:ℂ))⁻¹ * (∑ k ∈ S, z^k)) W =
    ((2*m+1:ℂ))⁻¹ • (∑ k ∈ S, W^k)
  rw [cfc_const_mul _ (fun z : ℂ => ∑ k ∈ S, z^k) W (hcont _), hf, cfc_sum f W S (fun _ _ => hcont _)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hk : cfc (f k) W = ((U^k : (Matrix h h ℂ)ˣ) : Matrix h h ℂ) :=
    cfc_zpow (R := ℂ) U k (by simpa only [hU] using hn)
  rw [hk, vp_mat_units_zpow, hU]


theorem vp_proj_of_iso {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (J : Matrix j i ℂ) (hJ : Jᴴ * J = 1) : IsStarProjection (J * Jᴴ) := by
  refine ⟨?_, ?_⟩
  · change (J*Jᴴ)*(J*Jᴴ) = J*Jᴴ
    calc
      _ = J * (Jᴴ * J) * Jᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one]
  · change star (J*Jᴴ) = J*Jᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem vp_vnorm_isometry {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (J : Matrix j i ℂ) (hJ : Jᴴ * J = 1) (v : i → ℂ) :
    vnorm (J *ᵥ v) = vnorm v := by
  have h (w : j → ℂ) : (star w ⬝ᵥ w) = (vnorm w : ℂ)^2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
    rfl
  have hi (w : i → ℂ) : (star w ⬝ᵥ w) = (vnorm w : ℂ)^2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
    rfl
  have hx : (vnorm (J *ᵥ v) : ℂ)^2 = (vnorm v : ℂ)^2 := by
    rw [← h, ← hi, star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  have hr : vnorm (J *ᵥ v)^2 = vnorm v^2 := by exact_mod_cast hx
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr.ge)

theorem vp_dirichlet_gap_mat {h : Type*} [Fintype h] [DecidableEq h]
    (P Q : Matrix h h ℂ) (hP : IsStarProjection P) (hQ : IsStarProjection Q) (m : ℕ) :
    let D := dirichletOp m (walkOp P Q)
    (∀ v, P *ᵥ v = v → Q *ᵥ v = 0 → D *ᵥ v = v) ∧
    ∀ v, vnorm (D *ᵥ ((P*Q) *ᵥ v)) ≤ (1 / (2*m+1:ℝ)) * vnorm (Q *ᵥ v) := by
  classical
  dsimp only
  let e := Matrix.toEuclideanCLM (n := h) (𝕜 := ℂ)
  let L (v : h → ℂ) := (WithLp.toLp 2 v : EuclideanSpace ℂ h)
  let W := walkOp P Q
  let D := dirichletOp m W
  let F := dirichletFn m
  have hWe : e W = walkCLM (e P) (e Q) := by
    simp only [W, walkOp, walkCLM, map_mul, map_sub, map_one, map_smul]
  have hPe : IsStarProjection (e P) := hP.map e
  have hQe : IsStarProjection (e Q) := hQ.map e
  have hneg : (1-(2:ℂ) • e Q) ∈ unitary (EuclideanSpace ℂ h →L[ℂ] EuclideanSpace ℂ h) := by
    let R := (2:ℂ) • e Q - 1
    have hR : R ∈ unitary (EuclideanSpace ℂ h →L[ℂ] EuclideanSpace ℂ h) :=
      vp_reflect_unitary (e Q) hQe
    rw [show 1-(2:ℂ) • e Q = -R from (neg_sub _ _).symm]
    exact (-(⟨R,hR⟩ : unitary (EuclideanSpace ℂ h →L[ℂ] EuclideanSpace ℂ h))).prop
  have hu : e W ∈ unitary (EuclideanSpace ℂ h →L[ℂ] EuclideanSpace ℂ h) := by
    rw [hWe]
    exact (unitary _).mul_mem (vp_reflect_unitary (e P) hPe) hneg
  have huW : W ∈ unitary (Matrix h h ℂ) := by
    refine ⟨e.injective ?_, e.injective ?_⟩
    · change e (star W * W) = e 1
      rw [map_mul, map_star, map_one]
      exact hu.1
    · change e (W * star W) = e 1
      rw [map_mul, map_star, map_one]
      exact hu.2
  have hec : Continuous e := by
    have hi : Isometry e := Isometry.of_dist_eq fun A B => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact Matrix.l2_opNorm_toEuclideanCLM _
    exact hi.continuous
  have hED : phaseApply F (walkCLM (e P) (e Q)) = e D := by
    rw [← hWe]
    change cfc F (e W) = e (dirichletOp m W)
    rw [← vp_cfc_dirichlet_mat W huW m]
    exact (StarAlgHomClass.map_cfc e F W ((Matrix.finite_spectrum W).continuousOn F)
      hec (isStarNormal_of_mem_unitary huW) (isStarNormal_of_mem_unitary hu)).symm
  obtain ⟨_, hone, hg, _, _, hG⟩ := vp_dirichlet_own m
  have hf (θ : ℝ) : ‖F (Complex.exp ((θ:ℂ)*Complex.I))‖ ≤ 1 := by
    let z := Complex.exp ((θ:ℂ)*Complex.I)
    change ‖dirichletFn m z‖ ≤ 1
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have harg : Complex.exp ((z.arg:ℂ)*Complex.I) = z := by
      simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
    rw [← harg]
    exact hg.2 ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, rfl⟩
  have hgap := vp_walk_gap (e P) (e Q) hPe hQe F hf
  have hact (A : Matrix h h ℂ) (v : h → ℂ) : e A (L v) = L (A *ᵥ v) :=
    Matrix.toEuclideanCLM_toLp A v
  constructor
  · intro v hPv hQv
    have h₁ : e P (L v) = L v := by rw [hact,hPv]
    have h₂ : e Q (L v) = 0 := by rw [hact,hQv]; rfl
    have hh := hgap.2.1 (L v) h₁ h₂
    rw [hED,hact,show F 1 = 1 from hone,one_smul] at hh
    exact WithLp.toLp_injective 2 hh
  · intro v
    have hh := hgap.2.2 (L v)
    simp only [hED, hact, show gval F = 1/(2*m+1:ℝ) from hG] at hh
    simpa only [vnorm, L, D, W, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hh

theorem vp4_eq122_verified {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hinst : IsQLSInstance A b OA Ob) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) :
    vnorm (dirichletOp m (walkOp (augPi0 N nA) (augPi1 β OA Ob)) *ᵥ (augG0 N nA *ᵥ augVec 0 1) -
        ((β / (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2) : ℝ) : ℂ) •
          (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β)) ≤
      Real.sqrt (β ^ 2 + 1) / (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2) *
        vnorm ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b) / (2 * m + 1) := by
  classical
  let J := augG0 N nA
  let G := augG1 β OA Ob
  let P := augPi0 N nA
  let Q := augPi1 β OA Ob
  let D := dirichletOp m (walkOp P Q)
  let x := BeyondKappaQLS.solution A b
  let n := vnorm x
  let d := Real.sqrt (n^2+β^2)
  let s := Real.sqrt (β^2+1)
  let y := (A⁻¹)ᴴ *ᵥ x
  let v := J *ᵥ augVec x (β:ℂ)
  let u := G *ᵥ y
  let a := n/d
  let c := s/(n*d)
  let p := β/(n^2+β^2)
  obtain ⟨hJ,hG,_,_,_,hdecomp,hPv,hQv,_⟩ := vp_aug_own A b OA Ob hinst β hβ
  have hQdef : Q = G*Gᴴ := by
    simp only [Q,G,augPi1,augG1,Matrix.conjTranspose_conjTranspose]
  have hP : IsStarProjection P := vp_proj_of_iso J hJ
  have hQ : IsStarProjection Q := hQdef ▸ vp_proj_of_iso G hG
  obtain ⟨hfixed,hbound⟩ := vp_dirichlet_gap_mat P Q hP hQ m
  have hfix : D *ᵥ v = v := hfixed v hPv hQv
  have hQu : Q *ᵥ u = u := by
    change Q *ᵥ (G *ᵥ y) = G *ᵥ y
    rw [hQdef, Matrix.mulVec_mulVec, Matrix.mul_assoc, hG, Matrix.mul_one]
  have hu : vnorm u = vnorm y := vp_vnorm_isometry G hG y
  have hx : x ≠ 0 := by
    intro hx
    have hAx : A *ᵥ x = b := by
      rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
        A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hinst.1), one_mulVec]
    rw [hx, mulVec_zero] at hAx
    have hb := hinst.2.2.1
    rw [← hAx] at hb
    simp [vnorm] at hb
  have hn : 0 < n := by
    change 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin N))‖
    simpa using hx
  have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hd : d^2 = n^2 + β^2 := Real.sq_sqrt (by positivity)
  have ha : 0 ≤ a := div_nonneg hn.le hd0.le
  have hc : 0 ≤ c := div_nonneg hs0.le (mul_nonneg hn.le hd0.le)
  have hp : (β/d)*(1/d) = p := by
    rw [div_mul_div_comm, mul_one, ← pow_two, hd]
  have hac : a*c = s/(n^2+β^2) := by
    dsimp [a,c]
    rw [div_mul_div_comm, show d*(n*d)=n*(n^2+β^2) by rw [← hd]; ring,
      mul_div_mul_left _ _ hn.ne']
  have hh : J *ᵥ augVec 0 1 = ((β/d)*(1/d):ℝ) • v - a • ((P*Q) *ᵥ (c • u)) := by
    exact hdecomp
  rw [hp, Matrix.mulVec_smul] at hh
  have herror : D *ᵥ (J *ᵥ augVec 0 1) - p • v =
      -(a • (c • (D *ᵥ ((P*Q) *ᵥ u)))) := by
    rw [hh, Matrix.mulVec_sub, Matrix.mulVec_smul, hfix, Matrix.mulVec_smul, Matrix.mulVec_smul]
    abel
  have hvnorm (k : ℝ) (hk : 0 ≤ k) (z : ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) → ℂ) : vnorm (k • z) = k * vnorm z := by
    simp only [vnorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hk]
  change vnorm (D *ᵥ (J *ᵥ augVec 0 1) - p • v) ≤
    s / (n^2+β^2) * vnorm y / (2*m+1)
  rw [herror, show ∀ z : ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) → ℂ, vnorm (-z) = vnorm z by intro z; simp [vnorm],
    hvnorm _ ha, hvnorm _ hc, ← mul_assoc, hac]
  have hb := hbound u
  rw [hQu,hu] at hb
  calc
    _ ≤ s / (n^2+β^2) * ((1 / (2*m+1:ℝ)) * vnorm y) := by
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end
end T4Eq122

namespace T4Route
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
def vp4_tensor_matrix {J : Type} [Fintype J] (K : J → Type)
    (M : ∀ j, Matrix (K j) (K j) ℂ) :
    Matrix (∀ j, K j) (∀ j, K j) ℂ :=
  Matrix.of fun x y => ∏ j, M j (x j) (y j)

/-- Compiling independent-register gates has no cross terms. -/
theorem vp4_tensor_mul {J : Type} [Fintype J] [DecidableEq J] (K : J → Type)
    [∀ j, Fintype (K j)] (M N : ∀ j, Matrix (K j) (K j) ℂ) :
    vp4_tensor_matrix K M * vp4_tensor_matrix K N = vp4_tensor_matrix K (fun j => M j * N j) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, vp4_tensor_matrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib]

theorem vp4_tensor_mulVec {J : Type} [Fintype J] [DecidableEq J] (K : J → Type)
    [∀ j, Fintype (K j)] (M : ∀ j, Matrix (K j) (K j) ℂ) (v : ∀ j, K j → ℂ) :
    (vp4_tensor_matrix K M).mulVec (fun x => ∏ j, v j (x j)) =
      fun x => ∏ j, (M j).mulVec (v j) (x j) := by
  classical
  funext x
  simp only [Matrix.mulVec, dotProduct, vp4_tensor_matrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib]

theorem vp4_tensor_id {J : Type} [Fintype J] [DecidableEq J] (K : J → Type)
    [∀ j, DecidableEq (K j)] :
    vp4_tensor_matrix K (fun _ => 1) = 1 := by
  classical
  ext x y
  simp only [vp4_tensor_matrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y; simp
  · have hj' : ¬ (∀ j, x j = y j) := fun hh => h (funext hh)
    obtain ⟨j, hj⟩ := not_forall.mp hj'
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)


open Matrix
open scoped Kronecker

/-- Expose one named register at the physical port; all other copies stay in work. -/
def vp4_expose {J : Type} [DecidableEq J] (K : Type) (j : J) :
    (J → K) ≃ ({i : J // i ≠ j} → K) × K :=
  (Equiv.funSplitAt j K).trans (Equiv.prodComm _ _)

theorem vp4_expose_apply {J K : Type} [DecidableEq J] (j : J) (x : J → K) :
    vp4_expose K j x = (fun i : {i : J // i ≠ j} => x i.1, x j) := rfl

theorem vp4_expose_active {J K : Type} [DecidableEq J] (j : J)
    (x : ({i : J // i ≠ j} → K) × K) :
    (vp4_expose K j).symm x j = x.2 :=
  congrArg Prod.snd ((vp4_expose K j).apply_symm_apply x)

theorem vp4_expose_saved {J K : Type} [DecidableEq J] (j : J)
    (x : ({i : J // i ≠ j} → K) × K) (i : J) (hi : i ≠ j) :
    (vp4_expose K j).symm x i = x.1 ⟨i,hi⟩ :=
  congrArg (fun p => p.1 ⟨i,hi⟩) ((vp4_expose K j).apply_symm_apply x)

/-- The tensor matrix for a gate acting only on copy j becomes identity on
saved copies tensor that gate at the physical port. -/
theorem vp4_expose_tensor {J K : Type} [Fintype J] [DecidableEq J] [DecidableEq K]
    (j : J) [DecidableEq ({i : J // i ≠ j} → K)] (M : Matrix K K ℂ) :
    Matrix.reindex (vp4_expose K j) (vp4_expose K j)
      (vp4_tensor_matrix (fun _ : J => K) (fun i => if i = j then M else 1)) =
      (1 : Matrix ({i : J // i ≠ j} → K) ({i : J // i ≠ j} → K) ℂ) ⊗ₖ M := by
  classical
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, vp4_tensor_matrix,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  let e := vp4_expose K j
  change (∏ i, (if i = j then M else 1) (e.symm x i) (e.symm y i)) =
    (if x.1 = y.1 then 1 else 0) * M x.2 y.2
  by_cases h : x.1 = y.1
  · rw [if_pos h, one_mul]
    rw [Finset.prod_eq_single j]
    · simp [e, vp4_expose_active]
    · intro i _ hi
      have hs : e.symm x i = e.symm y i := by
        rw [vp4_expose_saved j x i hi, vp4_expose_saved j y i hi, h]
      simp [hi, hs, Matrix.one_apply]
    · simp
  · rw [if_neg h, zero_mul]
    have hs : ¬ (∀ i, x.1 i = y.1 i) := fun hh => h (funext hh)
    obtain ⟨i,hi⟩ := not_forall.mp hs
    apply Finset.prod_eq_zero (Finset.mem_univ i.1)
    have hn : e.symm x i.1 ≠ e.symm y i.1 := by
      rw [vp4_expose_saved j x i.1 i.2, vp4_expose_saved j y i.1 i.2]
      exact hi
    simp [i.2, hn, Matrix.one_apply]

/-- A relabelling of basis states is an oracle-independent legal unitary. -/
theorem vp4_permutation_legal {H : Type} [Fintype H] [DecidableEq H] (e : Equiv.Perm H) :
    e.permMatrix ℂ ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (e.permMatrix ℂ)ᴴ * e.permMatrix ℂ = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- The inverse permutation returns each copy to its original slot. -/
theorem vp4_permutation_roundtrip {H : Type} [Fintype H] [DecidableEq H]
    (e : Equiv.Perm H) (v : H → ℂ) :
    (e⁻¹).permMatrix ℂ *ᵥ (e.permMatrix ℂ *ᵥ v) = v := by
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  funext i
  simp [Function.comp_def]


/-- Matrix relabelling is implemented by conjugating with the corresponding
fixed permutation matrices. -/
theorem vp4_perm_reindex {H : Type} [Fintype H] [DecidableEq H]
    (e : Equiv.Perm H) (A : Matrix H H ℂ) :
    (e⁻¹).permMatrix ℂ * (A * e.permMatrix ℂ) = Matrix.reindex e e A := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  simpa using (Equiv.sum_comp e (fun j => A (e.symm i) (e.symm j) * v j))

def vp4_piPerm {J K : Type} (σ : Equiv.Perm J) : Equiv.Perm (J → K) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp [Function.comp_def]
  right_inv x := by funext i; simp [Function.comp_def]

/-- Relabelling copy positions just permutes the local factors of a tensor matrix. -/
theorem vp4_tensor_reindex {J K : Type} [Fintype J] [DecidableEq J]
    (σ : Equiv.Perm J) (M : J → Matrix K K ℂ) :
    Matrix.reindex (vp4_piPerm σ) (vp4_piPerm σ)
      (vp4_tensor_matrix (fun _ : J => K) M) =
      vp4_tensor_matrix (fun _ : J => K) (fun j => M (σ j)) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, vp4_tensor_matrix, Matrix.of_apply]
  change (∏ i, M i (x (σ.symm i)) (y (σ.symm i))) = _
  rw [← Equiv.prod_comp σ]
  simp [Function.comp_def]

/-- A swap of copy positions, a gate at the fixed active position, and the
inverse swap implement exactly the gate on the selected logical copy. -/
theorem vp4_swap_to_copy {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (j₀ j : J) (M : Matrix K K ℂ) :
    let e := vp4_piPerm (K := K) (Equiv.swap j₀ j)
    (e⁻¹).permMatrix ℂ * (vp4_tensor_matrix (fun _ : J => K)
      (fun i => if i = j₀ then M else 1) * e.permMatrix ℂ) =
      vp4_tensor_matrix (fun _ : J => K) (fun i => if i = j then M else 1) := by
  dsimp only
  rw [vp4_perm_reindex, vp4_tensor_reindex]
  congr 1
  funext i
  have h : Equiv.swap j₀ j i = j₀ ↔ i = j := by
    constructor
    · intro hi
      exact (Equiv.swap j₀ j).injective (hi.trans (Equiv.swap_apply_right j₀ j).symm)
    · intro hi
      subst i
      exact Equiv.swap_apply_right j₀ j
  simp only [h]

/-- Repeated single-copy updates preserve the exact tensor product. -/
theorem vp4_fold_local {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (M : J → Matrix K K ℂ) (jobs : List J) (A : J → Matrix K K ℂ) :
    jobs.foldl (fun B j =>
      vp4_tensor_matrix (fun _ : J => K) (fun i => if i = j then M j else 1) * B)
      (vp4_tensor_matrix (fun _ : J => K) A) =
    vp4_tensor_matrix (fun _ : J => K)
      (fun i => jobs.foldl (fun N j => if i = j then M j * N else N) (A i)) := by
  induction jobs generalizing A with
  | nil => rfl
  | cons j jobs ih =>
    simp only [List.foldl_cons]
    rw [vp4_tensor_mul, ih]
    congr 1
    funext i
    by_cases h : i = j <;> simp [h]


/-- Adding saved register S lifts an A-oracle control set by its full product.
This is the entry formula for the larger query-model call. -/
theorem vp4_saved_oracleA {S R A I : Type} [Fintype S] [DecidableEq S]
    [DecidableEq R] [DecidableEq A] [DecidableEq I] [Fintype R]
    (C : Finset R) (O : Matrix (A × I) (A × I) ℂ) :
    let localM : Matrix (R × A × I) (R × A × I) ℂ := Matrix.of fun x y =>
      if x.1 = y.1 then if x.1 ∈ C then O x.2 y.2 else (1 : Matrix (A × I) (A × I) ℂ) x.2 y.2 else 0
    let bigM : Matrix ((S × R) × A × I) ((S × R) × A × I) ℂ := Matrix.of fun x y =>
      if x.1 = y.1 then if x.1 ∈ Finset.univ.product C then O x.2 y.2
        else (1 : Matrix (A × I) (A × I) ℂ) x.2 y.2 else 0
    Matrix.reindex (Equiv.prodAssoc S R (A × I)) (Equiv.prodAssoc S R (A × I)) bigM =
      (1 : Matrix S S ℂ) ⊗ₖ localM := by
  classical
  dsimp only
  ext ⟨s,r,a,i⟩ ⟨s',r',a',i'⟩
  by_cases hs : s = s' <;> by_cases hr : r = r' <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.ext_iff, hs, hr]

/-- For B-oracle controls, adjoining saved registers leaves the local control
on the local work/ancilla pair untouched. -/
theorem vp4_saved_oracleB {S R A I : Type} [DecidableEq S] [DecidableEq R]
    [DecidableEq A] [DecidableEq I]
    (C : Finset (R × A)) (O : Matrix I I ℂ) :
    let localM : Matrix (R × A × I) (R × A × I) ℂ := Matrix.of fun x y =>
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then if (x.1,x.2.1) ∈ C then O x.2.2 y.2.2
        else (1 : Matrix I I ℂ) x.2.2 y.2.2 else 0
    let bigM : Matrix ((S × R) × A × I) ((S × R) × A × I) ℂ := Matrix.of fun x y =>
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then if (x.1.2,x.2.1) ∈ C then O x.2.2 y.2.2
        else (1 : Matrix I I ℂ) x.2.2 y.2.2 else 0
    Matrix.reindex (Equiv.prodAssoc S R (A × I)) (Equiv.prodAssoc S R (A × I)) bigM =
      (1 : Matrix S S ℂ) ⊗ₖ localM := by
  classical
  dsimp only
  ext ⟨s,r,a,i⟩ ⟨s',r',a',i'⟩
  by_cases hs : s = s' <;> by_cases hr : r = r' <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.ext_iff, hs, hr]


theorem vp4_saved_gate_legal {S K : Type} [Fintype S] [DecidableEq S]
    [Fintype K] [DecidableEq K] (M : Matrix K K ℂ) (hM : M ∈ Matrix.unitaryGroup K ℂ) :
    ((1 : Matrix S S ℂ) ⊗ₖ M) ∈ Matrix.unitaryGroup (S × K) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  change Mᴴ * M = 1 at hM
  change ((1 : Matrix S S ℂ) ⊗ₖ M)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ M) = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hM, Matrix.one_kronecker_one]


/-- Serialize logical copies with one active slot into the query model's
work × block-ancilla × system register layout. -/
def vp4_physical_basis {J R A I : Type} [DecidableEq J] (j₀ : J) :
    (J → R × A × I) ≃
      (({i : J // i ≠ j₀} → R × A × I) × R) × A × I :=
  (vp4_expose (R × A × I) j₀).trans (Equiv.prodAssoc _ _ _).symm

theorem vp4_physical_basis_constant {J R A I : Type} [DecidableEq J]
    (j₀ : J) (r : R) (a : A) (i : I) :
    vp4_physical_basis j₀ (fun _ : J => (r,a,i)) = ((fun _ => (r,a,i),r),a,i) := rfl

/-- Move a logical copy to the shared physical port with a basis permutation. -/
def vp4_physical_swap {J R A I : Type} [DecidableEq J] (j₀ j : J) :
    Equiv.Perm ((({i : J // i ≠ j₀} → R × A × I) × R) × A × I) :=
  ((vp4_physical_basis j₀).symm.trans (vp4_piPerm (Equiv.swap j₀ j))).trans
    (vp4_physical_basis j₀)

theorem vp4_physical_swap_legal {J R A I : Type} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (j₀ j : J) [DecidableEq ({i : J // i ≠ j₀} → R × A × I)] :
    (vp4_physical_swap (R := R) (A := A) (I := I) j₀ j).permMatrix ℂ ∈
      Matrix.unitaryGroup ((({i : J // i ≠ j₀} → R × A × I) × R) × A × I) ℂ :=
  vp4_permutation_legal _


theorem vp4_fold_count {J K : Type} [DecidableEq J] [Fintype K] [DecidableEq K]
    (M : J → Matrix K K ℂ) (jobs : List J) (i : J) (A : Matrix K K ℂ) :
    jobs.foldl (fun N j => if i = j then M j * N else N) A =
      (M i) ^ jobs.count i * A := by
  induction jobs generalizing A with
  | nil => simp
  | cons j jobs ih =>
    simp only [List.foldl_cons]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, ih, List.count_cons_self, pow_succ, mul_assoc]
    · rw [if_neg h, ih]
      have hh : (j == i) = false := by simp [Ne.symm h]
      simp [List.count_cons, h, Ne.symm h, hh]

/-- Running each local circuit exactly once produces the exact tensor-product
matrix, in any order, from the joint identity. -/
theorem vp4_fold_all_copies {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (M : J → Matrix K K ℂ) (jobs : List J)
    (hd : jobs.Nodup) (hall : ∀ i, i ∈ jobs) :
    jobs.foldl (fun B j =>
      vp4_tensor_matrix (fun _ : J => K) (fun i => if i = j then M j else 1) * B) 1 =
      vp4_tensor_matrix (fun _ : J => K) M := by
  rw [← vp4_tensor_id (fun _ : J => K), vp4_fold_local]
  congr 1
  funext i
  rw [vp4_fold_count, List.count_eq_one_of_mem hd (hall i), pow_one, mul_one]


theorem vp4_fold_copy_output {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (M : J → Matrix K K ℂ) (jobs : List J)
    (hd : jobs.Nodup) (hall : ∀ i, i ∈ jobs)
    (start output : J → K) :
    (jobs.foldl (fun (B : Matrix (J → K) (J → K) ℂ) j =>
      vp4_tensor_matrix (fun _ : J => K) (fun i => if i = j then M j else 1) * B) 1)
      output start = ∏ j, M j (output j) (start j) := by
  rw [vp4_fold_all_copies M jobs hd hall]
  rfl


/-- In the actual work × ancilla × system ordering the swap-conjugated
shared-port matrix equals the desired single-copy tensor action. -/
theorem vp4_physical_swap_semantics {J R A I : Type} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (j₀ j : J) [DecidableEq ({i : J // i ≠ j₀} → R × A × I)]
    (M : Matrix (R × A × I) (R × A × I) ℂ) :
    let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
    let s := vp4_physical_swap (R := R) (A := A) (I := I) j₀ j
    let L : J → Matrix (R × A × I) (R × A × I) ℂ :=
      fun i => if i = j₀ then M else 1
    (s⁻¹).permMatrix ℂ * (Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => R × A × I) L) *
      s.permMatrix ℂ) =
      Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => R × A × I)
        (fun i => if i = j then M else 1)) := by
  dsimp only
  rw [vp4_perm_reindex]
  have he : (fun i : J => if Equiv.swap j₀ j i = j₀ then M else 1) =
      fun i => if i = j then M else 1 := by
    funext i
    have h : Equiv.swap j₀ j i = j₀ ↔ i = j := by
      constructor
      · intro hi
        exact (Equiv.swap j₀ j).injective (hi.trans (Equiv.swap_apply_right j₀ j).symm)
      · intro hi
        subst i
        exact Equiv.swap_apply_right j₀ j
    simp [h]
  rw [← he, ← vp4_tensor_reindex (Equiv.swap j₀ j) (fun i => if i = j₀ then M else 1)]
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, vp4_physical_swap,
    Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm]


/-- Connect a shared-port matrix characterized by the saved-register identity
to the split-register tensor semantics. Works for both oracle entry formulas. -/
theorem vp4_physical_port_semantics {J R A I : Type} [Fintype J] [DecidableEq J]
    [DecidableEq R] [DecidableEq A] [DecidableEq I] (j₀ : J)
    [DecidableEq ({i : J // i ≠ j₀} → R × A × I)]
    (M : Matrix (R × A × I) (R × A × I) ℂ)
    (G : Matrix ((({i : J // i ≠ j₀} → R × A × I) × R) × A × I)
      ((({i : J // i ≠ j₀} → R × A × I) × R) × A × I) ℂ)
    (hG : Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) G =
      (1 : Matrix ({i : J // i ≠ j₀} → R × A × I)
        ({i : J // i ≠ j₀} → R × A × I) ℂ) ⊗ₖ M) :
    let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
    G = Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => R × A × I)
      (fun i => if i = j₀ then M else 1)) := by
  dsimp only
  apply (Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)).injective
  rw [hG]
  refine (vp4_expose_tensor j₀ M).symm.trans ?_
  ext ⟨s,r,a,i⟩ ⟨s',r',a',i'⟩
  rfl


section CircuitCompile
variable {D E X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def vp4_run (eval : D → Matrix X X ℂ) (steps : List D) : Matrix X X ℂ :=
  steps.foldl (fun acc s => eval s * acc) 1

theorem vp4_run_acc (eval : D → Matrix X X ℂ) (steps : List D) (B : Matrix X X ℂ) :
    steps.foldl (fun acc s => eval s * acc) B = vp4_run eval steps * B := by
  have h (C : Matrix X X ℂ) :
      steps.foldl (fun acc s => eval s * acc) (C * B) =
        steps.foldl (fun acc s => eval s * acc) C * B := by
    induction steps generalizing C with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.foldl_cons]
      rw [← mul_assoc, ih]
  simpa [vp4_run] using h 1

theorem vp4_run_append (eval : D → Matrix X X ℂ) (a b : List D) :
    vp4_run eval (a ++ b) = vp4_run eval b * vp4_run eval a := by
  conv_lhs => unfold vp4_run; rw [List.foldl_append]
  exact vp4_run_acc eval b _

theorem vp4_run_map (eval : D → Matrix X X ℂ) (ev' : E → Matrix Y Y ℂ)
    (F : Matrix X X ℂ →* Matrix Y Y ℂ) (lift : D → E)
    (h : ∀ s, ev' (lift s) = F (eval s)) (steps : List D) :
    vp4_run ev' (steps.map lift) = F (vp4_run eval steps) := by
  have ha (B : Matrix X X ℂ) :
      (steps.map lift).foldl (fun acc s => ev' s * acc) (F B) =
        F (steps.foldl (fun acc s => eval s * acc) B) := by
    induction steps generalizing B with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, List.foldl_cons, h, ← map_mul, ih]
  simpa only [vp4_run, map_one] using ha 1

/-- Swap before and after each complete local circuit, not before and after every query. -/
def vp4_route (pre post : E) (lift : D → E) (steps : List D) : List E :=
  ([pre] ++ steps.map lift) ++ [post]

theorem vp4_route_eval (eval : D → Matrix X X ℂ) (ev' : E → Matrix Y Y ℂ)
    (F : Matrix X X ℂ →* Matrix Y Y ℂ) (lift : D → E)
    (h : ∀ s, ev' (lift s) = F (eval s)) (steps : List D) (pre post : E) :
    vp4_run ev' (vp4_route pre post lift steps) =
      ev' post * (F (vp4_run eval steps) * ev' pre) := by
  simp only [vp4_route, vp4_run_append, vp4_run_map eval ev' F lift h]
  simp [vp4_run]

theorem vp4_route_count (p : D → Bool) (q : E → Bool) (lift : D → E)
    (h : ∀ s, q (lift s) = p s) (pre post : E)
    (hp : q pre = false) (hq : q post = false) (steps : List D) :
    (vp4_route pre post lift steps).countP q = steps.countP p := by
  have hc : (steps.map lift).countP q = steps.countP p := by
    induction steps with
    | nil => rfl
    | cons s ss ih => simp [List.countP_cons, h, ih]
  simp [vp4_route, List.countP_append, hp, hq, hc]

theorem vp4_route_legal (P : D → Prop) (Q : E → Prop)
    (lift : D → E) (h : ∀ s, P s → Q (lift s)) (pre post : E)
    (hp : Q pre) (hq : Q post) (steps : List D) (hs : ∀ s ∈ steps, P s) :
    ∀ e ∈ vp4_route pre post lift steps, Q e := by
  intro e he
  simp only [vp4_route, List.mem_append, List.mem_singleton, List.mem_map] at he
  rcases he with (rfl | ⟨s, hs', rfl⟩) | rfl
  · exact hp
  · exact h _ (hs _ hs')
  · exact hq

theorem vp4_run_flatten {J : Type} (eval : D → Matrix X X ℂ)
    (job : J → List D) (order : List J) :
    vp4_run eval (order.flatMap job) =
      order.foldl (fun B j => vp4_run eval (job j) * B) 1 := by
  have ha (B : Matrix X X ℂ) :
      (order.flatMap job).foldl (fun acc s => eval s * acc) B =
        order.foldl (fun C j => vp4_run eval (job j) * C) B := by
    induction order generalizing B with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, vp4_run_acc eval (job j)]
      exact ih _
  exact ha 1

theorem vp4_flatten_count {J : Type} (q : D → Bool)
    (job : J → List D) (order : List J) :
    (order.flatMap job).countP q = (order.map fun j => (job j).countP q).sum := by
  induction order with
  | nil => rfl
  | cons j js ih => simp [List.countP_append, ih]

theorem vp4_routes_legal {J : Type} (P : D → Prop) (Q : E → Prop)
    (lift : D → E) (valid : ∀ s, P s → Q (lift s))
    (pre post : J → E) (hp : ∀ j, Q (pre j)) (hq : ∀ j, Q (post j))
    (c : J → List D) (hc : ∀ j s, s ∈ c j → P s) (order : List J) :
    ∀ e ∈ order.flatMap (fun j => vp4_route (pre j) (post j) lift (c j)), Q e := by
  intro e he
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
  exact vp4_route_legal P Q lift valid _ _ (hp j) (hq j) _ (hc j) e hj

theorem vp4_routes_two_counts {J : Type} (pa pb : D → Bool) (qa qb : E → Bool)
    (lift : D → E) (ha : ∀ s, qa (lift s) = pa s) (hb : ∀ s, qb (lift s) = pb s)
    (pre post : J → E)
    (hquiet : ∀ j, qa (pre j) = false ∧ qb (pre j) = false ∧
      qa (post j) = false ∧ qb (post j) = false)
    (c : J → List D) (order : List J) :
    let all := order.flatMap (fun j => vp4_route (pre j) (post j) lift (c j))
    all.countP qa = (order.map fun j => (c j).countP pa).sum ∧
    all.countP qb = (order.map fun j => (c j).countP pb).sum := by
  dsimp only
  constructor
  · rw [vp4_flatten_count]
    congr 1
    exact List.map_congr_left (fun j _ => vp4_route_count pa qa lift ha _ _
      (hquiet j).1 (hquiet j).2.2.1 _)
  · rw [vp4_flatten_count]
    congr 1
    exact List.map_congr_left (fun j _ => vp4_route_count pb qb lift hb _ _
      (hquiet j).2.1 (hquiet j).2.2.2 _)

end CircuitCompile

section SharedPort
variable {J R A I D E : Type} [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
local notation "L" => (R × A × I)
local notation "W" j => ((({i : J // i ≠ j} → R × A × I) × R) × A × I)

/-- The shared physical port embeds local operators multiplicatively. -/
def vp4_portHom (j₀ : J)
    [DecidableEq ({i : J // i ≠ j₀} → R × A × I)] : Matrix L L ℂ →* Matrix (W j₀) (W j₀) ℂ where
  toFun M :=
    let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
    Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => L) (fun i => if i = j₀ then M else 1))
  map_one' := by
    simp only [ite_self, vp4_tensor_id]
    exact map_one (Matrix.reindexAlgEquiv ℂ ℂ _)
  map_mul' M N := by
    let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
    let F := Matrix.reindexAlgEquiv ℂ ℂ b
    change F (vp4_tensor_matrix (fun _ : J => L) (fun i => if i = j₀ then M * N else 1)) =
      F (vp4_tensor_matrix (fun _ : J => L) (fun i => if i = j₀ then M else 1)) *
      F (vp4_tensor_matrix (fun _ : J => L) (fun i => if i = j₀ then N else 1))
    rw [← map_mul, vp4_tensor_mul]
    apply congrArg (fun ms : J → Matrix L L ℂ => F (vp4_tensor_matrix (fun _ : J => L) ms))
    funext i
    by_cases h : i = j₀ <;> simp [h]

/-- The routed copy list has the same two independent query counts as the
local circuits, and its full evaluation yields the joint tensor operator.
The QStep instantiation must still discharge the stated per-step hypotheses. -/
theorem vp4_compile_shared_port (j₀ : J)
    [DecidableEq ({i : J // i ≠ j₀} → R × A × I)]
    (ev : D → Matrix L L ℂ) (ev' : E → Matrix (W j₀) (W j₀) ℂ)
    (pa pb : D → Bool) (qa qb : E → Bool)
    (lift : D → E) (pre post : J → E) (c : J → List D) (order : List J)
    (hd : order.Nodup) (hall : ∀ i, i ∈ order)
    (hM : ∀ s, ev' (lift s) = vp4_portHom j₀ (ev s))
    (ha : ∀ s, qa (lift s) = pa s) (hb : ∀ s, qb (lift s) = pb s)
    (hquiet : ∀ j, qa (pre j) = false ∧ qb (pre j) = false ∧
      qa (post j) = false ∧ qb (post j) = false)
    (hpre : ∀ j, ev' (pre j) =
      (vp4_physical_swap (R := R) (A := A) (I := I) j₀ j).permMatrix ℂ)
    (hpost : ∀ j, ev' (post j) =
      ((vp4_physical_swap (R := R) (A := A) (I := I) j₀ j)⁻¹).permMatrix ℂ) :
    let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
    let all := order.flatMap (fun j => vp4_route (pre j) (post j) lift (c j))
    vp4_run ev' all =
      Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => L) (fun j => vp4_run ev (c j))) ∧
    all.countP qa = (order.map fun j => (c j).countP pa).sum ∧
    all.countP qb = (order.map fun j => (c j).countP pb).sum := by
  dsimp only
  let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
  let F := Matrix.reindexAlgEquiv ℂ ℂ b
  let T (j : J) := vp4_tensor_matrix (fun _ : J => L)
    (fun i => if i = j then vp4_run ev (c j) else 1)
  have hj (j : J) : vp4_run ev' (vp4_route (pre j) (post j) lift (c j)) = F (T j) := by
    rw [vp4_route_eval ev ev' _ lift hM, hpre, hpost]
    exact vp4_physical_swap_semantics j₀ j (vp4_run ev (c j))
  have hf (l : List J) (B : Matrix (J → L) (J → L) ℂ) :
      l.foldl (fun C j => vp4_run ev' (vp4_route (pre j) (post j) lift (c j)) * C) (F B) =
        F (l.foldl (fun C j => T j * C) B) := by
    induction l generalizing B with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldl_cons]
      rw [hj j, ← map_mul]
      exact ih _
  refine ⟨?_, vp4_routes_two_counts pa pb qa qb lift ha hb pre post hquiet c order⟩
  rw [vp4_run_flatten, ← show F 1 = 1 from map_one F, hf]
  exact congrArg F (vp4_fold_all_copies (fun j => vp4_run ev (c j)) order hd hall)

end SharedPort

section PlatformForm
variable {S R A I : Type}
  [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- Finset control for the B oracle on the physical work and ancilla. -/
def vp4_liftB (C : Finset (R × A)) : Finset ((S × R) × A) :=
  Finset.univ.filter fun z => (z.1.2,z.2) ∈ C

theorem vp4_mem_liftB (C : Finset (R × A)) (s : S) (r : R) (a : A) :
    ((s,r),a) ∈ vp4_liftB C ↔ (r,a) ∈ C := by
  simp [vp4_liftB]

def vp4_liftGate (M : Matrix (R × A × I) (R × A × I) ℂ) :
    Matrix ((S × R) × A × I) ((S × R) × A × I) ℂ :=
  let e := (Equiv.prodAssoc S R (A × I)).symm
  Matrix.reindex e e ((1 : Matrix S S ℂ) ⊗ₖ M)

theorem vp4_liftGate_entries (M : Matrix (R × A × I) (R × A × I) ℂ)
    (x y : (S × R) × A × I) :
    vp4_liftGate M x y = if x.1.1 = y.1.1 then M (x.1.2,x.2) (y.1.2,y.2) else 0 := by
  rcases x with ⟨⟨s,r⟩,a,i⟩
  rcases y with ⟨⟨t,u⟩,b,j⟩
  by_cases h : s = t <;> simp [vp4_liftGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, h]

theorem vp4_liftGate_legal (M : Matrix (R × A × I) (R × A × I) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (R × A × I) ℂ) :
    vp4_liftGate (S := S) M ∈ Matrix.unitaryGroup ((S × R) × A × I) ℂ := by
  let F := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc S R (A × I)).symm
  let N := (1 : Matrix S S ℂ) ⊗ₖ M
  have hn := vp4_saved_gate_legal (S := S) M hM
  rw [Matrix.mem_unitaryGroup_iff'] at hn ⊢
  change F (star N) * F N = 1
  change star N * N = 1 at hn
  rw [← map_mul, hn, map_one]

end PlatformForm

section PortInterface
variable {J R A I : Type} [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

theorem vp4_port_of_saved (j₀ : J)
    [DecidableEq ({i : J // i ≠ j₀} → R × A × I)]
    (M : Matrix (R × A × I) (R × A × I) ℂ)
    (G : Matrix ((({i : J // i ≠ j₀} → R × A × I) × R) × A × I)
      ((({i : J // i ≠ j₀} → R × A × I) × R) × A × I) ℂ)
    (h : Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) G =
      (1 : Matrix ({i : J // i ≠ j₀} → R × A × I)
        ({i : J // i ≠ j₀} → R × A × I) ℂ) ⊗ₖ M) :
    G = vp4_portHom j₀ M := by
  exact vp4_physical_port_semantics j₀ M G h

theorem vp4_port_gate (j₀ : J) [DecidableEq ({i : J // i ≠ j₀} → R × A × I)]
    (M : Matrix (R × A × I) (R × A × I) ℂ) :
    vp4_liftGate (S := {i : J // i ≠ j₀} → R × A × I) M = vp4_portHom j₀ M := by
  apply vp4_port_of_saved
  let e := Equiv.prodAssoc ({i : J // i ≠ j₀} → R × A × I) R (A × I)
  exact (Matrix.reindex (α := ℂ) e e).apply_symm_apply _

theorem vp4_routed_amplitude (j₀ : J)
    (localEval : J → Matrix (R × A × I) (R × A × I) ℂ)
    (r : R) (a : A) (i : I) (out : J → R × A × I) :
    let b := vp4_physical_basis (R := R) (A := A) (I := I) j₀
    Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => R × A × I) localEval)
      (b out) ((fun _ => (r,a,i),r),a,i) =
        ∏ j, localEval j (out j) (r,a,i) := by
  dsimp only
  rw [← vp4_physical_basis_constant (J := J) j₀ r a i]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, vp4_tensor_matrix]

end PortInterface
end
end T4Route

open T4Route

namespace T4Sample
open T4Eq122











open Matrix
set_option autoImplicit false
noncomputable section

def vp_bd {K h : Type} [DecidableEq K] (M : K → Matrix h h ℂ) :
    Matrix (K × h) (K × h) ℂ := Matrix.of fun p q =>
  if p.1 = q.1 then M p.1 p.2 q.2 else 0

theorem vp_bd_mul {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    (A B : K → Matrix h h ℂ) :
    vp_bd A * vp_bd B = vp_bd (fun k => A k * B k) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [vp_bd, Matrix.of_apply, Matrix.mul_apply, Prod.fst, Prod.snd]
  by_cases hij : i = j
  · subst j
    simp [ite_mul, mul_ite, eq_comm (a := i)]
  · simp [ite_mul, mul_ite, eq_comm (a := i), hij, Ne.symm hij]

theorem vp_bd_one {K h : Type} [DecidableEq K] [DecidableEq h] :
    vp_bd (fun _ : K => (1 : Matrix h h ℂ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [vp_bd, Matrix.one_apply, Prod.ext_iff, ite_and]

theorem vp_bd_star {K h : Type} [DecidableEq K] (A : K → Matrix h h ℂ) :
    (vp_bd A)ᴴ = vp_bd (fun k => (A k)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i=j
  · subst j; simp [vp_bd, Matrix.conjTranspose_apply]
  · simp [vp_bd, Matrix.conjTranspose_apply, hij, Ne.symm hij]


/-- One expensive reflection independent of sign; the two free reflections
are controlled on opposite signs, selecting either order of multiplication. -/
theorem vp4_signed_reflection_layer {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (active negative : K → Bool)
    (hp : P.IsHermitian) (hq : Q.IsHermitian) :
    let L := vp_bd (fun k => if active k && negative k then P else 1)
    let C := vp_bd (fun k => if active k then Q else 1)
    let R := vp_bd (fun k => if active k && !negative k then P else 1)
    R * (C * L) =
      vp_bd (fun k => if active k then (if negative k then (P*Q)ᴴ else P*Q) else 1) := by
  dsimp only
  rw [vp_bd_mul, vp_bd_mul]
  congr 1
  funext k
  cases hA : active k <;> cases hN : negative k <;>
    simp [hA, hN, Matrix.conjTranspose_mul, hp.eq, hq.eq]

/-- A fixed diagonal selection is sufficient to gate a conjugated reflection
without conditional branching of the expensive operator itself. -/
theorem vp4_signed_mask_conjugation {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (U D : Matrix H H ℂ) (hU : Uᴴ*U = 1) (active : K → Bool) :
    (vp_bd (fun _ : K => U))ᴴ * (vp_bd (fun k => if active k then D else 1) *
      vp_bd (fun _ : K => U)) =
      vp_bd (fun k => if active k then Uᴴ * (D*U) else 1) := by
  rw [vp_bd_star, vp_bd_mul, vp_bd_mul]
  congr 1
  funext k
  cases h : active k <;> simp [h,hU]

def vp4_layers {K H : Type} [Fintype H] [DecidableEq H]
    (dist : K → ℕ) (W : K → Matrix H H ℂ) (n : ℕ) (k : K) : Matrix H H ℂ :=
  (List.range n).foldl (fun A j => (if j < dist k then W k else 1) * A) 1

/-- Choose the maximum layer count once, then implement different signed
powers by labels. Padding leaves the smaller branch operators unchanged. -/
theorem vp4_layers_padded {K H : Type} [Fintype H] [DecidableEq H]
    (dist : K → ℕ) (W : K → Matrix H H ℂ) (n : ℕ) (k : K) :
    vp4_layers dist W n k = (W k)^min n (dist k) := by
  induction n with
  | zero => simp [vp4_layers]
  | succ n ih =>
    unfold vp4_layers at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    by_cases hs : n < dist k
    · rw [if_pos hs, min_eq_left (by omega : n+1 ≤ dist k),
        min_eq_left (by omega : n ≤ dist k), pow_succ']
    · rw [if_neg hs, one_mul, min_eq_right (by omega : dist k ≤ n+1),
        min_eq_right (by omega : dist k ≤ n)]



theorem vp4_bd_fold {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (f : ℕ → K → Matrix H H ℂ) (l : List ℕ) (A : K → Matrix H H ℂ) :
    l.foldl (fun B j => vp_bd (f j) * B) (vp_bd A) =
      vp_bd (fun k => l.foldl (fun B j => f j k * B) (A k)) := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih => simp only [List.foldl_cons, vp_bd_mul, ih]

theorem vp4_bd_signed_program {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (negative : K → Bool) (dist : K → ℕ)
    (hp : P.IsHermitian) (hq : Q.IsHermitian) (n : ℕ) :
    let p (j : ℕ) (k : K) := decide (j < dist k)
    let layer (j : ℕ) :=
      vp_bd (fun k => if p j k && !negative k then P else 1) *
        (vp_bd (fun k => if p j k then Q else 1) *
          vp_bd (fun k => if p j k && negative k then P else 1))
    (List.range n).foldl (fun A j => layer j * A) 1 =
      vp_bd (fun k => (if negative k then (P*Q)ᴴ else P*Q)^min n (dist k)) := by
  dsimp only
  simp only [vp4_signed_reflection_layer P Q _ _ hp hq]
  rw [← vp_bd_one, vp4_bd_fold]
  apply congrArg vp_bd
  funext k
  simpa only [vp4_layers, decide_eq_true_eq] using vp4_layers_padded dist (fun k => if negative k then (P*Q)ᴴ else P*Q) n k


/-- The label-dependent masks only apply fixed unitary gates. -/
theorem vp4_conditional_unitary {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (P : Matrix H H ℂ) (hP : Pᴴ*P=1) (enabled : K → Bool) :
    let G := vp_bd (fun k => if enabled k then P else 1)
    Gᴴ*G = 1 := by
  dsimp only
  rw [vp_bd_star, vp_bd_mul, ← vp_bd_one]
  apply congrArg vp_bd
  funext k
  cases h : enabled k <;> simp [h,hP]

/-- The actual signed layer can be grouped around one forward and one
adjoint oracle on the augmented register, with a fixed gate in between. -/
theorem vp4_signed_layer_via_conjugate {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (P U D : Matrix H H ℂ) (hU : Uᴴ*U=1) (hp : P.IsHermitian)
    (hQ : (Uᴴ*(D*U)).IsHermitian) (active negative : K → Bool) :
    let L := vp_bd (fun k => if active k && negative k then P else 1)
    let C := vp_bd (fun k => if active k then D else 1)
    let R := vp_bd (fun k => if active k && !negative k then P else 1)
    let U' := vp_bd (fun _ : K => U)
    let W := P * (Uᴴ * (D*U))
    R * ((U')ᴴ * (C * U') * L) =
      vp_bd (fun k => if active k then (if negative k then Wᴴ else W) else 1) := by
  dsimp only
  rw [vp4_signed_mask_conjugation U D hU]
  exact vp4_signed_reflection_layer P _ active negative hp hQ


/-- Independently of the number of labels, each physical layer uses two
calls per oracle; flattening preserves both counts. -/
theorem vp4_signed_counts {T : Type} (callA callB : T → Bool)
    (layer : ℕ → List T) (n : ℕ)
    (h : ∀ j < n, (layer j).countP callA = 2 ∧ (layer j).countP callB = 2) :
    ((List.range n).flatMap layer).countP callA = 2*n ∧
      ((List.range n).flatMap layer).countP callB = 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlast := h n (by omega)
    have hpre := ih (fun j hj => h j (by omega))
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append]
    omega

/-- Concrete chunks may be substituted into each abstract matrix layer. -/
theorem vp4_signed_replace {T M : Type} [Monoid M]
    (step : T → M) (layer : ℕ → List T) (op : ℕ → M) (n : ℕ)
    (h : ∀ j < n, ∀ A, (layer j).foldl (fun B s => step s * B) A = op j * A) (init : M) :
    ((List.range n).flatMap layer).foldl (fun A s => step s * A) init =
      (List.range n).foldl (fun A j => op j * A) init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.foldl_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil]
    rw [h n (by omega), ih (fun j hj => h j (by omega))]


def vp4_labelDistance (m : ℕ) (k : Fin (2*m+1)) : ℕ :=
  if k.val < m then m-k.val else k.val-m

theorem vp4_labelDistance_bound (m : ℕ) (k : Fin (2*m+1)) :
    vp4_labelDistance m k ≤ m := by
  have hk := k.isLt
  unfold vp4_labelDistance
  split <;> omega

theorem vp4_labelDistance_signed (m : ℕ) (k : Fin (2*m+1)) :
    (k.val : ℤ) - (m : ℤ) =
      if k.val < m then -((vp4_labelDistance m k : ℕ) : ℤ) else (vp4_labelDistance m k : ℤ) := by
  unfold vp4_labelDistance
  split <;> omega


theorem vp4_masked_base_hermitian {H : Type} [Fintype H]
    (U D : Matrix H H ℂ) (hD : D.IsHermitian) :
    (Uᴴ*(D*U)).IsHermitian := by
  change (Uᴴ*(D*U))ᴴ = _
  simp [Matrix.conjTranspose_mul, hD.eq, Matrix.mul_assoc]

/-- The asymmetric order is controlled solely by the label; each branch
selects a signed power with no extra calls beyond the maximum distance. -/
theorem vp4_final_signed_branches {H : Type}
    [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (hp : P.IsHermitian) (hq : Q.IsHermitian) (m : ℕ) :
    let neg (k : Fin (2*m+1)) := decide (k.val < m)
    let dist := vp4_labelDistance m
    let p (j : ℕ) (k : Fin (2*m+1)) := decide (j < dist k)
    let layer (j : ℕ) :=
      vp_bd (fun k => if p j k && !neg k then P else 1) *
        (vp_bd (fun k => if p j k then Q else 1) *
          vp_bd (fun k => if p j k && neg k then P else 1))
    (List.range m).foldl (fun A j => layer j * A) 1 =
      vp_bd (fun k => if k.val < m then ((P*Q)ᴴ)^(m-k.val) else (P*Q)^(k.val-m)) := by
  dsimp only
  rw [vp4_bd_signed_program P Q _ _ hp hq m]
  apply congrArg vp_bd
  funext k
  rw [min_eq_right (vp4_labelDistance_bound m k)]
  by_cases h : k.val < m <;> simp [h,vp4_labelDistance]


open Matrix
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

/-- A fixed register preparation can be chosen with any specified unit column. -/
theorem vp4_column_extension {K : Type} [Fintype K] [DecidableEq K]
    (k₀ : K) (v : EuclideanSpace ℂ K) (hv : ‖v‖ = 1) :
    ∃ U : Matrix K K ℂ, Uᴴ * U = 1 ∧ ∀ i, U i k₀ = v i := by
  classical
  let S : Set K := {k₀}
  have hOr : Orthonormal ℂ (S.domRestrict (fun _ : K => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨B,hB⟩ := hOr.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℂ (EuclideanSpace ℂ K) = Fintype.card K by
      exact finrank_euclideanSpace)
  let U : Matrix K K ℂ := Matrix.of fun i j => B j i
  refine ⟨U, ?_, fun i => congrArg (fun z : EuclideanSpace ℂ K => z i) (hB k₀ (by simp [S]))⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k, star (B i k) * B j k) = _
  rw [show (∑ k, star (B i k) * B j k) = inner ℂ (B i) (B j) by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)]
  exact orthonormal_iff_ite.mp B.orthonormal i j

/-- Compression on the initial work label after preparing the uniform work state:
the compressed block is the arithmetic mean of the controlled blocks. -/
theorem vp4_uniform_compression {K H : Type} [Fintype K] [DecidableEq K]
    [Fintype H] [DecidableEq H] (k₀ : K) (U : Matrix K K ℂ)
    (M : K → Matrix H H ℂ) (c : ℂ) (hU : ∀ k, U k k₀ = c) (i j : H) :
    let L : Matrix (K × H) (K × H) ℂ := Matrix.of fun p q =>
      U p.1 q.1 * (if p.2 = q.2 then 1 else 0)
    let D : Matrix (K × H) (K × H) ℂ := Matrix.of fun p q =>
      if p.1 = q.1 then M p.1 p.2 q.2 else 0
    (Lᴴ * (D * L)) (k₀,i) (k₀,j) = (star c * c) * ∑ k, M k i j := by
  classical
  dsimp only
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.of_apply, Prod.fst, Prod.snd, hU]
  simp [apply_ite, map_zero, star_mul, mul_ite, ite_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Uniform coefficients are achieved by a unitary independent of the instance. -/
theorem vp4_uniform_unitary {K : Type} [Fintype K] [DecidableEq K] (k₀ : K) :
    ∃ U : Matrix K K ℂ, Uᴴ * U = 1 ∧
      ∀ i, U i k₀ = ((Real.sqrt (Fintype.card K : ℝ))⁻¹ : ℝ) := by
  letI : Nonempty K := ⟨k₀⟩
  let d : ℝ := Fintype.card K
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  let c : ℝ := (Real.sqrt d)⁻¹
  let v : EuclideanSpace ℂ K := WithLp.toLp 2 (fun _ : K => (c : ℂ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcs : d * c ^ 2 = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change √(∑ _ : K, ‖(c : ℂ)‖ ^ 2) = 1
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change √(d * c ^ 2) = 1
    rw [hcs, Real.sqrt_one]
  exact vp4_column_extension k₀ v hv


open scoped Kronecker
/-- The work preparation tensor the system identity is a legal fixed gate. -/
theorem vp4_lift_unitary {K H : Type} [Fintype K] [DecidableEq K]
    [Fintype H] [DecidableEq H] (U : Matrix K K ℂ) (h : Uᴴ * U = 1) :
    let L := U ⊗ₖ (1 : Matrix H H ℂ)
    Lᴴ * L = 1 ∧ L * Lᴴ = 1 := by
  dsimp only
  have hL : (U ⊗ₖ (1 : Matrix H H ℂ))ᴴ * (U ⊗ₖ (1 : Matrix H H ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, h, one_mul, Matrix.one_kronecker_one]
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

/-- Any nonempty finite work type may be placed in the query model with the desired label at zero. -/
theorem vp4_zero_reindex {K : Type} [Fintype K] (k₀ : K) :
    ∃ (work : ℕ) (e : K ≃ Fin (work + 1)), e k₀ = 0 := by
  classical
  letI : Nonempty K := ⟨k₀⟩
  let work := Fintype.card K - 1
  have hp : 0 < Fintype.card K := Fintype.card_pos
  have hcard : Fintype.card K = work + 1 := by dsimp [work]; omega
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨work, e.trans (Equiv.swap (e k₀) 0), by simp⟩


/-- One fixed preparation and its adjoint give the normalized LCU block. -/
theorem vp4_lcu_block {K H : Type} [Fintype K] [DecidableEq K]
    [Fintype H] [DecidableEq H] (k₀ : K) :
    ∃ L : Matrix (K × H) (K × H) ℂ, Lᴴ * L = 1 ∧ L * Lᴴ = 1 ∧
      ∀ (M : K → Matrix H H ℂ) (i j : H),
        let D : Matrix (K × H) (K × H) ℂ := Matrix.of fun p q =>
          if p.1 = q.1 then M p.1 p.2 q.2 else 0
        (Lᴴ * (D * L)) (k₀,i) (k₀,j) =
          (Fintype.card K : ℂ)⁻¹ * ∑ k, M k i j := by
  letI : Nonempty K := ⟨k₀⟩
  obtain ⟨U,hU,hu⟩ := vp4_uniform_unitary k₀
  refine ⟨U ⊗ₖ (1 : Matrix H H ℂ), (vp4_lift_unitary U hU).1,
    (vp4_lift_unitary U hU).2, ?_⟩
  intro M i j
  have hL : U ⊗ₖ (1 : Matrix H H ℂ) = Matrix.of (fun (p q : K × H) =>
      U p.1 q.1 * (if p.2 = q.2 then 1 else 0)) := by
    ext p q
    cases p
    cases q
    simp [Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply]
  rw [hL]
  dsimp only
  rw [vp4_uniform_compression k₀ U M _ hu i j]
  congr 1
  let d : ℝ := Fintype.card K
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hs : (√d)⁻¹ * (√d)⁻¹ = d⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd]
  change star (((√d)⁻¹ : ℝ) : ℂ) * (((√d)⁻¹ : ℝ) : ℂ) =
    (Fintype.card K : ℂ)⁻¹
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hs]
  simp [d]


def vp4_tagged_layer {H : Type} [DecidableEq H]
    (P U D : Matrix H H ℂ) (m j : ℕ) :
    List (Matrix (Fin (2*m+1) × H) (Fin (2*m+1) × H) ℂ) :=
  let active (k : Fin (2*m+1)) := decide (j < vp4_labelDistance m k)
  let negative (k : Fin (2*m+1)) := decide (k.val < m)
  let L := vp_bd (fun k => if active k && negative k then P else 1)
  let C := vp_bd (fun k => if active k then D else 1)
  let R := vp_bd (fun k => if active k && !negative k then P else 1)
  let V := vp_bd (fun _ : Fin (2*m+1) => U)
  [L, V, C, Vᴴ, R]

theorem vp4_tagged_layer_fold {H : Type} [Fintype H] [DecidableEq H]
    (P U D : Matrix H H ℂ) (hU : Uᴴ*U=1) (m j : ℕ)
    (A : Matrix (Fin (2*m+1) × H) (Fin (2*m+1) × H) ℂ) :
    let active (k : Fin (2*m+1)) := decide (j < vp4_labelDistance m k)
    let negative (k : Fin (2*m+1)) := decide (k.val < m)
    let Q := Uᴴ*(D*U)
    let L := vp_bd (fun k => if active k && negative k then P else 1)
    let C := vp_bd (fun k => if active k then Q else 1)
    let R := vp_bd (fun k => if active k && !negative k then P else 1)
    (vp4_tagged_layer P U D m j).foldl (fun acc s => s * acc) A =
      (R*(C*L))*A := by
  dsimp only [vp4_tagged_layer]
  rw [← vp4_signed_mask_conjugation U D hU]
  simp only [List.foldl_cons, List.foldl_nil, mul_assoc]

theorem vp4_tagged_program {H : Type} [Fintype H] [DecidableEq H]
    (P U D : Matrix H H ℂ) (hU : Uᴴ*U=1) (hp : P.IsHermitian) (hd : D.IsHermitian) (m : ℕ) :
    let W := P*(Uᴴ*(D*U))
    ((List.range m).flatMap (vp4_tagged_layer P U D m)).foldl (fun acc s => s * acc) 1 =
      vp_bd (fun k : Fin (2*m+1) =>
        if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m)) := by
  dsimp only
  let op (j : ℕ) :=
    vp_bd (fun k : Fin (2*m+1) =>
      if decide (j < vp4_labelDistance m k) && !decide (k.val < m) then P else 1) *
    (vp_bd (fun k => if j < vp4_labelDistance m k then Uᴴ*(D*U) else 1) *
      vp_bd (fun k => if decide (j < vp4_labelDistance m k) && decide (k.val < m) then P else 1))
  have hh (j : ℕ) (A : Matrix (Fin (2*m+1) × H) (Fin (2*m+1) × H) ℂ) :
      (vp4_tagged_layer P U D m j).foldl (fun acc s => s * acc) A = op j * A := by
    simpa only [op, decide_eq_true_eq] using vp4_tagged_layer_fold P U D hU m j A
  change ((List.range m).flatMap (vp4_tagged_layer P U D m)).foldl (fun A s => id s * A) 1 = _
  rw [vp4_signed_replace id (vp4_tagged_layer P U D m) op m (fun j _ A => hh j A) 1]
  simpa only [op, decide_eq_true_eq] using
    vp4_final_signed_branches P (Uᴴ*(D*U)) hp (vp4_masked_base_hermitian U D hd) m


/-- Fixed uniform label preparation/compression makes the branch average
exact, without instance-dependent label preparation. -/
theorem vp4_tagged_dirichlet_compression {H : Type} [Fintype H] [DecidableEq H]
    (m : ℕ) :
    let K := Fin (2*m+1)
    ∃ L : Matrix (K × H) (K × H) ℂ, Lᴴ*L=1 ∧ L*Lᴴ=1 ∧
      ∀ (P U D : Matrix H H ℂ), Uᴴ*U=1 → P.IsHermitian → D.IsHermitian →
        ∀ i j : H,
          let W := P*(Uᴴ*(D*U))
          let V := ((List.range m).flatMap (vp4_tagged_layer P U D m)).foldl
            (fun acc s => s * acc) 1
          (Lᴴ*(V*L)) ((0:K),i) ((0:K),j) =
            ((2*m+1 : ℕ) : ℂ)⁻¹ * ∑ k : K,
              (if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m)) i j := by
  dsimp only
  obtain ⟨L,hL,hLa,hmean⟩ := vp4_lcu_block (H := H) (0 : Fin (2*m+1))
  refine ⟨L,hL,hLa,?_⟩
  intro P U D hU hp hd i j
  rw [vp4_tagged_program P U D hU hp hd]
  simpa [vp_bd] using hmean
    (fun k => if k.val < m then ((P*(Uᴴ*(D*U)))ᴴ)^(m-k.val) else (P*(Uᴴ*(D*U)))^(k.val-m)) i j



open BeyondKappaQLS

section

variable {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
  [DecidableEq R] [DecidableEq a] [DecidableEq I]

theorem vp4_callA (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (adj : Bool) (C : Finset R) :
    (QStep.callA adj C).toMatrix OA Ob =
      vp_bd (fun i => if i ∈ C then adjIf adj OA else 1) := by
  ext p q
  by_cases hc : p.1 ∈ C <;> simp [QStep.toMatrix, vp_bd, hc]

theorem vp4_callB (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (adj : Bool) (C : Finset R) :
    (QStep.callB adj (C.product (Finset.univ : Finset a))).toMatrix OA Ob =
      vp_bd (fun i => if i ∈ C then vp_bd (fun _ : a => adjIf adj Ob) else 1) := by
  ext ⟨i,j,k⟩ ⟨i',j',k'⟩
  by_cases hi : i = i'
  · subst i'
    by_cases hj : j = j' <;> by_cases hc : i ∈ C <;>
      simp [QStep.toMatrix, vp_bd, hj, hc, Matrix.one_apply, Prod.ext_iff]
  · simp [QStep.toMatrix, vp_bd, hi, Matrix.one_apply, Prod.ext_iff]

def vp4_muxSteps (adj : Bool) (C : Finset R) : List (QStep R a I) :=
  [QStep.callA adj C, QStep.callB adj (Cᶜ.product Finset.univ)]

def vp4_mux (OA : Matrix (a×I) (a×I) ℂ)
    (Ob : Matrix I I ℂ) (adj : Bool) (C : Finset R) :
    Matrix (R×a×I) (R×a×I) ℂ :=
  vp_bd (fun i => if i ∈ C then adjIf adj OA else vp_bd (fun _ : a => adjIf adj Ob))

theorem vp4_mux_eval (OA : Matrix (a×I) (a×I) ℂ)
    (Ob : Matrix I I ℂ) (adj : Bool) (C : Finset R) :
    evalSteps (vp4_muxSteps adj C) OA Ob = vp4_mux OA Ob adj C := by
  change (QStep.callB adj (Cᶜ.product (Finset.univ : Finset a))).toMatrix OA Ob *
      ((QStep.callA adj C).toMatrix OA Ob * 1) = _
  rw [Matrix.mul_one, vp4_callB, vp4_callA, vp_bd_mul]
  unfold vp4_mux
  congr 1
  funext i
  by_cases hi : i ∈ C <;> simp [hi]

theorem vp4_mux_adjoint (OA : Matrix (a×I) (a×I) ℂ)
    (Ob : Matrix I I ℂ) (C : Finset R) :
    vp4_mux OA Ob true C = (vp4_mux OA Ob false C)ᴴ := by
  unfold vp4_mux
  rw [vp_bd_star]
  congr 1
  funext i
  by_cases hi : i ∈ C <;> simp [hi, adjIf, vp_bd_star]

theorem vp4_foldl (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (L : List (QStep R a I)) (M : Matrix (R×a×I) (R×a×I) ℂ) :
    L.foldl (fun K s => s.toMatrix OA Ob * K) M = evalSteps L OA Ob * M := by
  induction L generalizing M with
  | nil => simp [evalSteps]
  | cons s L ih =>
    change L.foldl (fun K t => t.toMatrix OA Ob * K) (s.toMatrix OA Ob * M) =
       L.foldl (fun K t => t.toMatrix OA Ob * K) (s.toMatrix OA Ob * 1) * M
    rw [ih, ih, Matrix.mul_one, Matrix.mul_assoc]

theorem vp4_eval_append (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (L L' : List (QStep R a I)) :
    evalSteps (L ++ L') OA Ob = evalSteps L' OA Ob * evalSteps L OA Ob := by
  unfold evalSteps
  rw [List.foldl_append, vp4_foldl]
  rfl

def vp4_reflectSteps (C : Finset R) (V : Matrix (R×a×I) (R×a×I) ℂ) :
    List (QStep R a I) :=
  vp4_muxSteps false C ++ [QStep.gate V] ++ vp4_muxSteps true C

/-- The oracle conjugation of a fixed gate, charging exactly two calls to each
original oracle. The gate and control partition are chosen independently of the oracles. -/
theorem vp4_reflect_circuit (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (C : Finset R) (V : Matrix (R×a×I) (R×a×I) ℂ) (hV : V ∈ unitaryGroup (R×a×I) ℂ) :
    let L := vp4_reflectSteps C V
    evalSteps L OA Ob = (vp4_mux OA Ob false C)ᴴ * V * vp4_mux OA Ob false C ∧
    L.countP QStep.isCallA = 2 ∧ L.countP QStep.isCallB = 2 ∧
    (∀ s ∈ L, ∀ M, s = QStep.gate M → M ∈ unitaryGroup (R×a×I) ℂ) := by
  dsimp only [vp4_reflectSteps]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vp4_eval_append, vp4_eval_append, vp4_mux_eval, vp4_mux_eval, vp4_mux_adjoint]
    change (vp4_mux OA Ob false C)ᴴ * ((V * 1) * vp4_mux OA Ob false C) = _
    rw [Matrix.mul_one, Matrix.mul_assoc]
  · rfl
  · rfl
  · simpa [vp4_muxSteps] using hV

end
section

variable {K R a I : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
  [Fintype a] [DecidableEq a] [Fintype I] [DecidableEq I]

def vp4_qLiftGate (V : Matrix (R × a × I) (R × a × I) ℂ) :
    Matrix ((K × R) × a × I) ((K × R) × a × I) ℂ :=
  Matrix.of fun x y => if x.1.1 = y.1.1 then V (x.1.2,x.2) (y.1.2,y.2) else 0

def vp4_qLift : QStep R a I → QStep (K × R) a I
  | .gate V => .gate (vp4_qLiftGate V)
  | .callA d C => .callA d (Finset.univ.product C)
  | .callB d C => .callB d (Finset.univ.filter fun x => (x.1.2,x.2) ∈ C)

theorem vp4_qLift_eval (s : QStep R a I)
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ) :
    (vp4_qLift s : QStep (K × R) a I).toMatrix OA Ob = vp4_qLiftGate (s.toMatrix OA Ob) := by
  cases s with
  | gate V => rfl
  | callA d C =>
    ext ⟨⟨k,r⟩,b,i⟩ ⟨⟨l,s⟩,c,j⟩
    by_cases h : k = l <;> simp [vp4_qLift, QStep.toMatrix, vp4_qLiftGate, Prod.ext_iff,h]
  | callB d C =>
    ext ⟨⟨k,r⟩,b,i⟩ ⟨⟨l,s⟩,c,j⟩
    by_cases h : k = l <;> simp [vp4_qLift, QStep.toMatrix, vp4_qLiftGate, Prod.ext_iff,h]

theorem vp4_qLift_counts (ss : List (QStep R a I)) :
    (ss.map (vp4_qLift (K := K))).countP QStep.isCallA = ss.countP QStep.isCallA ∧
    (ss.map (vp4_qLift (K := K))).countP QStep.isCallB = ss.countP QStep.isCallB := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨ha,hb⟩ := ih
    cases s <;> simp [List.countP_cons, vp4_qLift, QStep.isCallA, QStep.isCallB, ha, hb]

def vp4_qAdj : QStep R a I → QStep R a I
  | .gate V => .gate Vᴴ
  | .callA d C => .callA (!d) C
  | .callB d C => .callB (!d) C

theorem vp4_qAdj_eval (s : QStep R a I)
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ) :
    (vp4_qAdj s).toMatrix OA Ob = (s.toMatrix OA Ob)ᴴ := by
  cases s with
  | gate V => rfl
  | callA d C =>
    ext ⟨r,b,i⟩ ⟨s,c,j⟩
    by_cases h : r = s
    · subst s
      cases d <;> by_cases hc : r ∈ C <;>
        simp [vp4_qAdj,QStep.toMatrix,adjIf,hc,Matrix.one_apply,eq_comm]
    · simp [vp4_qAdj,QStep.toMatrix,h,Ne.symm h]
  | callB d C =>
    ext ⟨r,b,i⟩ ⟨s,c,j⟩
    by_cases h : r = s
    · subst s
      by_cases h' : b = c
      · subst c
        cases d <;> by_cases hc : (r,b) ∈ C <;>
          simp [vp4_qAdj,QStep.toMatrix,adjIf,hc,Matrix.one_apply,eq_comm]
      · simp [vp4_qAdj,QStep.toMatrix,h',Ne.symm h']
    · simp [vp4_qAdj,QStep.toMatrix,h,Ne.symm h]

theorem vp4_qAdj_flags (s : QStep R a I) :
    (vp4_qAdj s).isCallA = s.isCallA ∧ (vp4_qAdj s).isCallB = s.isCallB := by cases s <;> exact ⟨rfl,rfl⟩


open scoped Kronecker
theorem vp4_qLiftGate_unitary
    (V : Matrix (R × a × I) (R × a × I) ℂ) (hV : V ∈ unitaryGroup (R × a × I) ℂ) :
    vp4_qLiftGate (K := K) V ∈ unitaryGroup ((K × R) × a × I) ℂ := by
  let e := (Equiv.prodAssoc K R (a × I)).symm
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  let W := (1 : Matrix K K ℂ) ⊗ₖ V
  have hv : Vᴴ*V=1 := (Matrix.mem_unitaryGroup_iff').mp hV
  have hw : Wᴴ*W=1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, hv, Matrix.one_kronecker_one]
  have he : vp4_qLiftGate (K := K) V = F W := by
    ext ⟨⟨k,r⟩,b,i⟩ ⟨⟨l,s⟩,c,j⟩
    by_cases h : k = l <;>
      simp [F, W, e, vp4_qLiftGate, Matrix.kroneckerMap_apply,
        Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, h]
  rw [he, Matrix.mem_unitaryGroup_iff']
  change F (star W) * F W = 1
  rw [← map_mul, show star W * W = 1 from hw, map_one]


theorem vp4_qLiftGate_reindex (V : Matrix (R × a × I) (R × a × I) ℂ) :
    vp4_qLiftGate (K := K) V =
      Matrix.reindex (Equiv.prodAssoc K R (a × I)).symm (Equiv.prodAssoc K R (a × I)).symm
        ((1 : Matrix K K ℂ) ⊗ₖ V) := by
  ext ⟨⟨k,r⟩,b,i⟩ ⟨⟨l,s⟩,c,j⟩
  by_cases h : k = l <;>
    simp [vp4_qLiftGate, Matrix.kroneckerMap_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.one_apply,h]

theorem vp4_qLift_eval_list (ss : List (QStep R a I))
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ) :
    evalSteps (ss.map (vp4_qLift (K := K))) OA Ob =
      vp4_qLiftGate (K := K) (evalSteps ss OA Ob) := by
  let e := (Equiv.prodAssoc K R (a × I)).symm
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  let L (V : Matrix (R × a × I) (R × a × I) ℂ) := F ((1 : Matrix K K ℂ) ⊗ₖ V)
  have hL (V : Matrix (R × a × I) (R × a × I) ℂ) :
      vp4_qLiftGate (K := K) V = L V := vp4_qLiftGate_reindex V
  have h1 : L 1 = 1 := by dsimp [L]; rw [Matrix.one_kronecker_one, map_one]
  have hm (A B : Matrix (R × a × I) (R × a × I) ℂ) :
      L (A*B) = L A * L B := by
    dsimp [L]
    rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  have hh (l : List (QStep R a I)) (A : Matrix (R × a × I) (R × a × I) ℂ) :
      (l.map (vp4_qLift (K := K))).foldl (fun B s => s.toMatrix OA Ob * B) (L A) =
        L (l.foldl (fun B s => s.toMatrix OA Ob * B) A) := by
    induction l generalizing A with
    | nil => rfl
    | cons s l ih =>
      simp only [List.map_cons,List.foldl_cons]
      rw [vp4_qLift_eval, hL, ← hm]
      exact ih _
  unfold evalSteps
  rw [hL, ← h1, hh]


end

section
variable {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
  [DecidableEq R] [DecidableEq a] [DecidableEq I]

abbrev vp4_F (m : ℕ) :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc (Fin (2*m+1)) R (a × I)).symm

theorem vp4_F_star (m : ℕ)
    (M : Matrix (Fin (2*m+1) × R × a × I) (Fin (2*m+1) × R × a × I) ℂ) :
    vp4_F m (Mᴴ) = (vp4_F m M)ᴴ := by
  ext x y
  rfl

def vp4_physicalLayer (C : Finset R) (P D : Matrix (R × a × I) (R × a × I) ℂ)
    (m j : ℕ) : List (QStep (Fin (2*m+1) × R) a I) :=
  let active (k : Fin (2*m+1)) := decide (j < vp4_labelDistance m k)
  let negative (k : Fin (2*m+1)) := decide (k.val < m)
  [.gate (vp4_F m (vp_bd (fun k => if active k && negative k then P else 1)))] ++
    (vp4_muxSteps false C).map vp4_qLift ++
    [.gate (vp4_F m (vp_bd (fun k => if active k then D else 1)))] ++
    (vp4_muxSteps true C).map vp4_qLift ++
    [.gate (vp4_F m (vp_bd (fun k => if active k && !negative k then P else 1)))]

theorem vp4_physicalLayer_counts (C : Finset R)
    (P D : Matrix (R × a × I) (R × a × I) ℂ) (m j : ℕ) :
    (vp4_physicalLayer C P D m j).countP QStep.isCallA = 2 ∧
    (vp4_physicalLayer C P D m j).countP QStep.isCallB = 2 := by
  exact ⟨rfl,rfl⟩

theorem vp4_physicalLayer_eval
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ) (C : Finset R)
    (P D : Matrix (R × a × I) (R × a × I) ℂ) (m j : ℕ) :
    evalSteps (vp4_physicalLayer C P D m j) OA Ob =
      vp4_F m ((vp4_tagged_layer P (vp4_mux OA Ob false C) D m j).foldl
        (fun A s => s * A) 1) := by
  have hl (V : Matrix (R × a × I) (R × a × I) ℂ) :
      vp4_qLiftGate (K := Fin (2*m+1)) V = vp4_F m (vp_bd (fun _ => V)) := by
    ext ⟨⟨k,r⟩,b,i⟩ ⟨⟨l,s⟩,c,j'⟩
    rfl
  have hg (V : Matrix ((Fin (2*m+1) × R) × a × I)
      ((Fin (2*m+1) × R) × a × I) ℂ) :
      evalSteps [QStep.gate V] OA Ob = V := by
    change V * 1 = V
    exact mul_one V
  rw [vp4_physicalLayer]
  simp only [vp4_eval_append, hg, vp4_qLift_eval_list, vp4_mux_eval, vp4_mux_adjoint, hl,
    ← vp_bd_star, vp4_tagged_layer, List.foldl_cons, List.foldl_nil, ← map_mul, mul_one, mul_assoc]

theorem vp4_physicalProgram (OA : Matrix (a × I) (a × I) ℂ)
    (Ob : Matrix I I ℂ) (C : Finset R) (P D : Matrix (R × a × I) (R × a × I) ℂ)
    (m : ℕ) (hp : P.IsHermitian) (hd : D.IsHermitian)
    (hu : (vp4_mux OA Ob false C)ᴴ * vp4_mux OA Ob false C = 1) :
    let U := vp4_mux OA Ob false C
    let W := P * (Uᴴ * (D*U))
    let ss := (List.range m).flatMap (vp4_physicalLayer C P D m)
    evalSteps ss OA Ob = vp4_F m (vp_bd (fun k : Fin (2*m+1) =>
      if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m))) ∧
      ss.countP QStep.isCallA = 2*m ∧ ss.countP QStep.isCallB = 2*m := by
  dsimp only
  refine ⟨?_, vp4_signed_counts _ _ _ _ (fun j _ => vp4_physicalLayer_counts C P D m j)⟩
  rw [← vp4_tagged_program P (vp4_mux OA Ob false C) D hu hp hd m]
  generalize List.range m = js
  induction js with
  | nil => simp [evalSteps]
  | cons j js ih =>
    simp only [List.flatMap_cons, vp4_eval_append, ih, vp4_physicalLayer_eval, ← map_mul,
      List.foldl_append]
    congr 1
    generalize ((vp4_tagged_layer P (vp4_mux OA Ob false C) D m j).foldl
      (fun A s => s * A) 1) = A
    generalize js.flatMap (vp4_tagged_layer P (vp4_mux OA Ob false C) D m) = L
    induction L generalizing A with
    | nil => simp
    | cons s L ih =>
      simp only [List.foldl_cons, mul_one]
      rw [← ih s, Matrix.mul_assoc, ih]

end

section
variable {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
  [DecidableEq R] [DecidableEq a] [DecidableEq I]

theorem vp4_F_unitary (m : ℕ)
    (V : Matrix (Fin (2*m+1) × R × a × I) (Fin (2*m+1) × R × a × I) ℂ)
    (hV : Vᴴ*V=1) : vp4_F m V ∈ unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (vp4_F m V)ᴴ * vp4_F m V = 1
  rw [← vp4_F_star, ← map_mul, hV, map_one]

theorem vp4_physicalLayer_legal (C : Finset R)
    (P D : Matrix (R × a × I) (R × a × I) ℂ)
    (hp : Pᴴ*P=1) (hd : Dᴴ*D=1) (m j : ℕ)
    (V : Matrix ((Fin (2*m+1) × R) × a × I) ((Fin (2*m+1) × R) × a × I) ℂ)
    (h : QStep.gate V ∈ vp4_physicalLayer C P D m j) :
    V ∈ unitaryGroup _ ℂ := by
  have fixed (M : Matrix (R × a × I) (R × a × I) ℂ)
      (hm : Mᴴ*M=1) (E : Fin (2*m+1) → Bool) :
      vp4_F m (vp_bd (fun k => if E k then M else 1)) ∈ unitaryGroup _ ℂ := by
    exact vp4_F_unitary m _ (vp4_conditional_unitary M hm E)
  simp only [vp4_physicalLayer, vp4_muxSteps, List.map_cons, List.map_nil, vp4_qLift,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    QStep.gate.injEq, reduceCtorEq, false_or, or_false] at h
  rcases h with h | h | h
  · rw [h]
    exact fixed P hp _
  · rw [h]
    exact fixed D hd _
  · rw [h]
    exact fixed P hp _

theorem vp4_physicalFilter (C : Finset R)
    (P D : Matrix (R × a × I) (R × a × I) ℂ)
    (hp : P.IsHermitian) (hd : D.IsHermitian) (hp' : Pᴴ*P=1) (hd' : Dᴴ*D=1)
    (m : ℕ) :
    let K := Fin (2*m+1)
    ∃ ss : List (QStep (K × R) a I),
      ss.countP QStep.isCallA = 2*m ∧ ss.countP QStep.isCallB = 2*m ∧
      (∀ V, QStep.gate V ∈ ss → V ∈ unitaryGroup _ ℂ) ∧
      ∀ (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ),
        let U := vp4_mux OA Ob false C
        let W := P * (Uᴴ * (D*U))
        Uᴴ*U=1 → ∀ (r s : R) (b c : a) (i j : I),
          evalSteps ss OA Ob ((0,r),b,i) ((0,s),c,j) =
            ((2*m+1 : ℕ) : ℂ)⁻¹ * ∑ k : K,
              (if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m)) (r,b,i) (s,c,j) := by
  dsimp only
  obtain ⟨L,hL,hLa,hmean⟩ := vp4_lcu_block (H := R × a × I) (0 : Fin (2*m+1))
  let body := (List.range m).flatMap (vp4_physicalLayer C P D m)
  let ss := [QStep.gate (vp4_F m L)] ++ body ++ [QStep.gate (vp4_F m (Lᴴ))]
  have hc := vp4_signed_counts QStep.isCallA QStep.isCallB _ m
    (fun j _ => vp4_physicalLayer_counts C P D m j)
  refine ⟨ss, ?_, ?_, ?_, ?_⟩
  · simpa [ss, body, List.countP_append, QStep.isCallA] using hc.1
  · simpa [ss, body, List.countP_append, QStep.isCallB] using hc.2
  · intro V hV
    simp only [ss, List.mem_append, List.mem_singleton, QStep.gate.injEq] at hV
    rcases hV with (hV | hV) | hV
    · rw [hV]
      exact vp4_F_unitary m L hL
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hV
      exact vp4_physicalLayer_legal C P D hp' hd' m j V hj
    · rw [hV]
      apply vp4_F_unitary
      rw [Matrix.conjTranspose_conjTranspose, hLa]
  · intro OA Ob hU r s b c i j
    have he := (vp4_physicalProgram OA Ob C P D m hp hd hU).1
    have hg (V : Matrix ((Fin (2*m+1) × R) × a × I)
        ((Fin (2*m+1) × R) × a × I) ℂ) :
        evalSteps [QStep.gate V] OA Ob = V := by
      change V * 1 = V
      exact mul_one V
    simp only [ss, body, vp4_eval_append, hg, he, ← map_mul, mul_assoc]
    simpa only [Fintype.card_fin, vp4_F, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, vp_bd] using hmean (fun k => if k.val < m then ((P * ((vp4_mux OA Ob false C)ᴴ *
      (D * vp4_mux OA Ob false C)))ᴴ)^(m-k.val) else
      (P * ((vp4_mux OA Ob false C)ᴴ * (D * vp4_mux OA Ob false C)))^(k.val-m))
      (r,b,i) (s,c,j)

end


section
variable {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
  [DecidableEq R] [DecidableEq a] [DecidableEq I]

theorem vp4_mux_unitary (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ)
    (C : Finset R) (ha : OAᴴ*OA=1) (hb : Obᴴ*Ob=1) :
    (vp4_mux OA Ob false C)ᴴ * vp4_mux OA Ob false C = 1 := by
  have hl : (vp_bd (fun _ : a => Ob))ᴴ * vp_bd (fun _ : a => Ob) = 1 := by
    rw [vp_bd_star, vp_bd_mul, hb, vp_bd_one]
  rw [vp4_mux, vp_bd_star, vp_bd_mul, ← vp_bd_one]
  apply congrArg vp_bd
  funext r
  by_cases h : r ∈ C <;> simp [h, adjIf, ha, hl]

end



set_option maxHeartbeats 1500000
def vp_coord {ι J : Type*} [DecidableEq J] (e : ι → J) : Matrix J ι ℂ :=
  Matrix.of fun p i => if p = e i then 1 else 0

theorem vp_coord_adj_mul {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix J K ℂ) (i : ι) (j : K) : ((vp_coord e)ᴴ * M) i j = M (e i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

theorem vp_coord_isometry {ι J : Type*} [DecidableEq ι] [Fintype J] [DecidableEq J]
    (e : ι → J) (he : Function.Injective e) : (vp_coord e)ᴴ * vp_coord e = 1 := by
  ext i j
  rw [vp_coord_adj_mul]
  simp [vp_coord, Matrix.one_apply, he.eq_iff]

theorem vp_augG0_isometry (N nA : ℕ) [NeZero N] [NeZero nA] :
    (augG0 N nA)ᴴ * augG0 N nA = 1 := by
  let e : Fin N ⊕ Unit → (Fin nA × Fin N) ⊕ (Fin nA × Fin N) :=
    Sum.elim (fun j => Sum.inl (0,j)) (fun _ => Sum.inr (0,0))
  have he : Function.Injective e := by
    intro x y h
    cases x <;> cases y <;> simp_all [e]
  have hJ : augG0 N nA = vp_coord e := by
    ext (_ | _) (_ | _) <;> simp [augG0, vp_coord, e, Prod.ext_iff]
  rw [hJ]
  exact vp_coord_isometry e he

theorem vp_aug_factor {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ) :
    ∃ F : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ, Fᴴ * F = 1 ∧
      ∀ (OA' : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob' : Matrix (Fin N) (Fin N) ℂ),
        augG1adj β OA' Ob' = Fᴴ * Matrix.fromBlocks OA' 0 0 ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob') := by
  let e : Fin N → Fin nA × Fin N := fun i => (0,i)
  let E := vp_coord e
  let s : ℂ := (Real.sqrt (β^2+1) : ℂ)
  let R := Matrix.fromCols ((β : ℂ) • Eᴴ) (-Eᴴ)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have hE : Eᴴ * E = 1 := vp_coord_isometry e he
  have hR : R * Rᴴ = (((β:ℂ)^2+1) : ℂ) • 1 := by
    dsimp [R]
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul, pow_two, add_smul, one_smul]
    rw [← Complex.ofReal_mul]
    rfl
  have hs0r : 0 < Real.sqrt (β^2+1) := Real.sqrt_pos.2 (by positivity)
  have hs0 : s ≠ 0 := by
    change (↑(Real.sqrt (β^2+1)) : ℂ) ≠ 0
    exact_mod_cast hs0r.ne'
  have hs : s^2 = (β:ℂ)^2+1 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ β^2+1 by positivity)
  have hstar : star s⁻¹ = s⁻¹ := by simp [s, Complex.star_def]
  refine ⟨(s⁻¹ • R)ᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hstar,
      Matrix.smul_mul, Matrix.mul_smul, hR, ← hs, smul_smul, smul_smul]
    have hh : s⁻¹ * s⁻¹ * s^2 = 1 := by field_simp
    rw [hh, one_smul]
  · intro OA Ob
    rw [Matrix.conjTranspose_conjTranspose, Matrix.smul_mul]
    unfold augG1adj
    congr 1
    dsimp [R]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.neg_mul]
    have hA : Eᴴ * OA = Matrix.of (fun i q => OA (0,i) q) := by
      ext i j
      exact vp_coord_adj_mul e OA i j
    have hb : Eᴴ * ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob) =
        Matrix.of (fun i (q : Fin nA × Fin N) => if q.1 = 0 then Ob i q.2 else 0) := by
      ext i j
      rw [vp_coord_adj_mul]
      simp [e, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
    rw [hA,hb]
    rfl

def vp4_branchEquiv (J : Type) : J ⊕ J ≃ Bool × J where
  toFun := Sum.elim (fun x => (false,x)) (fun x => (true,x))
  invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by rintro ⟨b,x⟩; cases b <;> rfl

theorem vp4_kronecker_one {a I : Type} [DecidableEq a] (Ob : Matrix I I ℂ) :
    ((1 : Matrix a a ℂ) ⊗ₖ Ob) = vp_bd (fun _ : a => Ob) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  by_cases h : i=i' <;> simp [kronecker_apply, Matrix.one_apply, vp_bd, h]

theorem vp4_mux_as_sum {a I : Type} [DecidableEq a] [DecidableEq I]
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) :
    Matrix.reindex (vp4_branchEquiv (a×I)) (vp4_branchEquiv (a×I))
        (Matrix.fromBlocks OA 0 0 ((1 : Matrix a a ℂ) ⊗ₖ Ob)) =
      vp4_mux OA Ob false {false} := by
  rw [vp4_kronecker_one]
  ext ⟨b,i,j⟩ ⟨b',i',j'⟩
  cases b <;> cases b' <;>
    simp [Matrix.reindex, Matrix.submatrix, vp4_branchEquiv, vp4_mux, vp_bd, adjIf]

theorem vp4_aug_reflect_factor {J I : Type} [Fintype J] [Fintype I] [DecidableEq J]
    (O : Matrix J J ℂ) (F : Matrix J I ℂ) (hO : Oᴴ * O = 1) :
    1 - (2:ℂ) • ((Oᴴ * F) * (Oᴴ * F)ᴴ) = Oᴴ * (1 - (2:ℂ) • (F * Fᴴ)) * O := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, hO, Matrix.mul_smul, Matrix.smul_mul]
  simp [Matrix.mul_assoc]

theorem vp4_refl_fixed_unitary {J I : Type} [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I] (F : Matrix J I ℂ) (hF : Fᴴ * F = 1) :
    1 - (2:ℂ) • (F * Fᴴ) ∈ unitaryGroup J ℂ := by
  let P := F * Fᴴ
  have hp : IsStarProjection P := by
    refine ⟨?_, ?_⟩
    · change (F*Fᴴ)*(F*Fᴴ) = F*Fᴴ
      calc
        _ = F * (Fᴴ * F) * Fᴴ := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hF, Matrix.mul_one]
    · change star (F*Fᴴ) = F*Fᴴ
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let R := (2:ℂ) • P - 1
  have hR : R ∈ unitary (Matrix J J ℂ) := by
    simpa only [R, two_smul, two_mul] using hp.two_mul_sub_one_mem_unitary
  change 1 - (2:ℂ) • P ∈ unitary (Matrix J J ℂ)
  rw [show 1 - (2:ℂ) • P = -R from (neg_sub _ _).symm]
  exact (-(⟨R,hR⟩ : unitary (Matrix J J ℂ))).prop


section
variable {N nA : ℕ} [NeZero N] [NeZero nA]
local notation "Hₛ" => ((Fin nA × Fin N) ⊕ (Fin nA × Fin N))
local notation "Hᵦ" => (Bool × Fin nA × Fin N)

abbrev vp4_bre : Matrix Hₛ Hₛ ℂ ≃ₐ[ℂ] Matrix Hᵦ Hᵦ ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (vp4_branchEquiv (Fin nA × Fin N))

theorem vp4_bre_star (M : Matrix Hₛ Hₛ ℂ) :
    vp4_bre (Mᴴ) = (vp4_bre M)ᴴ := by
  ext i j
  rfl

theorem vp4_reflect_properties {h ι : Type} [Fintype h] [Fintype ι] [DecidableEq h] [DecidableEq ι]
    (F : Matrix h ι ℂ) (hF : Fᴴ*F=1) :
    let V := 1 - (2:ℂ) • (F*Fᴴ)
    V.IsHermitian ∧ Vᴴ * V = 1 := by
  dsimp only
  constructor
  · change (1 - (2:ℂ) • (F*Fᴴ))ᴴ = _
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  · exact Matrix.mem_unitaryGroup_iff'.mp (vp4_refl_fixed_unitary F hF)

theorem vp4_bre_properties (M : Matrix Hₛ Hₛ ℂ) (hM : M.IsHermitian) (hU : Mᴴ*M=1) :
    (vp4_bre M).IsHermitian ∧ (vp4_bre M)ᴴ * vp4_bre M = 1 := by
  constructor
  · change (vp4_bre M)ᴴ = _
    rw [← vp4_bre_star, hM.eq]
  · rw [← vp4_bre_star, ← map_mul, hU, map_one]

theorem vp4_augmentedFixed (β : ℝ) :
    ∃ P D : Matrix Hᵦ Hᵦ ℂ,
      P.IsHermitian ∧ D.IsHermitian ∧ Pᴴ*P=1 ∧ Dᴴ*D=1 ∧
      ∀ (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
        (Ob : Matrix (Fin N) (Fin N) ℂ), OAᴴ*OA=1 → Obᴴ*Ob=1 →
        let U := vp4_mux OA Ob false ({false} : Finset Bool)
        P * (Uᴴ * (D * U)) =
          vp4_bre (((2:ℂ) • augPi0 N nA - 1) * (1 - (2:ℂ) • augPi1 β OA Ob)) := by
  obtain ⟨F,hF,hfac⟩ := vp_aug_factor (N := N) (nA := nA) β
  let L : Matrix Hₛ Hₛ ℂ := (2:ℂ) • augPi0 N nA - 1
  let V : Matrix Hₛ Hₛ ℂ := 1 - (2:ℂ) • (F*Fᴴ)
  have hJ := vp4_reflect_properties (augG0 N nA) (vp_augG0_isometry N nA)
  dsimp only at hJ
  have hL : L.IsHermitian ∧ Lᴴ*L=1 := by
    have he : L = -(1 - (2:ℂ) • (augG0 N nA * (augG0 N nA)ᴴ)) := by
      simp only [L, augPi0, neg_sub]
    rw [he]
    constructor
    · change (-_)ᴴ = -_
      rw [Matrix.conjTranspose_neg, hJ.1.eq]
    · rw [Matrix.conjTranspose_neg, neg_mul_neg, hJ.2]
  obtain ⟨hP,hPu⟩ := vp4_bre_properties L hL.1 hL.2
  have hV := vp4_reflect_properties F hF
  obtain ⟨hD,hDu⟩ := vp4_bre_properties V hV.1 hV.2
  refine ⟨vp4_bre L,vp4_bre V,hP,hD,hPu,hDu,?_⟩
  intro OA Ob hOA hOb
  let T : Matrix Hₛ Hₛ ℂ := Matrix.fromBlocks OA 0 0
    ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob)
  have ht : vp4_bre T = vp4_mux OA Ob false {false} := vp4_mux_as_sum OA Ob
  have hp1 : augPi1 β OA Ob = Tᴴ * (F * Fᴴ) * T := by
    unfold augPi1 augG1
    rw [hfac OA Ob, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    change (Tᴴ * F) * (Fᴴ * T) = _
    simp only [Matrix.mul_assoc]
  have hT : Tᴴ*T=1 := by
    apply vp4_bre.injective
    rw [map_mul, vp4_bre_star, ht, map_one]
    exact vp4_mux_unitary OA Ob {false} hOA hOb
  have hconj : Tᴴ * (V * T) = 1 - (2:ℂ) • augPi1 β OA Ob := by
    rw [hp1]
    dsimp only [V]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hT,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Tᴴ]
  change vp4_bre L * ((vp4_mux OA Ob false {false})ᴴ *
    (vp4_bre V * vp4_mux OA Ob false {false})) = _
  rw [← ht, ← vp4_bre_star, ← map_mul, ← map_mul, ← map_mul, hconj]
end


section
variable {N nA : ℕ} [NeZero N] [NeZero nA]
local notation "Hₛ" => ((Fin nA × Fin N) ⊕ (Fin nA × Fin N))
local notation "Hᵦ" => (Bool × Fin nA × Fin N)

theorem vp4_augmentedFilter (β : ℝ) (m : ℕ) :
    let K := Fin (2*m+1)
    ∃ ss : List (QStep (K × Bool) (Fin nA) (Fin N)),
      ss.countP QStep.isCallA = 2*m ∧ ss.countP QStep.isCallB = 2*m ∧
      (∀ V, QStep.gate V ∈ ss → V ∈ unitaryGroup _ ℂ) ∧
      ∀ (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
        (Ob : Matrix (Fin N) (Fin N) ℂ),
        OAᴴ*OA=1 → Obᴴ*Ob=1 → ∀ i : Fin N,
        let W : Matrix Hₛ Hₛ ℂ :=
          ((2:ℂ) • augPi0 N nA - 1) * (1 - (2:ℂ) • augPi1 β OA Ob)
        evalSteps ss OA Ob ((0,false),0,i) ((0,true),0,0) =
          ((2*m+1 : ℕ) : ℂ)⁻¹ * ∑ k : K,
            (if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m))
              (Sum.inl (0,i)) (Sum.inr (0,0)) := by
  dsimp only
  obtain ⟨P,D,hP,hD,hPu,hDu,hW⟩ := vp4_augmentedFixed (N := N) (nA := nA) β
  obtain ⟨ss,ha,hb,hlegal,hsem⟩ := vp4_physicalFilter {false} P D hP hD hPu hDu m
  refine ⟨ss,ha,hb,hlegal,?_⟩
  intro OA Ob hOA hOb i
  have hh := hsem OA Ob (vp4_mux_unitary OA Ob {false} hOA hOb) false true 0 0 i 0
  rw [hh, hW OA Ob hOA hOb]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp only [← vp4_bre_star, ← map_pow] <;> rfl

end


section
variable {K a I : Type} [Fintype K] [Fintype a] [Fintype I]
  [DecidableEq K] [DecidableEq a] [DecidableEq I]

def vp4_flip (x : (K × Bool) × a × I) : (K × Bool) × a × I :=
  ((x.1.1,!x.1.2),x.2)

theorem vp4_flip_twice (x : (K × Bool) × a × I) : vp4_flip (vp4_flip x) = x := by
  rcases x with ⟨⟨k,b⟩,u⟩
  cases b <;> rfl

def vp4_flipGate : Matrix ((K × Bool) × a × I) ((K × Bool) × a × I) ℂ :=
  Matrix.of fun i j => if i = vp4_flip j then 1 else 0

theorem vp4_flip_mul
    (A : Matrix ((K × Bool) × a × I) ((K × Bool) × a × I) ℂ)
    (i j : (K × Bool) × a × I) : (A * (vp4_flipGate (K := K) (a := a) (I := I))) i j = A i (vp4_flip j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (vp4_flip j)]
  · simp [vp4_flipGate]
  · intro b _ hb
    simp [vp4_flipGate,hb]
  · simp

theorem vp4_flip_unitary : (vp4_flipGate (K := K) (a := a) (I := I)) ∈ unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  let G : Matrix ((K × Bool) × a × I) ((K × Bool) × a × I) ℂ := vp4_flipGate
  change Gᴴ * G = 1
  apply Matrix.ext
  intro i j
  have hg : (Gᴴ * G) i j = Gᴴ i (vp4_flip j) := vp4_flip_mul Gᴴ i j
  rw [hg]
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, G, vp4_flipGate]
  · have hf : vp4_flip j ≠ vp4_flip i := by
      intro hh
      apply h
      simpa only [vp4_flip_twice] using congrArg vp4_flip hh.symm
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, G, vp4_flipGate, h, hf]

theorem vp4_flip_prepend (ss : List (QStep (K × Bool) a I))
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ)
    (i j : (K × Bool) × a × I) :
    evalSteps (.gate vp4_flipGate :: ss) OA Ob i j = evalSteps ss OA Ob i (vp4_flip j) := by
  change evalSteps ([.gate vp4_flipGate] ++ ss) OA Ob i j = _
  rw [vp4_eval_append]
  have h : evalSteps [QStep.gate (vp4_flipGate (K := K))] OA Ob = vp4_flipGate := by
    change vp4_flipGate * 1 = _
    exact mul_one _
  rw [h, vp4_flip_mul]

end


theorem vp4_augmentedFilter_zero {N nA : ℕ} [NeZero N] [NeZero nA]
    (β : ℝ) (m : ℕ) :
    let K := Fin (2*m+1)
    ∃ ss : List (QStep (K × Bool) (Fin nA) (Fin N)),
      ss.countP QStep.isCallA = 2*m ∧ ss.countP QStep.isCallB = 2*m ∧
      (∀ V, QStep.gate V ∈ ss → V ∈ unitaryGroup _ ℂ) ∧
      ∀ (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
        (Ob : Matrix (Fin N) (Fin N) ℂ),
        OAᴴ*OA=1 → Obᴴ*Ob=1 → ∀ i : Fin N,
        let W := ((2:ℂ) • augPi0 N nA - 1) * (1 - (2:ℂ) • augPi1 β OA Ob)
        evalSteps ss OA Ob ((0,false),0,i) ((0,false),0,0) =
          ((2*m+1 : ℕ) : ℂ)⁻¹ * ∑ k : K,
            (if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m))
              (Sum.inl (0,i)) (Sum.inr (0,0)) := by
  dsimp only
  obtain ⟨ss,ha,hb,hlegal,hss⟩ := vp4_augmentedFilter (N := N) (nA := nA) β m
  refine ⟨QStep.gate vp4_flipGate :: ss, ?_, ?_, ?_, ?_⟩
  · simpa [QStep.isCallA] using ha
  · simpa [QStep.isCallB] using hb
  · intro V hV
    rcases List.mem_cons.mp hV with h | h
    · cases h
      exact vp4_flip_unitary
    · exact hlegal V h
  · intro OA Ob hOA hOb i
    rw [vp4_flip_prepend]
    exact hss OA Ob hOA hOb i



theorem vp4_norm_restrict {I J : Type} [Fintype I] [Fintype J]
    (e : I → J) (he : Function.Injective e) (v : J → ℂ) :
    vnorm (fun i => v (e i)) ≤ vnorm v := by
  classical
  have h : vnorm (fun i => v (e i)) ^ 2 ≤ vnorm v ^ 2 := by
    simp only [vnorm, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
    let emb : I ↪ J := ⟨e,he⟩
    calc
      ∑ i : I, ‖v (e i)‖ ^ 2 = ∑ j ∈ Finset.univ.map emb, ‖v j‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      _ ≤ ∑ j : J, ‖v j‖ ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

section
variable {N nA : ℕ} [NeZero N] [NeZero nA]
local notation "Hₛ" => ((Fin nA × Fin N) ⊕ (Fin nA × Fin N))

theorem vp4_aug_basis (M : Matrix Hₛ Hₛ ℂ) (i : Hₛ) :
    (M *ᵥ (augG0 N nA *ᵥ augVec 0 1)) i = M i (Sum.inr (0,0)) := by
  let p : Hₛ := Sum.inr (0,0)
  have hk : (augG0 N nA *ᵥ augVec 0 1) = Pi.single p 1 := by
    rw [show augVec (0 : Fin N → ℂ) 1 = Sum.elim (0 : Fin N → ℂ) (1 : Unit → ℂ) from rfl]
    unfold augG0
    rw [Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl j => simp [p]
    | inr j =>
      simp [Matrix.mulVec, dotProduct, p, Pi.single_apply]
  rw [hk]
  exact congrFun (Matrix.mulVec_single_one M p) i

theorem vp4_aug_restrict (x : Fin N → ℂ) (β : ℂ) (i : Fin N) :
    (augG0 N nA *ᵥ augVec x β) (Sum.inl (0,i)) = x i := by
  rw [show augVec x β = Sum.elim x (fun _ : Unit => β) from rfl]
  unfold augG0
  rw [Matrix.fromBlocks_mulVec]
  simp [Matrix.mulVec, dotProduct]

end

theorem vp_lcu_unitary_inv {h : Type} [Fintype h] [DecidableEq h]
    (W : Matrix h h ℂ) (hw : W ∈ unitary (Matrix h h ℂ)) : Wᴴ = W⁻¹ := by
  let u := Unitary.toUnits (⟨W,hw⟩ : unitary (Matrix h h ℂ))
  rw [Matrix.nonsing_inv_eq_ringInverse, show W = (u : Matrix h h ℂ) from rfl, Ring.inverse_unit]
  rfl

theorem vp_lcu_sum_int {h : Type} [Fintype h] [DecidableEq h] (W : Matrix h h ℂ) (m : ℕ) :
    (∑ i : Fin (2*m+1), W ^ ((i.val:ℤ)-(m:ℤ))) =
      ∑ i ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), W ^ i := by
  refine Finset.sum_bij (fun i _ => (i.val:ℤ)-(m:ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ hij
    apply Fin.ext
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    let i : Fin (2*m+1) := ⟨(z+(m:ℤ)).toNat, by omega⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    dsimp [i]
    omega
  · intro i _
    rfl


theorem vp4_dirichlet_entries {h : Type} [Fintype h] [DecidableEq h]
    (W : Matrix h h ℂ) (hW : Wᴴ*W=1) (m : ℕ) (i j : h) :
    ((2*m+1:ℕ):ℂ)⁻¹ * (∑ k : Fin (2*m+1),
      (if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m)) i j) =
      dirichletOp m W i j := by
  have hi := vp_lcu_unitary_inv W (Matrix.mem_unitaryGroup_iff'.mpr hW)
  have hpow (k : Fin (2*m+1)) :
      (if k.val < m then (Wᴴ)^(m-k.val) else W^(k.val-m)) =
        W ^ ((k.val:ℤ)-(m:ℤ)) := by
    by_cases hk : k.val < m
    · have he : (k.val:ℤ)-(m:ℤ) = -(↑(m-k.val):ℤ) := by omega
      rw [if_pos hk, he, Matrix.zpow_neg_natCast, hi, Matrix.inv_pow']
    · have he : (k.val:ℤ)-(m:ℤ) = (↑(k.val-m):ℤ) := by omega
      rw [if_neg hk, he, zpow_natCast]
  simp only [dirichletOp, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, hpow]
  rw [← Matrix.sum_apply, vp_lcu_sum_int, Matrix.sum_apply]



theorem vp4_actual_walk_unitary {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) :
    let W := walkOp (augPi0 N nA) (augPi1 β OA Ob)
    Wᴴ*W = 1 := by
  dsimp only
  obtain ⟨P,D,_,_,hP,hD,hW⟩ := vp4_augmentedFixed (N := N) (nA := nA) β
  let U := vp4_mux OA Ob false ({false} : Finset Bool)
  have hU := vp4_mux_unitary OA Ob ({false} : Finset Bool) hOA hOb
  have hUa : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hU)
  have hQ : (Uᴴ * (D*U))ᴴ * (Uᴴ * (D*U)) = 1 := by
    calc
      _ = Uᴴ * (Dᴴ * ((U * Uᴴ) * (D*U))) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUa, one_mul, ← Matrix.mul_assoc Dᴴ D, hD, one_mul, hU]
  apply vp4_bre.injective
  rw [map_mul, vp4_bre_star, map_one]
  have hW' : P * (Uᴴ * (D*U)) = vp4_bre (walkOp (augPi0 N nA) (augPi1 β OA Ob)) :=
    hW OA Ob hOA hOb
  rw [← hW', Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Pᴴ) P, hP, one_mul, hQ]

theorem vp4_augmentedFilter_dirichlet {N nA : ℕ} [NeZero N] [NeZero nA]
    (β : ℝ) (m : ℕ) :
    let K := Fin (2*m+1)
    ∃ ss : List (QStep (K × Bool) (Fin nA) (Fin N)),
      ss.countP QStep.isCallA = 2*m ∧ ss.countP QStep.isCallB = 2*m ∧
      (∀ V, QStep.gate V ∈ ss → V ∈ unitaryGroup _ ℂ) ∧
      ∀ (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
        (Ob : Matrix (Fin N) (Fin N) ℂ),
        OAᴴ*OA=1 → Obᴴ*Ob=1 → ∀ i : Fin N,
        evalSteps ss OA Ob ((0,false),0,i) ((0,false),0,0) =
          (dirichletOp m (walkOp (augPi0 N nA) (augPi1 β OA Ob)) *ᵥ
            (augG0 N nA *ᵥ augVec 0 1)) (Sum.inl (0,i)) := by
  dsimp only
  obtain ⟨ss,ha,hb,hl,hss⟩ := vp4_augmentedFilter_zero (N := N) (nA := nA) β m
  refine ⟨ss,ha,hb,hl,?_⟩
  intro OA Ob hOA hOb i
  rw [hss OA Ob hOA hOb i, vp4_aug_basis]
  exact vp4_dirichlet_entries _ (vp4_actual_walk_unitary β OA Ob hOA hOb) m _ _



section

variable {K L a I : Type} [DecidableEq K] [DecidableEq L] [DecidableEq a] [DecidableEq I]
  [Fintype K] [Fintype L] [Fintype a] [Fintype I]

def vp4_reindex_step (e : K ≃ L) : QStep K a I → QStep L a I
  | .gate V => .gate (Matrix.reindex (e.prodCongr (Equiv.refl _))
      (e.prodCongr (Equiv.refl _)) V)
  | .callA d C => .callA d (C.map e.toEmbedding)
  | .callB d C => .callB d (C.map (e.prodCongr (Equiv.refl a)).toEmbedding)

theorem vp4_step_reindex (e : K ≃ L) (s : QStep K a I)
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ) :
    (vp4_reindex_step e s).toMatrix OA Ob =
      Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) (s.toMatrix OA Ob) := by
  cases s with
  | gate V => rfl
  | callA d C =>
    ext ⟨x,a₁,i⟩ ⟨y,a₂,j⟩
    simp [vp4_reindex_step, QStep.toMatrix, Matrix.reindex, Matrix.submatrix, Prod.map,
      Finset.mem_map, Equiv.eq_symm_apply]
  | callB d C =>
    ext ⟨x,a₁,i⟩ ⟨y,a₂,j⟩
    simp [vp4_reindex_step, QStep.toMatrix, Matrix.reindex, Matrix.submatrix, Prod.map,
      Finset.mem_map, Equiv.eq_symm_apply, Prod.ext_iff]

theorem vp4_reindex_counts (e : K ≃ L) (ss : List (QStep K a I)) :
    (ss.map (vp4_reindex_step e)).countP QStep.isCallA = ss.countP QStep.isCallA ∧
    (ss.map (vp4_reindex_step e)).countP QStep.isCallB = ss.countP QStep.isCallB := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rcases ih with ⟨hA,hB⟩
    cases s <;> simp [vp4_reindex_step, QStep.isCallA, QStep.isCallB, List.countP_cons, hA, hB]


theorem vp4_eval_reindex (e : K ≃ L) (ss : List (QStep K a I))
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ) :
    evalSteps (ss.map (vp4_reindex_step e)) OA Ob =
      Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))
        (evalSteps ss OA Ob) := by
  let E : (K × a × I) ≃ (L × a × I) := e.prodCongr (Equiv.refl _)
  let F := Matrix.reindexAlgEquiv ℂ ℂ E
  have hfold (tt : List (QStep K a I)) (M : Matrix (K × a × I) (K × a × I) ℂ) :
      (tt.map (vp4_reindex_step e)).foldl (fun B s => s.toMatrix OA Ob * B) (F M) =
        F (tt.foldl (fun B s => s.toMatrix OA Ob * B) M) := by
    induction tt generalizing M with
    | nil => rfl
    | cons s tt ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [vp4_step_reindex, ← show F (s.toMatrix OA Ob * M) =
        Matrix.reindex E E (s.toMatrix OA Ob) * F M from map_mul F _ _]
      exact ih _
  change evalSteps (ss.map (vp4_reindex_step e)) OA Ob = F (evalSteps ss OA Ob)
  simpa only [evalSteps, map_one] using hfold ss 1


theorem vp4_reindex_gate_unitary (e : K ≃ L)
    (V : Matrix (K × a × I) (K × a × I) ℂ)
    (hv : V ∈ Matrix.unitaryGroup (K × a × I) ℂ) :
    Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) V ∈
      Matrix.unitaryGroup (L × a × I) ℂ := by
  let E : (K × a × I) ≃ (L × a × I) := e.prodCongr (Equiv.refl _)
  let F := Matrix.reindexAlgEquiv ℂ ℂ E
  rw [Matrix.mem_unitaryGroup_iff'] at hv ⊢
  change F (star V) * F V = 1
  rw [← map_mul, hv, map_one]


theorem vp4_reindex_legal (e : K ≃ L) (ss : List (QStep K a I))
    (h : ∀ s ∈ ss, ∀ V, s = QStep.gate V → V ∈ Matrix.unitaryGroup (K × a × I) ℂ) :
    ∀ s ∈ ss.map (vp4_reindex_step e), ∀ V, s = QStep.gate V →
      V ∈ Matrix.unitaryGroup (L × a × I) ℂ := by
  intro s hs V hsV
  obtain ⟨t, ht, ht'⟩ := List.mem_map.mp hs
  cases t with
  | gate W =>
    have hh : Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) W = V :=
      QStep.gate.inj (ht'.trans hsV)
    rw [← hh]
    exact vp4_reindex_gate_unitary e W (h (.gate W) ht W rfl)
  | callA adj C => cases ht'.trans hsV
  | callB adj C => cases ht'.trans hsV

theorem vp4_reindex_output (e : K ≃ L) (ss : List (QStep K a I))
    (OA : Matrix (a × I) (a × I) ℂ) (Ob : Matrix I I ℂ)
    (k : K) (anc : a) (out inp : I) :
    evalSteps (ss.map (vp4_reindex_step e)) OA Ob (e k,anc,out) (e k,anc,inp) =
      evalSteps ss OA Ob (k,anc,out) (k,anc,inp) := by
  rw [vp4_eval_reindex]
  simp [Matrix.reindex, Matrix.submatrix]


end

section
def vp4_work (m : ℕ) : ℕ := 4*m+1

noncomputable def vp4_workEquiv (m : ℕ) : Fin (2*m+1) × Bool ≃ Fin (vp4_work m + 1) := by
  classical
  let E := Fintype.equivFin (Fin (2*m+1) × Bool)
  have hc : Fintype.card (Fin (2*m+1) × Bool) = vp4_work m + 1 := by
    simp [vp4_work, Fintype.card_prod] <;> omega
  let e := E.trans (finCongr hc)
  exact e.trans (Equiv.swap (e (0,false)) 0)

theorem vp4_workEquiv_zero (m : ℕ) : vp4_workEquiv m (0,false) = 0 := by
  simp [vp4_workEquiv]

theorem vp4_ordinary_specs (N nA : ℕ) [NeZero N] [NeZero nA] (β : ℝ) (m : ℕ) :
    ∃ ss : List (QStep (Fin (vp4_work m + 1)) (Fin nA) (Fin N)),
      ss.countP QStep.isCallA = 2*m ∧ ss.countP QStep.isCallB = 2*m ∧
      (∀ s ∈ ss, ∀ V, s = QStep.gate V → V ∈ unitaryGroup _ ℂ) ∧
      ∀ (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
        (Ob : Matrix (Fin N) (Fin N) ℂ),
        OAᴴ*OA=1 → Obᴴ*Ob=1 → ∀ i : Fin N,
        evalSteps ss OA Ob (0,0,i) (0,0,0) =
          (dirichletOp m (walkOp (augPi0 N nA) (augPi1 β OA Ob)) *ᵥ
            (augG0 N nA *ᵥ augVec 0 1)) (Sum.inl (0,i)) := by
  obtain ⟨ss,ha,hb,hl,hs⟩ := vp4_augmentedFilter_dirichlet (N := N) (nA := nA) β m
  let e := vp4_workEquiv m
  have hc := vp4_reindex_counts e ss
  refine ⟨ss.map (vp4_reindex_step e),hc.1.trans ha,hc.2.trans hb,?_,?_⟩
  · apply vp4_reindex_legal
    intro s h V hV
    subst s
    exact hl V h
  · intro OA Ob hOA hOb i
    rw [← vp4_workEquiv_zero m]
    exact (vp4_reindex_output e ss OA Ob (0,false) 0 i 0).trans (hs OA Ob hOA hOb i)

noncomputable def vp4_ordinarySteps (N nA : ℕ) (p : ℝ × ℕ) :
    List (QStep (Fin (vp4_work p.2 + 1)) (Fin nA) (Fin N)) :=
  if h : N ≠ 0 ∧ nA ≠ 0 then
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    (vp4_ordinary_specs N nA p.1 p.2).choose
  else List.replicate (2*p.2) (QStep.callA false ∅) ++
    List.replicate (2*p.2) (QStep.callB false ∅)

noncomputable def vp4_ordinaryAlg : QueryAlg (ℝ × ℕ) where
  work := fun _ _ p => vp4_work p.2
  steps := vp4_ordinarySteps
  gate_unitary := by
    intro N nA p s hs V hV
    unfold vp4_ordinarySteps at hs
    split at hs
    · rename_i h
      letI : NeZero N := ⟨h.1⟩
      letI : NeZero nA := ⟨h.2⟩
      exact (vp4_ordinary_specs N nA p.1 p.2).choose_spec.2.2.1 s hs V hV
    · simp only [List.mem_append, List.mem_replicate] at hs
      rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hV

theorem vp4_ordinary_counts (N nA : ℕ) (β : ℝ) (m : ℕ) :
    vp4_ordinaryAlg.queriesA N nA (β,m) = 2*m ∧
    vp4_ordinaryAlg.queriesB N nA (β,m) = 2*m := by
  change (vp4_ordinarySteps N nA (β,m)).countP QStep.isCallA = 2*m ∧
    (vp4_ordinarySteps N nA (β,m)).countP QStep.isCallB = 2*m
  unfold vp4_ordinarySteps
  split
  · rename_i h
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    exact ⟨(vp4_ordinary_specs N nA β m).choose_spec.1,
      (vp4_ordinary_specs N nA β m).choose_spec.2.1⟩
  · simp [List.countP_append, List.countP_replicate, QStep.isCallA, QStep.isCallB]

theorem vp4_ordinary_bound {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hi : IsQLSInstance A b OA Ob)
    (β : ℝ) (hβ : 0 < β) (m : ℕ) :
    vp4_ordinaryAlg.queriesA N nA (β,m) = 2*m ∧
    vp4_ordinaryAlg.queriesB N nA (β,m) = 2*m ∧
    vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob -
      ((β / (vnorm (BeyondKappaQLS.solution A b)^2 + β^2) : ℝ) : ℂ) •
        BeyondKappaQLS.solution A b) ≤
      Real.sqrt (β^2+1)/(vnorm (BeyondKappaQLS.solution A b)^2+β^2) *
        vnorm ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b)/(2*m+1) := by
  have hc := (vp4_ordinary_specs N nA β m).choose_spec
  have hh : N ≠ 0 ∧ nA ≠ 0 := ⟨NeZero.ne N,NeZero.ne nA⟩
  have hs : vp4_ordinaryAlg.steps N nA (β,m) = (vp4_ordinary_specs N nA β m).choose := by
    simp [vp4_ordinaryAlg,vp4_ordinarySteps,hh]
  refine ⟨?_,?_,?_⟩
  · exact (congrArg (fun l => l.countP QStep.isCallA) hs).trans hc.1
  · exact (congrArg (fun l => l.countP QStep.isCallB) hs).trans hc.2.1
  · have ha := Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.1.1
    have hb := Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.2.1
    have hv := hc.2.2.2 OA Ob ha hb
    let x := BeyondKappaQLS.solution A b
    let p : ℂ := ((β/(vnorm x^2+β^2):ℝ):ℂ)
    let D := dirichletOp m (walkOp (augPi0 N nA) (augPi1 β OA Ob))
    let z := D *ᵥ (augG0 N nA *ᵥ augVec 0 1) - p • (augG0 N nA *ᵥ augVec x β)
    let e : Fin N → (Fin nA × Fin N) ⊕ (Fin nA × Fin N) :=
      fun i => Sum.inl ((0 : Fin nA),i)
    have he : Function.Injective e := by
      intro i j h
      exact congrArg Prod.snd (Sum.inl.inj h)
    have hz : vp4_ordinaryAlg.output N nA (β,m) OA Ob - p • x =
        fun i => z (Sum.inl (0,i)) := by
      funext i
      change evalSteps (vp4_ordinaryAlg.steps N nA (β,m)) OA Ob (0,0,i) (0,0,0) - p*x i =
        (D *ᵥ (augG0 N nA *ᵥ augVec 0 1)) (Sum.inl (0,i)) -
        p*(augG0 N nA *ᵥ augVec x β) (Sum.inl (0,i))
      rw [vp4_aug_restrict]
      exact congrArg (fun t : ℂ => t - p*x i)
        ((congrArg (fun l => evalSteps l OA Ob (0,0,i) (0,0,0)) hs).trans (hv i))
    rw [hz]
    exact (vp4_norm_restrict e he z).trans (vp4_eq122_verified A b OA Ob hi β hβ m)

end


/-- Degree sufficient for a relative error bound on the projected state. -/
theorem vp4_degree_error (β α ε n y : ℝ) (m : ℕ)
    (hβ : 0 < β) (hy : y ≤ α)
    (hM : Real.sqrt (β^2+1)*α ≤ (2*(m:ℝ)+1)*(ε*β)) :
    Real.sqrt (β^2+1)/(n^2+β^2) * y/(2*m+1) ≤ ε*(β/(n^2+β^2)) := by
  have hd : 0 < n^2+β^2 := by positivity
  have hm : 0 < (2*(m:ℝ)+1) := by positivity
  have hY := (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg (β^2+1))).trans hM
  calc
    _ = (Real.sqrt (β^2+1)*y/(2*m+1))/(n^2+β^2) := by ring
    _ ≤ (ε*β)/(n^2+β^2) := by
      apply div_le_div_of_nonneg_right _ hd.le
      apply (div_le_iff₀ hm).mpr
      simpa only [mul_comm (ε*β)] using hY
    _ = _ := by ring

def vp4_degree (α β ε : ℝ) : ℕ :=
  ⌈(Real.sqrt (β^2+1)*α) / (2*ε*β)⌉₊

theorem vp4_degree_guarantees (α β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) :
    Real.sqrt (β^2+1)*α ≤ (2*(vp4_degree α β ε:ℝ)+1)*(ε*β) := by
  have hd : 0 < 2*ε*β := by positivity
  have he := (div_le_iff₀ hd).mp (Nat.le_ceil ((Real.sqrt (β^2+1)*α)/(2*ε*β)))
  change Real.sqrt (β^2+1)*α ≤ ((2*(vp4_degree α β ε:ℝ)+1)*(ε*β))
  change Real.sqrt (β^2+1)*α ≤ (vp4_degree α β ε:ℝ)*(2*ε*β) at he
  calc
    _ ≤ _ := he
    _ ≤ _ := by
      calc
        (vp4_degree α β ε:ℝ)*(2*ε*β) = (2*(vp4_degree α β ε:ℝ))*(ε*β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)



theorem vp4_three_pass_budget (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    3 * (Real.sqrt (β^2+1)/β) ≤ (6*(vp4_degree α β ε:ℝ))*ε/α ∧
    (6*(vp4_degree α β ε:ℝ))*ε/α <
      3 * (Real.sqrt (β^2+1)/β) + 6*ε/α := by
  let z := Real.sqrt (β^2+1)*α/(2*ε*β)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hf : z * (6*ε/α) = 3 * (Real.sqrt (β^2+1)/β) := by
    dsimp [z]
    field_simp [hα.ne', hβ.ne', hε.ne']
    <;> ring
  have hl := mul_le_mul_of_nonneg_right (Nat.le_ceil z) (show 0 ≤ 6*ε/α by positivity)
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hz) (show 0 < 6*ε/α by positivity)
  rw [hf] at hl
  rw [add_mul, hf, one_mul] at hu
  change 3 * (Real.sqrt (β^2+1)/β) ≤ (vp4_degree α β ε:ℝ)*(6*ε/α) at hl
  change (vp4_degree α β ε:ℝ)*(6*ε/α) <
      3 * (Real.sqrt (β^2+1)/β) + 6*ε/α at hu
  constructor <;> linarith only [hl,hu,
    show (vp4_degree α β ε:ℝ)*(6*ε/α) = (6*(vp4_degree α β ε:ℝ))*ε/α by ring]



theorem vp4_ordinary_relative {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hi : IsQLSInstance A b OA Ob)
    (β α ε : ℝ) (hβ : 0 < β) (hε : 0 < ε)
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b) ≤
      vnorm (BeyondKappaQLS.solution A b) * α) :
    let m := vp4_degree α β ε
    let x := BeyondKappaQLS.solution A b
    let s := β/(vnorm x^2+β^2)
    vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob - (s:ℂ) • x) ≤ (ε*vnorm x)*s := by
  dsimp only
  let n := vnorm (BeyondKappaQLS.solution A b)
  have hn : 0 ≤ n := norm_nonneg _
  have h := mul_le_mul_of_nonneg_right (vp4_degree_guarantees α β ε hβ hε) hn
  have hh : Real.sqrt (β^2+1)*(n*α) ≤
      (2*(vp4_degree α β ε:ℝ)+1)*((ε*n)*β) := by
    calc
      _ = (Real.sqrt (β^2+1)*α)*n := by ring
      _ ≤ _ := h
      _ = _ := by ring
  exact (vp4_ordinary_bound A b OA Ob hi β hβ (vp4_degree α β ε)).2.2.trans
    (vp4_degree_error β (n*α) (ε*n) n _ _ hβ hα hh)


theorem vp4_normalized_scale {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix J I ℂ) (x : I → ℂ) (hx : 0 < vnorm x) :
    vnorm (A *ᵥ x) = vnorm x * vnorm (A *ᵥ normalize x) := by
  have hc : (vnorm x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h : A *ᵥ x = (vnorm x : ℂ) • (A *ᵥ normalize x) := by
    rw [BeyondKappaQLS.normalize, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hn (c : ℂ) (v : J → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
    simp only [vnorm, WithLp.toLp_smul, norm_smul]
  rw [h, hn, Complex.norm_real, Real.norm_of_nonneg hx.le]



theorem vp4_three_pass_uniform (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    |(6*(vp4_degree α β ε:ℝ))*ε/α - 3| ≤ 3/β + 6*ε/α := by
  let q := Real.sqrt (β^2+1)
  have hq : q^2 = β^2+1 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hlo : β ≤ q := (sq_le_sq₀ hβ.le hq0).mp (by linarith only [hq])
  have hhi : q ≤ β+1 := (sq_le_sq₀ hq0 (by positivity)).mp (by nlinarith only [hq,hβ])
  have h1 : 1 ≤ q/β := (le_div_iff₀ hβ).mpr (by simpa using hlo)
  have h2 : q/β ≤ 1+1/β := by
    calc
      q/β ≤ (β+1)/β := div_le_div_of_nonneg_right hhi hβ.le
      _ = 1+1/β := by rw [add_div,div_self hβ.ne']
  obtain ⟨hl,hu⟩ := vp4_three_pass_budget α β ε hα hβ hε
  change 3*(q/β) ≤ _ at hl
  change _ < 3*(q/β)+6*ε/α at hu
  rw [abs_of_nonneg (by linarith only [hl,h1])]
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ 3*(q/β)+6*ε/α := hu.le
    _ ≤ 3*(1+1/β)+6*ε/α := add_le_add_left (mul_le_mul_of_nonneg_left h2 (by norm_num : 0 ≤ (3:ℝ))) _
    _ = _ := by ring

section VP4Grover
open Matrix
open scoped ComplexConjugate

def vp4_signGate {H : Type} [DecidableEq H] (p : H → Bool) : Matrix H H ℂ :=
  Matrix.diagonal (fun i => if p i then -1 else 1)

theorem vp4_signGate_unitary {H : Type} [Fintype H] [DecidableEq H]
    (p : H → Bool) : vp4_signGate p ∈ unitaryGroup H ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (vp4_signGate p)ᴴ * vp4_signGate p = 1
  rw [vp4_signGate, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  cases h : p i <;> simp [h]

theorem vp4_eval_qAdjList {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I]
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) (ss : List (QStep R a I)) :
    evalSteps (ss.reverse.map vp4_qAdj) OA Ob = (evalSteps ss OA Ob)ᴴ := by
  induction ss with
  | nil => simp [evalSteps]
  | cons s ss ih =>
    rw [List.reverse_cons, List.map_append, vp4_eval_append, ih]
    have hs : evalSteps (s::ss) OA Ob = evalSteps ss OA Ob * s.toMatrix OA Ob := by
      rw [show s::ss = [s]++ss from rfl, vp4_eval_append]
      simp [evalSteps]
    rw [hs, Matrix.conjTranspose_mul]
    simp [evalSteps,vp4_qAdj_eval]

theorem vp4_qAdjList_counts {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I] (ss : List (QStep R a I)) :
    (ss.reverse.map vp4_qAdj).countP QStep.isCallA = ss.countP QStep.isCallA ∧
    (ss.reverse.map vp4_qAdj).countP QStep.isCallB = ss.countP QStep.isCallB := by
  have ha : (QStep.isCallA ∘ vp4_qAdj : QStep R a I → Bool) = QStep.isCallA := by
    funext s
    exact (vp4_qAdj_flags s).1
  have hb : (QStep.isCallB ∘ vp4_qAdj : QStep R a I → Bool) = QStep.isCallB := by
    funext s
    exact (vp4_qAdj_flags s).2
  simp [List.countP_map, ha, hb]

def vp4_oneRound {R a I : Type} (ss : List (QStep R a I))
    (G J : Matrix (R×a×I) (R×a×I) ℂ) : List (QStep R a I) :=
  ss ++ [.gate G] ++ ss.reverse.map vp4_qAdj ++ [.gate J] ++ ss

theorem vp4_oneRound_eval {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I]
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) (ss : List (QStep R a I))
    (G J : Matrix (R×a×I) (R×a×I) ℂ) :
    let V := evalSteps ss OA Ob
    evalSteps (vp4_oneRound ss G J) OA Ob = V * J * Vᴴ * G * V := by
  dsimp [vp4_oneRound]
  repeat rw [vp4_eval_append]
  rw [vp4_eval_qAdjList]
  simp [evalSteps, QStep.toMatrix, Matrix.mul_assoc]

theorem vp4_oneRound_counts {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I] (ss : List (QStep R a I))
    (G J : Matrix (R×a×I) (R×a×I) ℂ) :
    (vp4_oneRound ss G J).countP QStep.isCallA = 3 * ss.countP QStep.isCallA ∧
    (vp4_oneRound ss G J).countP QStep.isCallB = 3 * ss.countP QStep.isCallB := by
  have h := vp4_qAdjList_counts ss
  simp only [vp4_oneRound, List.countP_append, List.countP_cons, List.countP_nil,
    QStep.isCallA, QStep.isCallB, Bool.false_eq_true, ite_false, Nat.add_zero,
    h.1, h.2]
  omega

end VP4Grover

section VP4AmplAlg
open Matrix
open scoped ComplexConjugate
def vp4_goodFlip (R a I : ℕ) : Matrix (Fin R × Fin a × Fin I) (Fin R × Fin a × Fin I) ℂ :=
  vp4_signGate (fun k => decide (k.1.val = 0 ∧ k.2.1.val = 0))

def vp4_inputReflect (R a I : ℕ) : Matrix (Fin R × Fin a × Fin I) (Fin R × Fin a × Fin I) ℂ :=
  vp4_signGate (fun k => !(decide (k.1.val = 0 ∧ k.2.1.val = 0 ∧ k.2.2.val = 0)))

theorem vp4_oneRound_legal {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I]
    (ss : List (QStep R a I)) (G J : Matrix (R×a×I) (R×a×I) ℂ)
    (hl : ∀ M, QStep.gate M ∈ ss → M ∈ unitaryGroup _ ℂ)
    (hG : G ∈ unitaryGroup _ ℂ) (hJ : J ∈ unitaryGroup _ ℂ)
    (M : Matrix (R×a×I) (R×a×I) ℂ) (hm : QStep.gate M ∈ vp4_oneRound ss G J) :
    M ∈ unitaryGroup _ ℂ := by
  simp only [vp4_oneRound, List.mem_append, List.mem_singleton, QStep.gate.injEq] at hm
  rcases hm with ((((hm | hm) | hm) | hm) | hm)
  · exact hl M hm
  · rw [hm]; exact hG
  · obtain ⟨s,hs,e⟩ := List.mem_map.mp hm
    cases s with
    | gate V =>
      change QStep.gate Vᴴ = QStep.gate M at e
      obtain rfl := QStep.gate.inj e
      apply Matrix.mem_unitaryGroup_iff'.mpr
      change Vᴴᴴ * Vᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff.mp (hl V (List.mem_reverse.mp hs)))
    | callA d C => cases e
    | callB d C => cases e
  · rw [hm]; exact hJ
  · exact hl M hm

noncomputable def vp4_nearAlg : QueryAlg (ℝ × ℕ) where
  work := fun _ _ p => vp4_work p.2
  steps := fun N nA p => vp4_oneRound (vp4_ordinarySteps N nA p)
    (vp4_goodFlip (vp4_work p.2 + 1) nA N)
    (vp4_inputReflect (vp4_work p.2 + 1) nA N)
  gate_unitary := by
    intro N nA p s hs V hV
    subst s
    exact vp4_oneRound_legal _ _ _
      (fun M hm => vp4_ordinaryAlg.gate_unitary N nA p _ hm M rfl)
      (vp4_signGate_unitary _) (vp4_signGate_unitary _) V hs

theorem vp4_nearAlg_counts (N nA : ℕ) (β : ℝ) (m : ℕ) :
    vp4_nearAlg.queriesA N nA (β,m) = 6*m ∧
    vp4_nearAlg.queriesB N nA (β,m) = 6*m := by
  have hc := vp4_ordinary_counts N nA β m
  have h := vp4_oneRound_counts (vp4_ordinarySteps N nA (β,m))
    (vp4_goodFlip (vp4_work m + 1) nA N)
    (vp4_inputReflect (vp4_work m + 1) nA N)
  change vp4_ordinaryAlg.queriesA N nA (β,m) = _ ∧
    vp4_ordinaryAlg.queriesB N nA (β,m) = _ at hc
  change vp4_nearAlg.queriesA N nA (β,m) = 3 * vp4_ordinaryAlg.queriesA N nA (β,m) ∧
    vp4_nearAlg.queriesB N nA (β,m) = 3 * vp4_ordinaryAlg.queriesB N nA (β,m) at h
  simp only [hc.1, hc.2] at h
  convert h using 2 <;> omega

end VP4AmplAlg

section VP4AmplSemantic
open Matrix
open scoped ComplexConjugate

def vp4_boolProj {H : Type} [DecidableEq H] (p : H → Bool) : Matrix H H ℂ :=
  Matrix.diagonal (fun i => if p i then 1 else 0)

theorem vp4_boolProj_properties {H : Type} [Fintype H] [DecidableEq H]
    (p : H → Bool) :
    (vp4_boolProj p).IsHermitian ∧ vp4_boolProj p * vp4_boolProj p = vp4_boolProj p := by
  constructor
  · change (vp4_boolProj p)ᴴ = _
    rw [vp4_boolProj, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    cases h : p i <;> simp [h]
  · simp only [vp4_boolProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases h : p i <;> simp [h]

theorem vp4_signGate_as_flip {H : Type} [DecidableEq H] (p : H → Bool) :
    vp4_signGate p = 1 - (2 : ℂ) • vp4_boolProj p := by
  ext i j
  by_cases h : i = j
  · subst j
    cases e : p i <;> norm_num [vp4_signGate, vp4_boolProj, e]
  · simp [vp4_signGate, vp4_boolProj, Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]

theorem vp4_input_reflect_general {H : Type} [DecidableEq H] (i₀ : H) :
    vp4_signGate (fun i => !(decide (i = i₀))) =
      (2 : ℂ) • vecMulVec (Pi.single (M := fun _ => ℂ) i₀ (1 : ℂ)) (star (Pi.single (M := fun _ => ℂ) i₀ (1 : ℂ))) - 1 := by
  ext i j
  by_cases hi : i = i₀ <;> by_cases hj : j = i₀
  · subst i; subst j
    norm_num [vp4_signGate, vecMulVec_apply, Pi.single_apply]
  · subst i
    simp [vp4_signGate, vecMulVec_apply, Pi.single_apply, Matrix.one_apply, hj, Ne.symm hj]
  · subst j
    simp [vp4_signGate, vecMulVec_apply, Pi.single_apply, Matrix.one_apply, hi, Ne.symm hi]
  · by_cases h : i = j
    · subst j
      simp [vp4_signGate, vecMulVec_apply, Pi.single_apply, hi]
    · simp [vp4_signGate, vecMulVec_apply, Pi.single_apply, Matrix.one_apply, hi, hj, h, Ne.symm h]

theorem vp4_conjugate_rankone {H : Type} [Fintype H] [DecidableEq H]
    (V : Matrix H H ℂ) (hV : V * Vᴴ = 1) (e : H → ℂ) :
    V * ((2 : ℂ) • vecMulVec e (star e) - 1) * Vᴴ =
     (2 : ℂ) • vecMulVec (V *ᵥ e) (star (V *ᵥ e)) - 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hV, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

end VP4AmplSemantic

section VP4AmplOutput
open Matrix
open scoped ComplexConjugate InnerProductSpace
theorem vp4_one_grover_margin (p : ℝ) (hl : 1/5 ≤ p) (hu : p ≤ 3/10) :
    0 < 3 - 4*p ∧ 1/2 < p * (3-4*p)^2 := by
  have hp : 0 ≤ p := by linarith
  have hg : 9/5 ≤ 3-4*p := by linarith
  have hsq : (9/5:ℝ)^2 ≤ (3-4*p)^2 := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hg
  refine ⟨by linarith, ?_⟩
  have hle := mul_le_mul hl hsq (sq_nonneg (9/5:ℝ)) hp
  norm_num at hle
  linarith


/-- The near-unit norm-estimate regime needs only one ordinary Grover
iteration; its positive output multiplier does not introduce an unknown phase. -/
theorem vp4_near_filter_good (t ε a : ℝ) (ht0 : 4/5 ≤ t) (ht1 : t ≤ 5/4)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1/32)
    (ha : |a - t/(1+t^2)| ≤ ε * (t/(1+t^2))) :
    1/5 ≤ a^2 ∧ a^2 ≤ 3/10 := by
  let q := t/(1+t^2)
  have hd : 0 < 1+t^2 := by positivity
  have hql : 20/41 ≤ q := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht0) (sub_nonneg.mpr ht1)]
  have hqu : q ≤ 1/2 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg (t-1)]
  have hq0 : 0 ≤ q := by linarith
  change |a-q| ≤ ε*q at ha
  have he := mul_le_mul_of_nonneg_right hε1 hq0
  have he' := mul_le_mul_of_nonneg_left hqu (by norm_num : 0 ≤ (1/32:ℝ))
  have hal : 9/20 ≤ a := by linarith [(abs_le.mp ha).1]
  have hau : a ≤ 21/40 := by linarith [(abs_le.mp ha).2]
  have h0 : 0 ≤ a := by linarith
  have hl := (sq_le_sq₀ (by norm_num : 0 ≤ (9/20:ℝ)) h0).mpr hal
  have hu := (sq_le_sq₀ h0 (by norm_num : 0 ≤ (21/40:ℝ))).mpr hau
  constructor <;> linarith

/-- One good-space flip followed by reflection about the current state
multiplies the success vector by a real polynomial of its success probability. -/
theorem vp4_grover_good_component {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hPH : P.IsHermitian) (hPP : P * P = P)
    (v : I → ℂ) (hv : star v ⬝ᵥ v = 1) :
    let u := P *ᵥ v
    let w := v - (2 : ℂ) • u
    P *ᵥ ((2 * (star v ⬝ᵥ w)) • v - w) =
      ((3 - 4 * (vnorm u ^ 2) : ℝ) : ℂ) • u := by
  let u := P *ᵥ v
  let w := v - (2 : ℂ) • u
  have hPu : P *ᵥ u = u := by change P *ᵥ (P *ᵥ v) = _; rw [mulVec_mulVec, hPP]
  have hu : star u ⬝ᵥ u = (vnorm u : ℂ) ^ 2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
    rfl
  have hq : star v ⬝ᵥ u = (vnorm u : ℂ)^2 := by
    rw [← hu]
    change _ = star (P *ᵥ v) ⬝ᵥ u
    rw [star_mulVec, ← dotProduct_mulVec, hPH.eq, hPu]
  have hd : star v ⬝ᵥ w = 1 - 2*(vnorm u : ℂ)^2 := by
    rw [show w = v - (2 : ℂ) • u from rfl, dotProduct_sub, dotProduct_smul, hv, hq, smul_eq_mul]
  have hPw : P *ᵥ w = u - (2 : ℂ) • u := by
    change P *ᵥ (v - (2 : ℂ) • u) = _
    rw [mulVec_sub, mulVec_smul, hPu]
  change P *ᵥ ((2 * (star v ⬝ᵥ w)) • v - w) =
    ((3 - 4 * (vnorm u ^ 2) : ℝ) : ℂ) • u
  rw [mulVec_sub, mulVec_smul, hd, hPw]
  change (2*(1 - 2*(vnorm u : ℂ)^2)) • u - (u - (2 : ℂ) • u) = _
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

open scoped Kronecker


theorem vp4_reflection_vector {H : Type} [Fintype H] [DecidableEq H] (v w : H → ℂ) :
    ((2 : ℂ) • vecMulVec v (star v) - 1) *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
  ext i
  simp [smul_eq_mul, mul_assoc]

theorem vp4_oneRound_good {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I]
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) (ss : List (QStep R a I))
    (p : R×a×I → Bool) (i₀ : R×a×I)
    (hV : let V := evalSteps ss OA Ob; V * Vᴴ = 1 ∧ Vᴴ * V = 1) :
    let e : R×a×I → ℂ := Pi.single (M := fun _ => ℂ) i₀ (1 : ℂ)
    let P := vp4_boolProj p
    let v := evalSteps ss OA Ob *ᵥ e
    let L := vp4_oneRound ss (vp4_signGate p) (vp4_signGate (fun i => !(decide (i = i₀))))
    P *ᵥ (evalSteps L OA Ob *ᵥ e) = ((3 - 4 * vnorm (P *ᵥ v)^2 : ℝ) : ℂ) • (P *ᵥ v) := by
  let V := evalSteps ss OA Ob
  let e := Pi.single (M := fun _ => ℂ) i₀ (1 : ℂ)
  let P := vp4_boolProj p
  let v := V *ᵥ e
  let J := vp4_signGate (fun i => !(decide (i = i₀)))
  have hJ : V * J * Vᴴ = (2 : ℂ) • vecMulVec v (star v) - 1 := by
    dsimp only [J,v]
    rw [vp4_input_reflect_general, vp4_conjugate_rankone V hV.1]
  have hv : star v ⬝ᵥ v = 1 := by
    change star (V *ᵥ e) ⬝ᵥ (V *ᵥ e) = 1
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV.2, one_mulVec]
    simp [e, dotProduct, Pi.single_apply]
  have hP := vp4_boolProj_properties p
  change P *ᵥ (evalSteps (vp4_oneRound ss (vp4_signGate p) J) OA Ob *ᵥ e) = _
  rw [vp4_oneRound_eval]
  change P *ᵥ (((V * J * Vᴴ) * vp4_signGate p * V) *ᵥ e) = _
  rw [hJ, ← mulVec_mulVec, ← mulVec_mulVec]
  change P *ᵥ (((2 : ℂ) • vecMulVec v (star v) - 1) *ᵥ (vp4_signGate p *ᵥ v)) = _
  have hw : vp4_signGate p *ᵥ v = v - (2 : ℂ) • (P *ᵥ v) := by
    rw [vp4_signGate_as_flip, sub_mulVec, one_mulVec, smul_mulVec]
  rw [vp4_reflection_vector, hw]
  exact vp4_grover_good_component P hP.1 hP.2 v hv

end VP4AmplOutput


section VP4Wire
open Matrix
open scoped ComplexConjugate

theorem vp4_bd_unitary {K H : Type} [Fintype K] [Fintype H]
    [DecidableEq K] [DecidableEq H] (M : K → Matrix H H ℂ)
    (h : ∀ k, (M k)ᴴ * M k = 1) : (vp_bd M)ᴴ * vp_bd M = 1 := by
  rw [vp_bd_star, vp_bd_mul]
  simp_rw [h]
  exact vp_bd_one

theorem vp4_adjIf_unitary {H : Type} [Fintype H] [DecidableEq H]
    (M : Matrix H H ℂ) (hM : Mᴴ * M = 1) (adj : Bool) :
    (adjIf adj M)ᴴ * adjIf adj M = 1 := by
  cases adj
  · exact hM
  · change Mᴴᴴ * Mᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hM)

theorem vp4_callB_mask {R a I : Type} [DecidableEq R] [DecidableEq a]
    [DecidableEq I] (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (d : Bool) (C : Finset (R×a)) :
    (QStep.callB d C).toMatrix OA Ob =
      vp_bd (fun r => vp_bd (fun j => if (r,j) ∈ C then adjIf d Ob else 1)) := by
  ext ⟨r,j,i⟩ ⟨r',j',i'⟩
  by_cases h : r = r' <;> by_cases h' : j = j' <;> by_cases hc : (r,j) ∈ C <;>
    simp [QStep.toMatrix, vp_bd, h, h', hc] at * <;> simp_all

theorem vp4_qStep_unitary {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I]
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (s : QStep R a I)
    (hs : ∀ V, s = .gate V → V ∈ unitaryGroup _ ℂ) :
    s.toMatrix OA Ob ∈ unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (s.toMatrix OA Ob)ᴴ * s.toMatrix OA Ob = 1
  cases s with
  | gate V => exact Matrix.mem_unitaryGroup_iff'.mp (hs V rfl)
  | callA d C =>
    rw [vp4_callA]
    apply vp4_bd_unitary
    intro r
    by_cases h : r ∈ C
    · simpa only [if_pos h] using vp4_adjIf_unitary OA hOA d
    · simp [h]
  | callB d C =>
    rw [vp4_callB_mask]
    apply vp4_bd_unitary
    intro r
    apply vp4_bd_unitary
    intro j
    by_cases h : (r,j) ∈ C
    · simpa only [if_pos h] using vp4_adjIf_unitary Ob hOb d
    · simp [h]

theorem vp4_eval_unitary {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I]
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (ss : List (QStep R a I))
    (hs : ∀ s ∈ ss, ∀ V, s = .gate V → V ∈ unitaryGroup _ ℂ) :
    evalSteps ss OA Ob ∈ unitaryGroup _ ℂ := by
  induction ss with
  | nil => simpa [evalSteps] using (unitaryGroup (R×a×I) ℂ).one_mem
  | cons s ss ih =>
    have h₁ := vp4_qStep_unitary OA Ob hOA hOb s (hs s List.mem_cons_self)
    have h₂ := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    rw [show s::ss = [s]++ss from rfl, vp4_eval_append]
    simpa [evalSteps] using (unitaryGroup (R×a×I) ℂ).mul_mem h₂ h₁

def vp4_goodPred (R a I : ℕ) (k : Fin R × Fin a × Fin I) : Bool :=
  decide (k.1.val = 0 ∧ k.2.1.val = 0)

theorem vp4_project_coord {R a I : ℕ}
    (v : Fin R × Fin a × Fin I → ℂ) (k : Fin R × Fin a × Fin I) :
    (vp4_boolProj (vp4_goodPred R a I) *ᵥ v) k =
      if k.1.val = 0 ∧ k.2.1.val = 0 then v k else 0 := by
  rw [vp4_boolProj, Matrix.mulVec_diagonal]
  by_cases h : k.1.val = 0 ∧ k.2.1.val = 0 <;> simp [vp4_goodPred, h]

theorem vp4_project_good_norm {R a I : ℕ} [NeZero R] [NeZero a]
    (v : Fin R × Fin a × Fin I → ℂ) :
    vnorm (vp4_boolProj (vp4_goodPred R a I) *ᵥ v) = vnorm (fun i => v (0,0,i)) := by
  let f := vp4_boolProj (vp4_goodPred R a I) *ᵥ v
  let emb : Fin I ↪ Fin R × Fin a × Fin I :=
    ⟨fun i => (0,0,i), fun _ _ h => congrArg (fun k => k.2.2) h⟩
  have hs : ∀ k ∈ (Finset.univ : Finset (Fin R × Fin a × Fin I)),
      k ∉ Finset.univ.map emb → ‖f k‖^2 = 0 := by
    intro k _ hk
    have hz : ¬(k.1.val = 0 ∧ k.2.1.val = 0) := by
      intro hh
      apply hk
      apply Finset.mem_map.mpr
      refine ⟨k.2.2, Finset.mem_univ _, ?_⟩
      rcases k with ⟨r,j,i⟩
      have hr : r = 0 := Fin.val_eq_zero_iff.mp hh.1
      have hj : j = 0 := Fin.val_eq_zero_iff.mp hh.2
      subst r; subst j
      rfl
    change ‖(vp4_boolProj (vp4_goodPred R a I) *ᵥ v) k‖^2 = 0
    rw [vp4_project_coord, if_neg hz]
    simp
  have hh : vnorm f ^2 = vnorm (fun i : Fin I => v (0,0,i))^2 := by
    simp only [vnorm, EuclideanSpace.norm_sq_eq]
    change ∑ k, ‖f k‖^2 = ∑ i : Fin I, ‖v (0,0,i)‖^2
    rw [← Finset.sum_subset (f := fun k => ‖f k‖^2) (Finset.subset_univ _) hs,
      Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change ‖f (0,0,i)‖^2 = ‖v (0,0,i)‖^2
    simp [f, vp4_project_coord]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem vp4_nearAlg_output {N nA : ℕ} [NeZero N] [NeZero nA]
    (β : ℝ) (m : ℕ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) :
    let y := vp4_ordinaryAlg.output N nA (β,m) OA Ob
    vp4_nearAlg.output N nA (β,m) OA Ob =
      ((3 - 4 * vnorm y ^ 2 : ℝ) : ℂ) • y := by
  let R := vp4_work m+1
  let I₀ : Fin R × Fin nA × Fin N := (0,0,0)
  let p := vp4_goodPred R nA N
  let ss := vp4_ordinarySteps N nA (β,m)
  have hu := vp4_eval_unitary OA Ob hOA hOb ss
    (fun s hs V h => vp4_ordinaryAlg.gate_unitary N nA (β,m) s hs V h)
  have h := vp4_oneRound_good OA Ob ss p I₀
    ⟨Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mem_unitaryGroup_iff'.mp hu⟩
  dsimp only at h
  simp only [Matrix.mulVec_single_one] at h
  change vp4_boolProj (vp4_goodPred R nA N) *ᵥ _ =
    ((3 - 4 * vnorm (vp4_boolProj (vp4_goodPred R nA N) *ᵥ
      (evalSteps ss OA Ob).col I₀)^2 : ℝ) : ℂ) • _ at h
  rw [vp4_project_good_norm] at h
  have hj : vp4_signGate (fun i => !(decide (i = I₀))) = vp4_inputReflect R nA N := by
    unfold vp4_inputReflect
    congr 1
    funext k
    have he : (k = I₀) ↔ k.1.val = 0 ∧ k.2.1.val = 0 ∧ k.2.2.val = 0 := by
      rw [show I₀ = (0,0,0) from rfl, Prod.ext_iff, Prod.ext_iff]
      simp only [Fin.ext_iff, Fin.val_zero]
    simp only [he]
  rw [hj] at h
  funext i
  have hi := congrFun h (0,0,i)
  change (vp4_boolProj (vp4_goodPred R nA N) *ᵥ _) (0,0,i) =
    (((3 - 4 * vnorm (fun j => (evalSteps ss OA Ob).col I₀ (0,0,j))^2 : ℝ) : ℂ) •
      (vp4_boolProj (vp4_goodPred R nA N) *ᵥ (evalSteps ss OA Ob).col I₀)) (0,0,i) at hi
  simp only [Pi.smul_apply, vp4_project_coord, Fin.val_zero, true_and, if_true] at hi
  exact hi

end VP4Wire

section VP4NearSuccess
open Matrix
open scoped ComplexConjugate

theorem vp4_vnorm_real_smul {H : Type} [Fintype H] (c : ℝ) (v : H → ℂ) :
    vnorm ((c:ℂ) • v) = |c| * vnorm v := by
  simp [vnorm, WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem vp4_vnorm_reverse {H : Type} [Fintype H] (v w : H → ℂ) :
    |vnorm v - vnorm w| ≤ vnorm (v-w) := by
  simpa only [vnorm, WithLp.toLp_sub] using
    abs_norm_sub_norm_le (WithLp.toLp 2 v : EuclideanSpace ℂ H) (WithLp.toLp 2 w)

theorem vp4_vnorm_add {H : Type} [Fintype H] (v w : H → ℂ) :
    vnorm (v+w) ≤ vnorm v + vnorm w := by
  simpa only [vnorm, WithLp.toLp_add] using
    norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ H) (WithLp.toLp 2 w)

theorem vp4_normalize_pos_scale {H : Type} [Fintype H] (d : ℝ) (hd : 0 < d)
    (y : H → ℂ) (hy : 0 < vnorm y) :
    normalize ((d:ℂ) • y) = normalize y := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hy' : (vnorm y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [BeyondKappaQLS.normalize, vp4_vnorm_real_smul, abs_of_pos hd, Complex.ofReal_mul,
    smul_smul, BeyondKappaQLS.normalize]
  congr 1
  field_simp

theorem vp4_normalize_err {H : Type} [Fintype H] (y z : H → ℂ) (η : ℝ)
    (hy : 0 < vnorm y) (hz : 0 < vnorm z) (he : vnorm (y-z) ≤ η * vnorm z) :
    vnorm (normalize y - normalize z) ≤ 2 * η := by
  let a := vnorm y
  let b := vnorm z
  have ha : 0 < a := hy
  have hb : 0 < b := hz
  have hr : |a-b| ≤ η*b := (vp4_vnorm_reverse y z).trans he
  have hvec : normalize y - normalize z =
      ((a⁻¹-b⁻¹ : ℝ) : ℂ) • y + ((b⁻¹ : ℝ) : ℂ) • (y-z) := by
    rw [BeyondKappaQLS.normalize, BeyondKappaQLS.normalize, Complex.ofReal_sub,
      Complex.ofReal_inv, Complex.ofReal_inv, sub_smul, smul_sub]
    change ((a:ℂ)⁻¹) • y - ((b:ℂ)⁻¹) • z =
      ((a:ℂ)⁻¹) • y - ((b:ℂ)⁻¹) • y + (((b:ℂ)⁻¹) • y - ((b:ℂ)⁻¹) • z)
    abel
  have hscalar : a⁻¹-b⁻¹ = (b-a)/(a*b) := by field_simp
  have h₁ : |a⁻¹-b⁻¹| * a ≤ η := by
    rw [hscalar, abs_div, abs_of_pos (mul_pos ha hb), abs_sub_comm b a]
    have hcalc : |a-b|/(a*b)*a = |a-b|/b := by field_simp
    rw [hcalc]
    exact (div_le_iff₀ hb).2 hr
  have h₂ : |b⁻¹| * vnorm (y-z) ≤ η := by
    rw [abs_of_pos (inv_pos.mpr hb)]
    calc
      _ ≤ b⁻¹ * (η*b) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hb.le)
      _ = η := by field_simp
  rw [hvec]
  refine (vp4_vnorm_add _ _).trans ?_
  rw [vp4_vnorm_real_smul, vp4_vnorm_real_smul]
  change |a⁻¹-b⁻¹| * a + |b⁻¹| * vnorm (y-z) ≤ 2 * η
  linarith

theorem vp4_solution_norm_pos {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) : 0 < vnorm (BeyondKappaQLS.solution A b) := by
  have h : A *ᵥ BeyondKappaQLS.solution A b = b := by
    simp only [BeyondKappaQLS.solution, mulVec_mulVec, A.mul_nonsing_inv
      (A.isUnit_iff_isUnit_det.mp hi.1), one_mulVec]
  have hb : b ≠ 0 := by
    intro e
    have hn := hi.2.2.1
    rw [e] at hn
    simp [vnorm] at hn
  have hx : BeyondKappaQLS.solution A b ≠ 0 := by
    intro e
    rw [e, mulVec_zero] at h
    exact hb h.symm
  unfold vnorm
  exact norm_pos_iff.mpr (by simpa using hx)

theorem vp4_nearSucceeds {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (β α η : ℝ) (hβ : 0 < β) (hη : 0 < η)
    (hη₁ : η ≤ 1/32)
    (ht₀ : 4/5 ≤ β / vnorm (BeyondKappaQLS.solution A b))
    (ht₁ : β / vnorm (BeyondKappaQLS.solution A b) ≤ 5/4)
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    Succeeds (vp4_nearAlg.output N nA (β,vp4_degree α β η) OA Ob)
      (normalize (BeyondKappaQLS.solution A b)) (2*η) := by
  let x := BeyondKappaQLS.solution A b
  let n := vnorm x
  let s := β/(n^2+β^2)
  let y := vp4_ordinaryAlg.output N nA (β,vp4_degree α β η) OA Ob
  let z := (s:ℂ) • x
  let a := vnorm y
  let t := β / n
  have hn : 0 < n := vp4_solution_norm_pos A b OA Ob hi
  have hs : 0 < s := by dsimp [s]; positivity
  have hnormz : vnorm z = n*s := by
    change vnorm ((s:ℂ) • x) = n*s
    rw [vp4_vnorm_real_smul, abs_of_pos hs, mul_comm]
  have hz : 0 < vnorm z := by rw [hnormz]; exact mul_pos hn hs
  have hal := mul_le_mul_of_nonneg_left hα hn.le
  have hal' : vnorm ((A⁻¹)ᴴ *ᵥ x) ≤ n*α :=
    (vp4_normalized_scale (A⁻¹)ᴴ x hn).le.trans hal
  have he0 : vnorm (y-z) ≤ (η*n)*s := vp4_ordinary_relative A b OA Ob hi β α η hβ hη hal'
  have he : vnorm (y-z) ≤ η * vnorm z := by rw [hnormz, ← mul_assoc]; exact he0
  have hq : vnorm z = t/(1+t^2) := by
    rw [hnormz]
    dsimp [t,s]
    have hd : n^2 + β^2 ≠ 0 := by positivity
    have he : 1 + (β / n)^2 ≠ 0 := by positivity
    field_simp [hn.ne', hd, he]
    <;> ring
  have ha : |a-t/(1+t^2)| ≤ η*(t/(1+t^2)) := by
    rw [← hq]
    exact (vp4_vnorm_reverse y z).trans he
  obtain ⟨hp₀,hp₁⟩ := vp4_near_filter_good t η a ht₀ ht₁ hη.le hη₁ ha
  obtain ⟨hg,hprob⟩ := vp4_one_grover_margin (a^2) hp₀ hp₁
  have hy' : 0 < a := by
    have ha₀ : 0 ≤ a := norm_nonneg _
    by_contra! h
    have e : a = 0 := le_antisymm h ha₀
    rw [e] at hp₀
    norm_num at hp₀
  have hout := vp4_nearAlg_output β (vp4_degree α β η) OA Ob
    (Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.1.1)
    (Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.2.1)
  change vp4_nearAlg.output N nA (β,vp4_degree α β η) OA Ob =
    ((3-4*a^2 : ℝ) : ℂ) • y at hout
  rw [Succeeds, hout]
  constructor
  · rw [vp4_vnorm_real_smul, abs_of_pos hg, mul_pow]
    change 1/2 < (3-4*a^2)^2 * a^2
    rw [mul_comm]
    exact hprob
  · rw [vp4_normalize_pos_scale _ hg y hy', ← vp4_normalize_pos_scale s hs x hn]
    exact vp4_normalize_err y z η hy' hz he

end VP4NearSuccess

section VP4NearBranch

def vp4_nearParams (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℕ :=
  (p.2.1, vp4_degree p.1 p.2.1 (min (1/32) p.2.2.1))

noncomputable def vp4_nearBranch : QueryAlg (ℝ × ℝ × ℝ × ℝ) where
  work := fun N nA p => vp4_nearAlg.work N nA (vp4_nearParams p)
  steps := fun N nA p => vp4_nearAlg.steps N nA (vp4_nearParams p)
  gate_unitary := fun N nA p => vp4_nearAlg.gate_unitary N nA (vp4_nearParams p)

theorem vp4_nearBranch_leading (δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ A₀ : ℝ,
      ∀ αx α ε : ℝ, 0 < ε → ε < 1/32 → X₀ ≤ αx → A₀ ≤ α →
      ∀ N nA : ℕ, ∀ μ : ℝ,
        |(vp4_nearBranch.queriesA N nA (α,αx,ε,μ):ℝ)*ε/α - 3| ≤ δ ∧
        |(vp4_nearBranch.queriesB N nA (α,αx,ε,μ):ℝ)*ε/α - 3| ≤ δ := by
  refine ⟨6/δ,12/δ,?_⟩
  intro β α ε hε hε₁ hβ hα N nA μ
  have hβ₀ : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hα₀ : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hx : 3 / β ≤ δ/2 := by
    apply (div_le_iff₀ hβ₀).mpr
    have hh := (div_le_iff₀ hδ).mp hβ
    nlinarith
  have ha : 6 * ε / α ≤ δ/2 := by
    apply (div_le_iff₀ hα₀).mpr
    have hh := (div_le_iff₀ hδ).mp hα
    linarith
  have h := vp4_three_pass_uniform α β ε hα₀ hβ₀ hε
  have hs : min (1/32:ℝ) ε = ε := min_eq_right hε₁.le
  have hc := vp4_nearAlg_counts N nA β (vp4_degree α β ε)
  constructor
  · change |(vp4_nearAlg.queriesA N nA (β,vp4_degree α β (min (1/32) ε)):ℝ)*ε/α-3| ≤ _
    rw [hs, hc.1, Nat.cast_mul, Nat.cast_ofNat]
    exact h.trans (by linarith)
  · change |(vp4_nearAlg.queriesB N nA (β,vp4_degree α β (min (1/32) ε)):ℝ)*ε/α-3| ≤ _
    rw [hs, hc.2, Nat.cast_mul, Nat.cast_ofNat]
    exact h.trans (by linarith)

theorem vp4_nearBranch_success {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (α β ε μ : ℝ) (hμ₀ : 1 ≤ μ) (hμ₁ : μ ≤ 5/4)
    (hε : 0 < ε) (ht : IsNormApprox μ β (BeyondKappaQLS.solution A b))
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    Succeeds (vp4_nearBranch.output N nA (α,β,ε,μ) OA Ob)
      (normalize (BeyondKappaQLS.solution A b)) (2*ε) := by
  let η := min (1/32:ℝ) ε
  have hη : 0 < η := lt_min (by norm_num) hε
  have hμ : 0 < μ := by linarith
  have hmin : 4/5 ≤ 1/μ := by
    apply (le_div_iff₀ hμ).mpr
    linarith
  have ht₀ := hmin.trans ht.1
  have ht₁ := ht.2.trans hμ₁
  have hn := vp4_solution_norm_pos A b OA Ob hi
  have hβ := (lt_div_iff₀ hn).mp ((by norm_num : (0:ℝ) < 4/5).trans_le ht₀)
  have h := vp4_nearSucceeds A b OA Ob hi β α η (by simpa using hβ) hη
    (min_le_left _ _) ht₀ ht₁ hα
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))⟩


end VP4NearBranch


section VP4NearCost
open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

theorem vp4_op_bound {H : Type} [Fintype H] [DecidableEq H]
    (M : Matrix H H ℂ) (x : H → ℂ) : vnorm (M *ᵥ x) ≤ opNorm M * vnorm x := by
  simpa only [vnorm, opNorm, Matrix.toEuclideanCLM_toLp] using
    (Matrix.toEuclideanCLM (n := H) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 x : EuclideanSpace ℂ H)

theorem vp4_near_lower {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (α : ℝ)
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    1 ≤ vnorm (BeyondKappaQLS.solution A b) ∧ 1 ≤ α := by
  let x := BeyondKappaQLS.solution A b
  let w := normalize x
  have hx := vp4_solution_norm_pos A b OA Ob hi
  have hi' := A.isUnit_iff_isUnit_det.mp hi.1
  have hAx : A *ᵥ x = b := by
    simp [x, BeyondKappaQLS.solution, mulVec_mulVec, A.mul_nonsing_inv hi']
  have hAw : Aᴴ *ᵥ ((A⁻¹)ᴴ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← Matrix.conjTranspose_mul, A.nonsing_inv_mul hi',
      Matrix.conjTranspose_one, one_mulVec]
  have hn : opNorm Aᴴ ≤ 1 := by
    unfold opNorm
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact hi.2.1
  have hw : vnorm w = 1 := by
    change vnorm (((vnorm x:ℂ)⁻¹) • x) = 1
    rw [← Complex.ofReal_inv, vp4_vnorm_real_smul, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  constructor
  · have h := (vp4_op_bound A x).trans
      (mul_le_mul_of_nonneg_right hi.2.1 (show 0 ≤ vnorm x from norm_nonneg _))
    rwa [hAx, hi.2.2.1, one_mul] at h
  · have h := (vp4_op_bound Aᴴ ((A⁻¹)ᴴ *ᵥ w)).trans
      (mul_le_mul_of_nonneg_right hn (show 0 ≤ vnorm ((A⁻¹)ᴴ *ᵥ w) from norm_nonneg _))
    rw [hAw, hw, one_mul] at h
    exact h.trans hα

theorem vp4_near_cost (α β ε : ℝ) (hα : 1 ≤ α) (hβ : 4/5 ≤ β)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    (6*(vp4_degree α β (min (1/32) ε):ℝ)) ≤ 224*α/ε := by
  let η := min (1/32:ℝ) ε
  have hη : 0 < η := lt_min (by norm_num) hε
  have hη₁ : η ≤ 1/32 := min_le_left _ _
  have hα₀ : 0 < α := by linarith
  have hβ₀ : 0 < β := by linarith
  have h := vp4_three_pass_uniform α β η hα₀ hβ₀ hη
  have hβ' : 3/β ≤ 15/4 := (div_le_iff₀ hβ₀).mpr (by linarith)
  have hα' : 6*η/α ≤ 3/16 := (div_le_iff₀ hα₀).mpr (by linarith)
  have h7 : (6*(vp4_degree α β η:ℝ))*η/α ≤ 7 := by linarith [(le_abs_self _).trans h]
  have heη : ε ≤ 32*η := by
    dsimp only [η]
    rcases le_total (1/32:ℝ) ε with hl | hl
    · rw [min_eq_left hl]; linarith
    · rw [min_eq_right hl]; linarith
  apply (le_div_iff₀ hε).mpr
  have hh := mul_le_mul_of_nonneg_left heη
    (show 0 ≤ 6*(vp4_degree α β η:ℝ) by positivity)
  have h7' := (div_le_iff₀ hα₀).mp h7
  change 6*(vp4_degree α β η:ℝ)*ε ≤ _
  linarith only [hh,h7',
    show 6*(vp4_degree α β η:ℝ)*(32*η) = 32*(6*(vp4_degree α β η:ℝ)*η) by ring]

theorem vp4_nearBranch_151 {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (α β ε μ : ℝ) (hμ₀ : 1 ≤ μ) (hμ₁ : μ ≤ 5/4)
    (hε : 0 < ε) (hε₁ : ε < 1) (ht : IsNormApprox μ β (BeyondKappaQLS.solution A b))
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    Succeeds (vp4_nearBranch.output N nA (α,β,ε,μ) OA Ob)
      (normalize (BeyondKappaQLS.solution A b)) (2*ε) ∧
    (vp4_nearBranch.queriesA N nA (α,β,ε,μ):ℝ) ≤ 224*α/ε ∧
    (vp4_nearBranch.queriesB N nA (α,β,ε,μ):ℝ) ≤ 224*α/ε := by
  obtain ⟨hn,ha⟩ := vp4_near_lower A b OA Ob hi α hα
  have hμ : 0 < μ := by linarith
  have h4 : 4/5 ≤ 1/μ := (le_div_iff₀ hμ).mpr (by linarith)
  have ht₀ := (le_div_iff₀ (by linarith : 0 < vnorm (BeyondKappaQLS.solution A b))).mp (h4.trans ht.1)
  have hb : 4/5 ≤ β := by linarith
  have hc := vp4_near_cost α β ε ha hb hε hε₁
  have hcounts := vp4_nearAlg_counts N nA β (vp4_degree α β (min (1/32) ε))
  refine ⟨vp4_nearBranch_success A b OA Ob hi α β ε μ hμ₀ hμ₁ hε ht hα, ?_, ?_⟩
  · change (vp4_nearAlg.queriesA N nA (β,vp4_degree α β (min (1/32) ε)):ℝ) ≤ _
    simpa only [hcounts.1, Nat.cast_mul, Nat.cast_ofNat] using hc
  · change (vp4_nearAlg.queriesB N nA (β,vp4_degree α β (min (1/32) ε)):ℝ) ≤ _
    simpa only [hcounts.2, Nat.cast_mul, Nat.cast_ofNat] using hc

end VP4NearCost


section VP4RoutedQSteps
open Matrix
open scoped ComplexConjugate
variable {J R a I : Type} [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype I] [DecidableEq I]
local notation "L" => (R × a × I)
abbrev vp4_saved (R a I : Type) (j₀ : J) := ({i : J // i ≠ j₀} → (R × a × I))
abbrev vp4_shared (R a I : Type) (j₀ : J) := vp4_saved R a I j₀ × R
noncomputable instance vp4_savedDec (j₀ : J) : DecidableEq (vp4_saved R a I j₀) := Classical.decEq _

def vp4_qSwap (j₀ j : J) : QStep (vp4_shared R a I j₀) a I :=
  .gate ((vp4_physical_swap (R:=R) (A:=a) (I:=I) j₀ j).permMatrix ℂ)

def vp4_qUnswap (j₀ j : J) : QStep (vp4_shared R a I j₀) a I :=
  .gate (((vp4_physical_swap (R:=R) (A:=a) (I:=I) j₀ j)⁻¹).permMatrix ℂ)

def vp4_sampleSteps (j₀ : J) (order : List J) (c : J → List (QStep R a I)) :
    List (QStep (vp4_shared R a I j₀) a I) :=
  order.flatMap (fun j => vp4_route (vp4_qSwap j₀ j) (vp4_qUnswap j₀ j)
    (vp4_qLift (K:=vp4_saved R a I j₀)) (c j))

theorem vp4_qLift_port (j₀ : J) (OA : Matrix (a×I) (a×I) ℂ)
    (Ob : Matrix I I ℂ) (s : QStep R a I) :
    (vp4_qLift (K:=vp4_saved R a I j₀) s).toMatrix OA Ob = vp4_portHom j₀ (s.toMatrix OA Ob) := by
  rw [vp4_qLift_eval, ← vp4_port_gate j₀]
  ext x y
  rw [vp4_liftGate_entries]
  rfl

theorem vp4_sampleSteps_exact (j₀ : J) (order : List J)
    (c : J → List (QStep R a I)) (hd : order.Nodup) (hall : ∀ i, i ∈ order)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) :
    let b := vp4_physical_basis (R:=R) (A:=a) (I:=I) j₀
    evalSteps (vp4_sampleSteps j₀ order c) OA Ob =
      Matrix.reindex b b (vp4_tensor_matrix (fun _ : J => L) (fun j => evalSteps (c j) OA Ob)) ∧
    (vp4_sampleSteps j₀ order c).countP QStep.isCallA =
      (order.map fun j => (c j).countP QStep.isCallA).sum ∧
    (vp4_sampleSteps j₀ order c).countP QStep.isCallB =
      (order.map fun j => (c j).countP QStep.isCallB).sum := by
  exact vp4_compile_shared_port j₀ (QStep.toMatrix OA Ob) (QStep.toMatrix OA Ob)
    QStep.isCallA QStep.isCallB QStep.isCallA QStep.isCallB
    (vp4_qLift (K:=vp4_saved R a I j₀)) (vp4_qSwap j₀) (vp4_qUnswap j₀) c order hd hall
    (vp4_qLift_port j₀ OA Ob)
    (by intro s; cases s <;> rfl) (by intro s; cases s <;> rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl⟩) (by intro j; rfl)
    (by intro j; simp only [vp4_qUnswap, QStep.toMatrix])

def vp4_gateOK {S : Type} [Fintype S] [DecidableEq S] (s : QStep S a I) : Prop :=
  ∀ V, s = QStep.gate V → V ∈ unitaryGroup _ ℂ

theorem vp4_sampleSteps_legal (j₀ : J) (order : List J) (c : J → List (QStep R a I))
    (hc : ∀ j s, s ∈ c j → vp4_gateOK s) :
    ∀ s ∈ vp4_sampleSteps j₀ order c, vp4_gateOK s := by
  apply vp4_routes_legal vp4_gateOK vp4_gateOK (vp4_qLift (K:=vp4_saved R a I j₀))
  · intro s hs V he
    cases s with
    | gate M =>
      have h := QStep.gate.inj he
      rw [← h]
      exact vp4_qLiftGate_unitary M (hs M rfl)
    | callA d C => cases he
    | callB d C => cases he
  · intro j V he
    rw [← QStep.gate.inj he]
    exact vp4_physical_swap_legal j₀ j
  · intro j V he
    rw [← QStep.gate.inj he]
    exact vp4_permutation_legal _
  · exact hc

theorem vp4_sampleSteps_amplitude (j₀ : J) (order : List J)
    (c : J → List (QStep R a I)) (hd : order.Nodup) (hall : ∀ i, i ∈ order)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) (r : R) (b : a) (i : I) (out : J → L) :
    evalSteps (vp4_sampleSteps j₀ order c) OA Ob
      (vp4_physical_basis j₀ out) ((fun _ => (r,b,i),r),b,i) =
      ∏ j, evalSteps (c j) OA Ob (out j) (r,b,i) := by
  rw [(vp4_sampleSteps_exact j₀ order c hd hall OA Ob).1]
  exact vp4_routed_amplitude j₀ (fun j => evalSteps (c j) OA Ob) r b i out

theorem vp4_sampleSteps_mass (j₀ : J) (order : List J)
    (c : J → List (QStep R a I)) (hd : order.Nodup) (hall : ∀ i, i ∈ order)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) (r : R) (b : a) (i : I) (out : J → L) :
    ‖evalSteps (vp4_sampleSteps j₀ order c) OA Ob
      (vp4_physical_basis j₀ out) ((fun _ => (r,b,i),r),b,i)‖^2 =
      ∏ j, ‖evalSteps (c j) OA Ob (out j) (r,b,i)‖^2 := by
  rw [vp4_sampleSteps_amplitude j₀ order c hd hall]
  rw [norm_prod]
  exact (Finset.prod_pow _ _ _).symm

end VP4RoutedQSteps

section VP4SamplingMass
open Matrix
open scoped ComplexConjugate
variable {J H : Type} [Fintype J] [DecidableEq J] [Fintype H]

/-- Marginalization of an actual tensor-output law over a bit pattern. -/
theorem vp4_coordinate_pattern_mass (w : J → H → ℝ)
    (good : J → H → Bool) (bits : J → Bool) :
    (∑ f : J → H, if (∀ j, good j (f j) = bits j) then ∏ j, w j (f j) else 0) =
      ∏ j, ∑ x : H, if good j x = bits j then w j x else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : ∀ j, good j (f j) = bits j
  · simp [h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

theorem vp4_basis_mass_sum {K : Type} [Fintype K] [DecidableEq K]
    (V : Matrix K K ℂ) (hV : Vᴴ*V=1) (start : K) :
    (∑ k, ‖V k start‖^2) = 1 := by
  have h := congrFun (congrFun hV start) start
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def, Complex.conj_mul'] using h

theorem vp4_good_flag_mass {R a I : ℕ} [NeZero R] [NeZero a]
    (v : Fin R × Fin a × Fin I → ℂ) :
    (∑ k, if vp4_goodPred R a I k = true then ‖v k‖^2 else 0) =
      vnorm (fun i : Fin I => v (0,0,i))^2 := by
  rw [← vp4_project_good_norm]
  simp only [vnorm, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  change _ = ‖(vp4_boolProj (vp4_goodPred R a I) *ᵥ v) k‖^2
  rw [vp4_project_coord]
  simp only [vp4_goodPred, decide_eq_true_eq]
  split <;> simp

theorem vp4_bad_flag_mass {R a I : ℕ} [NeZero R] [NeZero a]
    (v : Fin R × Fin a × Fin I → ℂ) (h : ∑ k, ‖v k‖^2 = 1) :
    (∑ k, if vp4_goodPred R a I k = false then ‖v k‖^2 else 0) =
      1 - vnorm (fun i : Fin I => v (0,0,i))^2 := by
  have hsum :
      (∑ k, if vp4_goodPred R a I k = false then ‖v k‖^2 else 0) +
      (∑ k, if vp4_goodPred R a I k = true then ‖v k‖^2 else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← h]
    apply Finset.sum_congr rfl
    intro k _
    cases e : vp4_goodPred R a I k <;> simp [e]
  rw [vp4_good_flag_mass v] at hsum
  linarith

theorem vp4_sampleSteps_Bernoulli {R a I : ℕ} [NeZero R] [NeZero a] [NeZero I]
    (j₀ : J) (order : List J) (c : J → List (QStep (Fin R) (Fin a) (Fin I)))
    (hd : order.Nodup) (hall : ∀ i, i ∈ order)
    (OA : Matrix (Fin a×Fin I) (Fin a×Fin I) ℂ) (Ob : Matrix (Fin I) (Fin I) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1)
    (hc : ∀ j s, s ∈ c j → vp4_gateOK s) (bits : J → Bool) :
    let p j := vnorm (fun i => evalSteps (c j) OA Ob (0,0,i) (0,0,0))^2
    (∑ f : J → Fin R × Fin a × Fin I,
      if ∀ j, vp4_goodPred R a I (f j) = bits j then
        ‖evalSteps (vp4_sampleSteps j₀ order c) OA Ob
          (vp4_physical_basis j₀ f) ((fun _ => (0,0,0),0),0,0)‖^2 else 0) =
      ∏ j, if bits j then p j else 1-p j := by
  classical
  dsimp only
  simp_rw [vp4_sampleSteps_mass j₀ order c hd hall]
  rw [vp4_coordinate_pattern_mass
    (fun j (k : Fin R × Fin a × Fin I) => ‖evalSteps (c j) OA Ob k (0,0,0)‖^2)
    (fun _ => vp4_goodPred R a I) bits]
  apply Finset.prod_congr rfl
  intro j _
  let v := fun k => evalSteps (c j) OA Ob k (0,0,0)
  have hV := Matrix.mem_unitaryGroup_iff'.mp (vp4_eval_unitary OA Ob hOA hOb (c j) (hc j))
  have h := vp4_basis_mass_sum (evalSteps (c j) OA Ob) hV (0,0,0)
  cases e : bits j
  · simpa only [e, Bool.false_eq_true, if_false] using vp4_bad_flag_mass v h
  · simpa only [e, if_true] using vp4_good_flag_mass v

end VP4SamplingMass

section VP4PlatformCalibration
open Matrix
abbrev vp4_jobs (k : ℕ) := Fin (k+1)
abbrev vp4_calIndex (N nA m k : ℕ) :=
  vp4_shared (Fin (vp4_work m+1)) (Fin nA) (Fin N) (0 : vp4_jobs k)

def vp4_calWork (N nA m k : ℕ) : ℕ := Fintype.card (vp4_calIndex N nA m k) - 1

noncomputable def vp4_calEquiv (N nA m k : ℕ) [NeZero N] [NeZero nA] :
    vp4_calIndex N nA m k ≃ Fin (vp4_calWork N nA m k + 1) := by
  classical
  have hc : 0 < Fintype.card (vp4_calIndex N nA m k) := Fintype.card_pos_iff.mpr
    ⟨(fun _ => (0,0,0),0)⟩
  have he : Fintype.card (vp4_calIndex N nA m k) = vp4_calWork N nA m k + 1 := by
    unfold vp4_calWork
    omega
  let E := (Fintype.equivFin (vp4_calIndex N nA m k)).trans (finCongr he)
  exact E.trans (Equiv.swap (E (fun _ => (0,0,0),0)) 0)

theorem vp4_calEquiv_zero (N nA m k : ℕ) [NeZero N] [NeZero nA] :
    vp4_calEquiv N nA m k (fun _ => (0,0,0),0) = 0 := by
  simp [vp4_calEquiv]

noncomputable def vp4_calOrder (k : ℕ) : List (vp4_jobs k) :=
  List.ofFn id

theorem vp4_calOrder_ok (k : ℕ) :
    (vp4_calOrder k).Nodup ∧ ∀ j, j ∈ vp4_calOrder k := by
  exact ⟨List.nodup_ofFn_ofInjective (fun _ _ h => h), fun j => List.mem_ofFn.mpr ⟨j,rfl⟩⟩

noncomputable def vp4_calRaw (N nA : ℕ) (p : ℝ × ℕ × ℕ) : List (QStep (vp4_calIndex N nA p.2.1 p.2.2) (Fin nA) (Fin N)) :=
  vp4_sampleSteps (0 : vp4_jobs p.2.2) (vp4_calOrder p.2.2)
    (fun _ => vp4_ordinarySteps N nA (p.1,p.2.1))

theorem vp4_calRaw_legal (N nA : ℕ) (p : ℝ × ℕ × ℕ) :
    ∀ s ∈ vp4_calRaw N nA p, vp4_gateOK s :=
  vp4_sampleSteps_legal _ _ _ (fun _ s hs V e => vp4_ordinaryAlg.gate_unitary N nA (p.1,p.2.1) s hs V e)

noncomputable def vp4_calSteps (N nA : ℕ) (p : ℝ × ℕ × ℕ) :
    List (QStep (Fin (vp4_calWork N nA p.2.1 p.2.2 + 1)) (Fin nA) (Fin N)) :=
  if h : N ≠ 0 ∧ nA ≠ 0 then
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    (vp4_calRaw N nA p).map (vp4_reindex_step (vp4_calEquiv N nA p.2.1 p.2.2))
  else List.replicate ((p.2.2+1)*(2*p.2.1)) (.callA false ∅) ++
    List.replicate ((p.2.2+1)*(2*p.2.1)) (.callB false ∅)

noncomputable def vp4_calAlg : QueryAlg (ℝ × ℕ × ℕ) where
  work := fun N nA p => vp4_calWork N nA p.2.1 p.2.2
  steps := vp4_calSteps
  gate_unitary := by
    intro N nA p s hs V hV
    unfold vp4_calSteps at hs
    split at hs
    · rename_i h
      letI : NeZero N := ⟨h.1⟩
      letI : NeZero nA := ⟨h.2⟩
      exact vp4_reindex_legal _ _ (vp4_calRaw_legal N nA p) s hs V hV
    · simp only [List.mem_append, List.mem_replicate] at hs
      rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hV

theorem vp4_calRaw_counts (N nA : ℕ) (p : ℝ × ℕ × ℕ) :
    (vp4_calRaw N nA p).countP QStep.isCallA = (p.2.2+1)*(2*p.2.1) ∧
    (vp4_calRaw N nA p).countP QStep.isCallB = (p.2.2+1)*(2*p.2.1) := by
  obtain ⟨hd,ha⟩ := vp4_calOrder_ok p.2.2
  have h := (vp4_sampleSteps_exact (0 : vp4_jobs p.2.2) (vp4_calOrder p.2.2)
    (fun _ => vp4_ordinarySteps N nA (p.1,p.2.1)) hd ha
    (0 : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (0 : Matrix (Fin N) (Fin N) ℂ)).2
  have hc := vp4_ordinary_counts N nA p.1 p.2.1
  change (vp4_ordinarySteps N nA (p.1,p.2.1)).countP QStep.isCallA = 2*p.2.1 ∧
    (vp4_ordinarySteps N nA (p.1,p.2.1)).countP QStep.isCallB = 2*p.2.1 at hc
  have hl : (vp4_calOrder p.2.2).length = p.2.2+1 := by
    rw [vp4_calOrder, List.length_ofFn]
  simpa only [vp4_calRaw, hc.1, hc.2, List.map_const', List.sum_replicate, hl, nsmul_eq_mul, Nat.cast_id] using h

theorem vp4_calAlg_counts (N nA : ℕ) (p : ℝ × ℕ × ℕ) :
    vp4_calAlg.queriesA N nA p = (p.2.2+1)*(2*p.2.1) ∧
    vp4_calAlg.queriesB N nA p = (p.2.2+1)*(2*p.2.1) := by
  change (vp4_calSteps N nA p).countP QStep.isCallA = _ ∧
    (vp4_calSteps N nA p).countP QStep.isCallB = _
  unfold vp4_calSteps
  split
  · rename_i h
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    have hc := vp4_reindex_counts (vp4_calEquiv N nA p.2.1 p.2.2) (vp4_calRaw N nA p)
    exact ⟨hc.1.trans (vp4_calRaw_counts N nA p).1, hc.2.trans (vp4_calRaw_counts N nA p).2⟩
  · simp [List.countP_append,List.countP_replicate,QStep.isCallA,QStep.isCallB]

end VP4PlatformCalibration

end
end
end T4Sample

namespace T4Calibration
set_option autoImplicit false
noncomputable section
open BeyondKappaQLS
open scoped ComplexConjugate InnerProductSpace
open T4Sample (vp4_jobs vp4_calWork vp4_calEquiv vp4_calEquiv_zero vp4_calRaw vp4_calSteps vp4_calAlg vp4_reindex_step vp4_eval_reindex vp4_work vp4_goodPred vp4_ordinaryAlg vp4_ordinarySteps vp4_calOrder vp4_calOrder_ok vp4_sampleSteps_Bernoulli vp4_solution_norm_pos vp4_normalized_scale vp4_ordinary_bound vp4_degree_error vp4_vnorm_reverse vp4_vnorm_real_smul)
section VP4CalibrationOutcome
open Matrix

def vp4_calEncode (N nA m k : ℕ) [NeZero N] [NeZero nA] :
    (vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N) ≃
      Fin (vp4_calWork N nA m k + 1) × Fin nA × Fin N :=
  (vp4_physical_basis (0 : vp4_jobs k)).trans
    ((vp4_calEquiv N nA m k).prodCongr (Equiv.refl _))

theorem vp4_calRun_encoded (N nA : ℕ) [NeZero N] [NeZero nA]
    (β : ℝ) (m k : ℕ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (f : vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N) :
    vp4_calAlg.run N nA (β,m,k) OA Ob (vp4_calEncode N nA m k f) (0,0,0) =
      evalSteps (vp4_calRaw N nA (β,m,k)) OA Ob
        (vp4_physical_basis (0 : vp4_jobs k) f) ((fun _ => (0,0,0),0),0,0) := by
  change evalSteps (vp4_calSteps N nA (β,m,k)) OA Ob _ _ = _
  have hh : N ≠ 0 ∧ nA ≠ 0 := ⟨NeZero.ne N, NeZero.ne nA⟩
  unfold vp4_calSteps
  rw [dif_pos hh, vp4_eval_reindex]
  have hz : (vp4_calEquiv N nA m k).symm 0 = (fun _ => (0,0,0),0) :=
    (Equiv.symm_apply_eq _).2 (vp4_calEquiv_zero N nA m k).symm
  let r := vp4_physical_basis (0 : vp4_jobs k) f
  let e := vp4_calEquiv N nA m k
  change evalSteps (vp4_calRaw N nA (β,m,k)) OA Ob
      (e.symm (e r.1),r.2) (e.symm 0,0,0) =
    evalSteps (vp4_calRaw N nA (β,m,k)) OA Ob r ((fun _ => (0,0,0),0),0,0)
  rw [Equiv.symm_apply_apply, show e.symm 0 = _ from hz]

open Classical in
theorem vp4_calOutcome (N nA : ℕ) [NeZero N] [NeZero nA]
    (β : ℝ) (m k : ℕ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (E : (vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N) → Prop) :
    vp4_calAlg.outcomeProb N nA (β,m,k) OA Ob
        (fun o => E ((vp4_calEncode N nA m k).symm o)) =
      ∑ f : vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N,
        if E f then ‖evalSteps (vp4_calRaw N nA (β,m,k)) OA Ob
          (vp4_physical_basis (0 : vp4_jobs k) f) ((fun _ => (0,0,0),0),0,0)‖^2 else 0 := by
  classical
  unfold QueryAlg.outcomeProb
  rw [Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (vp4_calEncode N nA m k) _ _ ?_
  intro f
  by_cases hf : E f
  · have hg : E ((vp4_calEncode N nA m k).symm (vp4_calEncode N nA m k f)) := by simpa only [Equiv.symm_apply_apply] using hf
    rw [if_pos hf, if_pos hg, vp4_calRun_encoded]
  · have hg : ¬ E ((vp4_calEncode N nA m k).symm (vp4_calEncode N nA m k f)) := by simpa only [Equiv.symm_apply_apply] using hf
    rw [if_neg hf, if_neg hg]

theorem vp4_calOutcome_Bernoulli (N nA : ℕ) [NeZero N] [NeZero nA]
    (β : ℝ) (m k : ℕ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (bits : vp4_jobs k → Bool) :
    let p := vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2
    vp4_calAlg.outcomeProb N nA (β,m,k) OA Ob
      (fun o => ∀ j, vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j) = bits j) =
        ∏ j, if bits j then p else 1-p := by
  dsimp only
  let E := fun f : vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N =>
    ∀ j, vp4_goodPred (vp4_work m+1) nA N (f j) = bits j
  change vp4_calAlg.outcomeProb N nA (β,m,k) OA Ob (fun o => E ((vp4_calEncode N nA m k).symm o)) = _
  rw [vp4_calOutcome]
  obtain ⟨hd,ha⟩ := vp4_calOrder_ok k
  have h := vp4_sampleSteps_Bernoulli (0 : vp4_jobs k) (vp4_calOrder k)
    (fun _ => vp4_ordinarySteps N nA (β,m)) hd ha OA Ob hOA hOb
    (fun _ s hs V e => vp4_ordinaryAlg.gate_unitary N nA (β,m) s hs V e) bits
  dsimp only at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : ∀ j, vp4_goodPred (vp4_work m+1) nA N (f j) = bits j
  · have he : E f := hf
    rw [if_pos he, if_pos hf] <;> rfl
  · have he : ¬ E f := hf
    rw [if_neg he, if_neg hf]

end VP4CalibrationOutcome
section VP4NormCap
open Matrix

theorem vp4_solution_le_alpha {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (α : ℝ)
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    vnorm (BeyondKappaQLS.solution A b) ≤ α := by
  let x := BeyondKappaQLS.solution A b
  let w := normalize x
  let y := (A⁻¹)ᴴ *ᵥ w
  have hx : 0 < vnorm x := vp4_solution_norm_pos A b OA Ob hi
  have hxx : star x ⬝ᵥ x = (vnorm x : ℂ)^2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
    rfl
  have hxy : star b ⬝ᵥ y = (vnorm x : ℂ) := by
    calc
      star b ⬝ᵥ y = star x ⬝ᵥ w := by
        change star b ⬝ᵥ ((A⁻¹)ᴴ *ᵥ w) = star (A⁻¹ *ᵥ b) ⬝ᵥ w
        rw [dotProduct_mulVec, ← star_mulVec]
      _ = (vnorm x : ℂ) := by
        change star x ⬝ᵥ (((vnorm x:ℂ)⁻¹) • x) = _
        rw [dotProduct_smul, hxx, smul_eq_mul, pow_two, ← mul_assoc, inv_mul_cancel₀, one_mul]
        exact_mod_cast hx.ne'
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 b : EuclideanSpace ℂ (Fin N))
    (WithLp.toLp 2 y : EuclideanSpace ℂ (Fin N))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hxy] at hcs
  change ‖(vnorm x : ℂ)‖ ≤ vnorm b * vnorm y at hcs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, hi.2.2.1, one_mul] at hcs
  exact hcs.trans hα

end VP4NormCap
section VP4UniformCalibration
open Matrix

def vp4_uniformDegree (α η : ℝ) : ℕ :=
  ⌈Real.sqrt 2 * α / (2*η)⌉₊

theorem vp4_uniformDegree_guarantee (α β η : ℝ) (ha : 0 ≤ α)
    (hb : 1 ≤ β) (hη : 0 < η) :
    Real.sqrt (β^2+1)*α ≤ (2*(vp4_uniformDegree α η : ℝ)+1)*(η*β) := by
  have hb' : 0 ≤ β := by linarith
  have h₂ : 1 ≤ β^2 := by nlinarith [mul_nonneg hb' (sub_nonneg.mpr hb)]
  have hs : Real.sqrt (β^2+1) ≤ Real.sqrt 2 * β := by
    calc
      Real.sqrt (β^2+1) ≤ Real.sqrt (2*β^2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * β := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb']
  have hm := (div_le_iff₀ (show 0 < 2*η by positivity)).mp
    (Nat.le_ceil (Real.sqrt 2 * α / (2*η)))
  change Real.sqrt 2 * α ≤ (vp4_uniformDegree α η:ℝ)*(2*η) at hm
  calc
    _ ≤ (Real.sqrt 2 * β)*α := mul_le_mul_of_nonneg_right hs ha
    _ = (Real.sqrt 2 * α)*β := by ring
    _ ≤ ((vp4_uniformDegree α η:ℝ)*(2*η))*β := mul_le_mul_of_nonneg_right hm hb'
    _ ≤ _ := by nlinarith [mul_nonneg hη.le hb']

theorem vp4_uniform_amplitude {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (α β η : ℝ) (hb : 1 ≤ β) (hη : 0 < η)
    (ha : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    let n := vnorm (BeyondKappaQLS.solution A b)
    let t := β/n
    let q := t/(1+t^2)
    |vnorm (vp4_ordinaryAlg.output N nA (β,vp4_uniformDegree α η) OA Ob)-q| ≤ η*q := by
  dsimp only
  let x := BeyondKappaQLS.solution A b
  let n := vnorm x
  let s := β/(n^2+β^2)
  let y := vp4_ordinaryAlg.output N nA (β,vp4_uniformDegree α η) OA Ob
  have hn : 0 < n := vp4_solution_norm_pos A b OA Ob hi
  have hb' : 0 < β := by linarith
  have hz : 0 < n^2+β^2 := by positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hα₀ : 0 ≤ α := (norm_nonneg _).trans ha
  have hα : vnorm ((A⁻¹)ᴴ *ᵥ x) ≤ n*α := by
    rw [vp4_normalized_scale _ x hn]
    exact mul_le_mul_of_nonneg_left ha hn.le
  have hm := mul_le_mul_of_nonneg_right (vp4_uniformDegree_guarantee α β η hα₀ hb hη) hn.le
  have hM : Real.sqrt (β^2+1)*(n*α) ≤
      (2*(vp4_uniformDegree α η:ℝ)+1)*((η*n)*β) := by
    calc
      _ = (Real.sqrt (β^2+1)*α)*n := by ring
      _ ≤ _ := hm
      _ = _ := by ring
  have herr : vnorm (y - (s:ℂ) • x) ≤ (η*n)*s :=
    (vp4_ordinary_bound A b OA Ob hi β hb' (vp4_uniformDegree α η)).2.2.trans
      (vp4_degree_error β (n*α) (η*n) n _ _ hb' hα hM)
  have hrev := vp4_vnorm_reverse y ((s:ℂ) • x)
  rw [vp4_vnorm_real_smul, abs_of_nonneg hs] at hrev
  have hq : (β/n)/(1+(β/n)^2) = s*n := by
    dsimp only [s]
    field_simp [hn.ne', hz.ne'] <;> ring
  change |vnorm y - (β/n)/(1+(β/n)^2)| ≤ η*((β/n)/(1+(β/n)^2))
  rw [hq]
  exact hrev.trans (herr.trans_eq (by ring))

end VP4UniformCalibration

theorem vp4_push_event {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y)
    (w : X → ℝ) (mass : Y → ℝ) (E : Y → Prop)
    (hmass : ∀ y, open Classical in (∑ x : X, if g x = y then w x else 0) = mass y) :
    open Classical in
    (∑ x : X, if E (g x) then w x else 0) = ∑ y : Y, if E y then mass y else 0 := by
  classical
  simp_rw [← hmass]
  simp only [← Finset.sum_filter]
  have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset X)
    (Finset.univ.filter E) g w
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h.symm


section VP4CalibrationEvent
open Matrix

theorem vp4_calOutcome_flag_event (N nA : ℕ) [NeZero N] [NeZero nA]
    (β : ℝ) (m k : ℕ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (E : (vp4_jobs k → Bool) → Prop) :
    let p := vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2
    open Classical in
    vp4_calAlg.outcomeProb N nA (β,m,k) OA Ob
      (fun o => E (fun j => vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j))) =
        ∑ bits : vp4_jobs k → Bool,
          if E bits then (∏ j, if bits j then p else 1-p) else 0 := by
  classical
  dsimp only
  let g := fun o : Fin (vp4_calWork N nA m k+1) × Fin nA × Fin N => fun j =>
    vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j)
  let w := fun o : Fin (vp4_calWork N nA m k+1) × Fin nA × Fin N =>
    ‖vp4_calAlg.run N nA (β,m,k) OA Ob o (0,0,0)‖^2
  unfold QueryAlg.outcomeProb
  rw [Finset.sum_filter]
  refine vp4_push_event g w _ E (fun bits => ?_)
  have h := vp4_calOutcome_Bernoulli N nA β m k OA Ob hOA hOb bits
  dsimp only at h
  unfold QueryAlg.outcomeProb at h
  rw [Finset.sum_filter] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g x = bits
  · have hyes : ∀ j, vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm x j) = bits j :=
      congrFun hx
    rw [if_pos hx, if_pos hyes]
  · have hno : ¬ ∀ j, vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm x j) = bits j :=
      fun he => hx (funext he)
    rw [if_neg hx, if_neg hno]

end VP4CalibrationEvent
end
end T4Calibration

open T4Calibration (vp4_push_event)

namespace T4Pad

open Matrix
set_option autoImplicit false
noncomputable section

def vp_bd {K h : Type} [DecidableEq K] (M : K → Matrix h h ℂ) :
    Matrix (K × h) (K × h) ℂ := Matrix.of fun p q =>
  if p.1 = q.1 then M p.1 p.2 q.2 else 0

theorem vp_bd_mul {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    (A B : K → Matrix h h ℂ) :
    vp_bd A * vp_bd B = vp_bd (fun k => A k * B k) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [vp_bd, Matrix.of_apply, Matrix.mul_apply, Prod.fst, Prod.snd]
  by_cases hij : i = j
  · subst j
    simp [ite_mul, mul_ite, eq_comm (a := i)]
  · simp [ite_mul, mul_ite, eq_comm (a := i), hij, Ne.symm hij]

theorem vp_bd_one {K h : Type} [DecidableEq K] [DecidableEq h] :
    vp_bd (fun _ : K => (1 : Matrix h h ℂ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [vp_bd, Matrix.one_apply, Prod.ext_iff, ite_and]

theorem vp_bd_star {K h : Type} [DecidableEq K] (A : K → Matrix h h ℂ) :
    (vp_bd A)ᴴ = vp_bd (fun k => (A k)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i=j
  · subst j; simp [vp_bd, Matrix.conjTranspose_apply]
  · simp [vp_bd, Matrix.conjTranspose_apply, hij, Ne.symm hij]



/-- Both oracle-containing preparations are unconditional. Only the fixed
reflections see the schedule. On inactive blocks exact unitarity cancels
the preparations rather than leaving a relative phase. -/
theorem vp4_grover_masked_stage {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (B D0 Dg : Matrix H H ℂ) (hB : B*Bᴴ=1) (m : K → ℕ) (j : ℕ) :
    let C0 := vp_bd (fun k => if j < m k then D0 else 1)
    let Cg := vp_bd (fun k => if j < m k then Dg else 1)
    let B' := vp_bd (fun _ : K => B)
    B' * (C0 * ((B')ᴴ * Cg)) =
      vp_bd (fun k => if j < m k then B*(D0*(Bᴴ*Dg)) else 1) := by
  dsimp only
  rw [vp_bd_star, vp_bd_mul, vp_bd_mul, vp_bd_mul]
  apply congrArg vp_bd
  funext k
  by_cases h : j < m k <;> simp [h, hB]

/-- Evaluation of the concrete matrix stages gives exactly the prescribed
exponent for each label, including a zero cap or a zero local count. -/
theorem vp4_grover_padded_program {K H : Type}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (B D0 Dg : Matrix H H ℂ) (hB : B*Bᴴ=1) (m : K → ℕ) (cap : ℕ) :
    let C (j : ℕ) (D : Matrix H H ℂ) := vp_bd (fun k => if j < m k then D else 1)
    let B' := vp_bd (fun _ : K => B)
    let stage (j : ℕ) := B' * (C j D0 * ((B')ᴴ * C j Dg))
    (List.range cap).foldl (fun A j => stage j * A) 1 =
      vp_bd (fun k => (B*(D0*(Bᴴ*Dg))) ^ min cap (m k)) := by
  dsimp only
  induction cap with
  | zero => simp [vp_bd_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      vp4_grover_masked_stage B D0 Dg hB, vp_bd_mul]
    apply congrArg vp_bd
    funext k
    by_cases hk : n < m k
    · rw [if_pos hk, min_eq_left (by omega : n ≤ m k),
        min_eq_left (by omega : n+1 ≤ m k), pow_succ']
    · rw [if_neg hk, one_mul, min_eq_right (by omega : m k ≤ n),
        min_eq_right (by omega : m k ≤ n+1)]

theorem vp4_grover_program_count {T : Type} (q : T → Bool)
    (B Badj : List T) (zero good : ℕ → T) (cap c : ℕ)
    (hB : B.countP q = c) (hBadj : Badj.countP q = c)
    (hzero : ∀ j, q (zero j) = false) (hgood : ∀ j, q (good j) = false) :
    ((List.range cap).flatMap (fun j => [good j] ++ Badj ++ [zero j] ++ B)).countP q =
      2*cap*c := by
  induction cap with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, ih]
    simp [List.countP_append, hzero, hgood, hB, hBadj, Nat.mul_succ, Nat.add_mul] <;> omega


def vp4_rankOne {H : Type} (u : H → ℂ) : Matrix H H ℂ :=
  Matrix.of (fun i j => u i * star (u j))

theorem vp4_rankOne_action {H : Type} [Fintype H] (u x : H → ℂ) :
    vp4_rankOne u *ᵥ x = (star u ⬝ᵥ x) • u := by
  funext i
  simp [vp4_rankOne, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_comm, mul_left_comm]

/-- The active stage uses the exact positive Grover reflection convention:
the good-sector flip first, then twice the rank-one prepared projector minus I. -/
theorem vp4_grover_matrix_action {H : Type} [Fintype H] [DecidableEq H]
    (B P : Matrix H H ℂ) (hB : B*Bᴴ=1) (u z : H → ℂ) :
    let D0 := (2:ℂ) • vp4_rankOne u - 1
    let Dg := 1 - (2:ℂ) • P
    let v := B *ᵥ u
    let q := z - (2:ℂ) • (P *ᵥ z)
    (B*(D0*(Bᴴ*Dg))) *ᵥ z = (2*(star v ⬝ᵥ q)) • v - q := by
  dsimp only
  simp only [← Matrix.mulVec_mulVec]
  let q := z - (2:ℂ) • (P *ᵥ z)
  have hq : ((1 : Matrix H H ℂ) - (2:ℂ) • P) *ᵥ z = q := by
    simp [q, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hq]
  change B *ᵥ (((2:ℂ) • vp4_rankOne u - 1) *ᵥ (Bᴴ *ᵥ q)) = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vp4_rankOne_action,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hB,
    Matrix.one_mulVec, smul_smul]
  have h : star (B *ᵥ u) ⬝ᵥ q = star u ⬝ᵥ (Bᴴ *ᵥ q) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rw [h]


def vp4_gEval {T H : Type} [Fintype H] [DecidableEq H]
    (op : T → Matrix H H ℂ) (steps : List T) : Matrix H H ℂ :=
  steps.foldl (fun B s => op s * B) 1

theorem vp4_gEval_append {T H : Type} [Fintype H] [DecidableEq H]
    (op : T → Matrix H H ℂ) (u v : List T) :
    vp4_gEval op (u++v) = vp4_gEval op v * vp4_gEval op u := by
  have h (l : List T) (A B : Matrix H H ℂ) :
      l.foldl (fun C s => op s * C) (A*B) =
      l.foldl (fun C s => op s * C) A * B := by
    induction l generalizing A with
    | nil => rfl
    | cons s l ih =>
      simp only [List.foldl_cons]
      rw [← mul_assoc, ih]
  conv_lhs => unfold vp4_gEval; rw [List.foldl_append]
  simpa [vp4_gEval] using h v 1 (vp4_gEval op u)

theorem vp4_gEval_adjoint {T H : Type} [Fintype H] [DecidableEq H]
    (op : T → Matrix H H ℂ) (adj : T → T)
    (h : ∀ s, op (adj s) = (op s)ᴴ) (steps : List T) :
    vp4_gEval op (steps.reverse.map adj) = (vp4_gEval op steps)ᴴ := by
  induction steps with
  | nil => simp [vp4_gEval]
  | cons s ss ih =>
    rw [List.reverse_cons, List.map_append, vp4_gEval_append, ih]
    have hs : vp4_gEval op (s::ss) = vp4_gEval op ss * op s := by
      rw [show s::ss = [s]++ss from rfl, vp4_gEval_append]
      simp [vp4_gEval]
    rw [hs, Matrix.conjTranspose_mul]
    simp [vp4_gEval,h]

theorem vp4_adjoint_query_count {T : Type} (adj : T → T) (q : T → Bool)
    (h : ∀ s, q (adj s) = q s) (steps : List T) :
    (steps.reverse.map adj).countP q = steps.countP q := by
  rw [List.countP_map, List.countP_reverse]
  have he : q ∘ adj = q := funext h
  rw [he]



theorem vp4_rankOne_projector {H : Type} [Fintype H]
    (u : H → ℂ) (hu : star u ⬝ᵥ u = 1) :
    (vp4_rankOne u).IsHermitian ∧ vp4_rankOne u * vp4_rankOne u = vp4_rankOne u := by
  constructor
  · change (vp4_rankOne u)ᴴ = _
    ext i j
    simp [vp4_rankOne, star_mul]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [vp4_rankOne, Matrix.of_apply]
    calc
      _ = ∑ k, (u i * (star (u k) * u k)) * star (u j) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [mul_assoc]
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        change u i * (star u ⬝ᵥ u) * star (u j) = _
        simp [hu]

/-- The masks gate reflections about known, fixed subspaces. The
normalized input and the good-sector projector require no oracle queries. -/
theorem vp4_grover_reflection_fixed {H : Type} [Fintype H] [DecidableEq H]
    (P : Matrix H H ℂ) (hP : P.IsHermitian) (hPP : P*P=P) :
    let Dg := (1 : Matrix H H ℂ) - (2:ℂ) • P
    Dg.IsHermitian ∧ Dgᴴ*Dg=1 := by
  have hh : ((1 : Matrix H H ℂ) - (2:ℂ) • P)ᴴ = 1 - (2:ℂ) • P := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP.eq]
  dsimp only
  refine ⟨hh, ?_⟩
  rw [hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hPP]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring


/-- Account separately for initial preparation, padded amplification,
estimation, and undoing estimation. Apply once per oracle classifier. -/
theorem vp4_grover_total_query_count {T : Type} (adj : T → T) (q : T → Bool)
    (h : ∀ s, q (adj s) = q s)
    (E B : List T) (zero good : ℕ → T) (cap : ℕ)
    (hz : ∀ j, q (zero j) = false) (hg : ∀ j, q (good j) = false) :
    let Badj := B.reverse.map adj
    let stages := (List.range cap).flatMap (fun j => [good j] ++ Badj ++ [zero j] ++ B)
    (E ++ B ++ stages ++ E.reverse.map adj).countP q =
      2*(E.countP q) + (2*cap+1)*(B.countP q) := by
  dsimp only
  have hp := vp4_adjoint_query_count adj q h B
  have he := vp4_adjoint_query_count adj q h E
  have hs := vp4_grover_program_count q B (B.reverse.map adj) zero good cap
    (B.countP q) rfl hp hz hg
  simp only [List.countP_append, hs, he, Nat.add_mul, Nat.one_mul]
  omega

end
end T4Pad

namespace T4OldGrover

set_option autoImplicit false
noncomputable section

def vp4_rotate (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (2*θ) * p.1 + Real.sin (2*θ) * p.2,
   Real.cos (2*θ) * p.2 - Real.sin (2*θ) * p.1)

theorem vp4_rotate_angle (θ φ : ℝ) :
    vp4_rotate θ (Real.sin φ, Real.cos φ) = (Real.sin (φ+2*θ), Real.cos (φ+2*θ)) := by
  simp only [vp4_rotate, Real.sin_add, Real.cos_add, Prod.mk.injEq]
  constructor <;> ring

theorem vp4_grover_rotation_exact (θ : ℝ) (m : ℕ) :
    (vp4_rotate θ)^[m] (Real.sin θ, Real.cos θ) =
      (Real.sin ((2*(m : ℝ)+1)*θ), Real.cos ((2*(m : ℝ)+1)*θ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, vp4_rotate_angle]
    rw [show (2*(m : ℝ)+1)*θ+2*θ = (2*((m+1 : ℕ) : ℝ)+1)*θ by push_cast; ring]

theorem vp4_grover_angle_phase (θ : ℝ) (m : ℕ)
    (h : |(2*(m : ℝ)+1)*θ - Real.pi/2| ≤ 1/2) :
    (7:ℝ)/8 ≤ ((vp4_rotate θ)^[m] (Real.sin θ, Real.cos θ)).1 := by
  rw [vp4_grover_rotation_exact]
  dsimp only
  let δ := (2*(m : ℝ)+1)*θ - Real.pi/2
  have hd : δ ^ 2 ≤ (1/2 : ℝ)^2 := by
    have h' : |δ| ≤ |(1/2 : ℝ)| := by simpa using h
    exact sq_le_sq.mpr h'
  rw [show (2*(m : ℝ)+1)*θ = δ + Real.pi/2 by dsimp [δ]; ring, Real.sin_add_pi_div_two]
  have hc := Real.one_sub_sq_div_two_le_cos (x := δ)
  nlinarith


/-- Rounding to a nonnegative Grover count requires only relative angle
accuracy. The bound is on an actual positive amplitude, not its modulus. -/
theorem vp4_rounded_rotation (θ η : ℝ) (hη : 0 < η) (hsmall : η ≤ 1/4)
    (herr : |θ-η| ≤ η/10) :
    let m := ⌊Real.pi/(4*η)⌋₊
    (m : ℝ) ≤ Real.pi/(4*η) ∧
    (7:ℝ)/8 ≤ ((vp4_rotate θ)^[m] (Real.sin θ, Real.cos θ)).1 := by
  let t := Real.pi/(4*η)
  let m := ⌊t⌋₊
  have h4 : 0 < 4*η := by linarith
  have ht : 0 ≤ t := le_of_lt (div_pos Real.pi_pos h4)
  have hlo : (m : ℝ) ≤ t := Nat.floor_le ht
  have hhi : t < (m : ℝ)+1 := Nat.lt_floor_add_one t
  have hlo' : (m : ℝ) * (4*η) ≤ Real.pi := (le_div_iff₀ h4).mp hlo
  have hhi' : Real.pi < ((m : ℝ)+1) * (4*η) := (div_lt_iff₀ h4).mp hhi
  have hr : |(2*(m : ℝ)+1)*η - Real.pi/2| ≤ η := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hm : 0 ≤ 2*(m : ℝ)+1 := by positivity
  have hprod := mul_le_mul_of_nonneg_left herr hm
  have hs : (2*(m : ℝ)+1)*η ≤ Real.pi/2+η := by
    linarith [(abs_le.mp hr).2]
  refine ⟨hlo, vp4_grover_angle_phase θ m ?_⟩
  calc
    |(2*(m : ℝ)+1)*θ-Real.pi/2|
      = |(2*(m : ℝ)+1)*(θ-η) + ((2*(m : ℝ)+1)*η-Real.pi/2)| := by ring_nf
    _ ≤ |(2*(m : ℝ)+1)*(θ-η)| + |(2*(m : ℝ)+1)*η-Real.pi/2| := abs_add_le _ _
    _ ≤ (2*(m : ℝ)+1)*(η/10)+η := by rw [abs_mul, abs_of_nonneg hm]; exact add_le_add hprod hr
    _ ≤ 1/2 := by linarith [Real.pi_lt_four, hs]


open Matrix
def vp4_super {I : Type} (u w : I → ℂ) (p : ℝ × ℝ) : I → ℂ :=
  (p.1 : ℂ) • u + (p.2 : ℂ) • w

def vp4_G {I : Type} [Fintype I] (P : Matrix I I ℂ) (v z : I → ℂ) : I → ℂ :=
  let q := z - (2 : ℂ) • (P *ᵥ z)
  (2*(star v ⬝ᵥ q)) • v - q

theorem vp4_G_rotate {I : Type} [Fintype I] (P : Matrix I I ℂ)
    (u w : I → ℂ) (θ : ℝ)
    (hu : P *ᵥ u = u) (hw : P *ᵥ w = 0)
    (hvu : star (vp4_super u w (Real.sin θ,Real.cos θ)) ⬝ᵥ u = (Real.sin θ : ℂ))
    (hvw : star (vp4_super u w (Real.sin θ,Real.cos θ)) ⬝ᵥ w = (Real.cos θ : ℂ))
    (p : ℝ × ℝ) :
    vp4_G P (vp4_super u w (Real.sin θ,Real.cos θ)) (vp4_super u w p) =
      vp4_super u w (vp4_rotate θ p) := by
  let v := vp4_super u w (Real.sin θ, Real.cos θ)
  have hflip : vp4_super u w p - (2:ℂ) • (P *ᵥ vp4_super u w p) =
      vp4_super u w (-p.1,p.2) := by
    simp only [vp4_super, mulVec_add, mulVec_smul, hu, hw, smul_zero, add_zero]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Complex.ofReal_neg]
    ring
  have hdot : star v ⬝ᵥ vp4_super u w (-p.1,p.2) =
      -(p.1:ℂ)*(Real.sin θ : ℂ) + (p.2:ℂ)*(Real.cos θ : ℂ) := by
    simp only [vp4_super, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.ofReal_neg]
    rw [show star v ⬝ᵥ u = (Real.sin θ : ℂ) from hvu,
      show star v ⬝ᵥ w = (Real.cos θ : ℂ) from hvw]
  unfold vp4_G
  dsimp only
  rw [hflip, hdot]
  have hnorm := Real.sin_sq_add_cos_sq θ
  have hnormC : (Real.sin θ : ℂ)^2 + (Real.cos θ : ℂ)^2 = 1 := by exact_mod_cast hnorm
  have hθ : 2*θ = θ+θ := by ring
  simp only [vp4_rotate, hθ, Real.sin_add, Real.cos_add, vp4_super, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination
    (-(p.1:ℂ) * u i + (p.2:ℂ) * w i) * hnormC


/-- When estimation is undone, branch weights are Born probabilities.
Even if a small set of counts has the wrong phase, the resulting common
good component is positive and its squared amplitude exceeds one half. -/
theorem vp4_uncomputed_weighted_gain {J : Type} [Fintype J] [DecidableEq J]
    (good : Finset J) (p amp : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hgood : ∀ j ∈ good, (7:ℝ)/8 ≤ amp j) (hbad : ∀ j, -1 ≤ amp j)
    (hmass : (15:ℝ)/16 ≤ ∑ j ∈ good, p j) :
    (97:ℝ)/128 ≤ ∑ j, p j * amp j ∧ (1:ℝ)/2 < (∑ j, p j * amp j)^2 := by
  classical
  have h : (∑ j, ((if j ∈ good then (15:ℝ)/8 * p j else 0) - p j)) ≤ ∑ j, p j * amp j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ good
    · simp only [if_pos hj]
      have hh := mul_le_mul_of_nonneg_left (hgood j hj) (hp j)
      linarith
    · simp only [if_neg hj]
      have hh := mul_le_mul_of_nonneg_left (hbad j) (hp j)
      linarith
  rw [Finset.sum_sub_distrib, hsum] at h
  rw [show (∑ j, if j ∈ good then (15:ℝ)/8 * p j else 0) =
    ∑ j ∈ good, (15:ℝ)/8 * p j by simp] at h
  rw [← Finset.mul_sum] at h
  have hl : (97:ℝ)/128 ≤ ∑ j, p j * amp j := by linarith
  refine ⟨hl, ?_⟩
  have hnon : 0 ≤ ∑ j, p j * amp j := by linarith
  have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 97/128) hnon).mpr hl
  linarith


/-- Undoing the coherent angle estimator and projecting its work back to
the input basis index averages the real gains with Born weights. -/
theorem vp4_uncompute_selected_column {J I : Type} [Fintype J]
    (W : Matrix J J ℂ) (z : J) (p amp : J → ℝ) (u : I → ℂ) (i : I)
    (hw : ∀ j, star (W j z) * W j z = (p j : ℂ)) :
    (Wᴴ *ᵥ (fun j => W j z * (amp j : ℂ) * u i)) z =
      ((∑ j, p j * amp j : ℝ) : ℂ) * u i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hw j]
  ring



theorem vp4_G_iteration_project {I : Type} [Fintype I] (P : Matrix I I ℂ)
    (u w : I → ℂ) (θ : ℝ)
    (hu : P *ᵥ u = u) (hw : P *ᵥ w = 0)
    (hvu : star (vp4_super u w (Real.sin θ,Real.cos θ)) ⬝ᵥ u = (Real.sin θ : ℂ))
    (hvw : star (vp4_super u w (Real.sin θ,Real.cos θ)) ⬝ᵥ w = (Real.cos θ : ℂ))
    (m : ℕ) :
    let v := vp4_super u w (Real.sin θ,Real.cos θ)
    P *ᵥ ((vp4_G P v)^[m] v) = (Real.sin ((2*(m:ℝ)+1)*θ) : ℂ) • u := by
  let v := vp4_super u w (Real.sin θ,Real.cos θ)
  have h (n : ℕ) : (vp4_G P v)^[n] v =
      vp4_super u w ((vp4_rotate θ)^[n] (Real.sin θ,Real.cos θ)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact vp4_G_rotate P u w θ hu hw hvu hvw _
  change P *ᵥ ((vp4_G P v)^[m] v) = _
  rw [h, vp4_grover_rotation_exact]
  simp [vp4_super, mulVec_add, mulVec_smul, hu, hw]


theorem vp4_super_orthonormal {I : Type} [Fintype I]
    (u w : I → ℂ) (s c : ℝ)
    (huu : star u ⬝ᵥ u = 1) (hww : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (hwu : star w ⬝ᵥ u = 0) :
    star (vp4_super u w (s,c)) ⬝ᵥ u = (s:ℂ) ∧
      star (vp4_super u w (s,c)) ⬝ᵥ w = (c:ℂ) := by
  have h : star (vp4_super u w (s,c)) = (s:ℂ) • star u + (c:ℂ) • star w := by
    funext i
    change star ((s:ℂ)*u i+(c:ℂ)*w i) = (s:ℂ)*star (u i)+(c:ℂ)*star (w i)
    simp [star_add, star_mul, mul_comm]
  rw [h]
  simp [add_dotProduct, smul_dotProduct, huu, hww, huw, hwu]


def vp4_capGrover (ρ η : ℝ) : ℕ :=
  ⌊Real.pi / (4 * max ρ η)⌋₊

theorem vp4_capped_count (ρ η : ℝ) (hρ : 0 < ρ) :
    (vp4_capGrover ρ η : ℝ) ≤ Real.pi/(4*ρ) := by
  have hη : 0 < max ρ η := hρ.trans_le (le_max_left _ _)
  have hp : 0 < 4 * max ρ η := mul_pos (by norm_num) hη
  unfold vp4_capGrover
  apply (Nat.floor_le (div_nonneg Real.pi_pos.le hp.le)).trans
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

theorem vp4_capped_good (ρ θ η : ℝ) (hρ : 0 < ρ) (hvalid : ρ ≤ η)
    (hsmall : η ≤ 1/4) (herr : |θ-η| ≤ η/10) :
    (7:ℝ)/8 ≤ ((vp4_rotate θ)^[vp4_capGrover ρ η] (Real.sin θ, Real.cos θ)).1 := by
  unfold vp4_capGrover
  rw [max_eq_right hvalid]
  exact (vp4_rounded_rotation θ η (hρ.trans_le hvalid) hsmall herr).2


/-- For a diluted preparation, the square root of a relative probability
estimate suffices as the angle estimate; inverse trigonometry is unnecessary. -/
theorem vp4_small_probability_angle (θ pHat : ℝ) (hθ : 0 < θ)
    (hs : θ ≤ 1/8) (hh : |pHat - Real.sin θ ^ 2| ≤ Real.sin θ ^ 2 / 32) :
    let η := Real.sqrt pHat
    (9:ℝ)/10 * θ ≤ η ∧ η ≤ 1/4 ∧ |θ-η| ≤ η/10 := by
  let η := Real.sqrt pHat
  let s := Real.sin θ
  have hsupper : s ≤ θ := (Real.sin_lt hθ).le
  have hcub : θ^3 ≤ θ/64 := by
    have hsq : θ^2 ≤ (1/8:ℝ)^2 := (sq_le_sq₀ hθ.le (by norm_num)).mpr hs
    have hp := mul_le_mul_of_nonneg_right hsq hθ.le
    nlinarith only [hp]
  have hslower : (383:ℝ)/384 * θ ≤ s := by
    have hl := Real.sin_gt_sub_cube hθ
    change θ - θ ^ 3 / 6 < s at hl
    linarith
  have hs0 : 0 ≤ s := by linarith
  have hplo : (31:ℝ)/32 * s^2 ≤ pHat := by
    have h := (abs_le.mp hh).1
    change -(s^2/32) ≤ pHat-s^2 at h
    linarith
  have hphi : pHat ≤ (33:ℝ)/32 * s^2 := by
    have h := (abs_le.mp hh).2
    change pHat-s^2 ≤ s^2/32 at h
    linarith
  have hnon : 0 ≤ pHat := le_trans (by positivity) hplo
  have heta : η^2 = pHat := Real.sq_sqrt hnon
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hel : (31:ℝ)/32 * s ≤ η := by
    apply (sq_le_sq₀ (by positivity) hη0).mp
    nlinarith [sq_nonneg s]
  have heu : η ≤ (33:ℝ)/32 * s := by
    apply (sq_le_sq₀ hη0 (by positivity)).mp
    nlinarith [sq_nonneg s]
  have hl' := mul_le_mul_of_nonneg_left hslower (by norm_num : (0:ℝ) ≤ 31/32)
  have hu' := mul_le_mul_of_nonneg_left hsupper (by norm_num : (0:ℝ) ≤ 33/32)
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith


theorem vp4_phase_safe_gain {J : Type} [Fintype J] [DecidableEq J]
    (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ) (hs : θ ≤ 1/8)
    (hclip : ρ ≤ (9:ℝ)/10 * θ)
    (good : Finset J) (p pHat : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hgood : ∀ j ∈ good, |pHat j - Real.sin θ ^ 2| ≤ Real.sin θ ^ 2 / 32)
    (hmass : (15:ℝ)/16 ≤ ∑ j ∈ good, p j) :
    let m (j : J) := vp4_capGrover ρ (Real.sqrt (pHat j))
    let amp (j : J) := Real.sin ((2*(m j : ℝ)+1)*θ)
    (∀ j, (m j : ℝ) ≤ Real.pi/(4*ρ)) ∧
      (97:ℝ)/128 ≤ ∑ j, p j * amp j ∧ (1:ℝ)/2 < (∑ j, p j * amp j)^2 := by
  dsimp only
  refine ⟨fun j => vp4_capped_count ρ _ hρ, ?_⟩
  apply vp4_uncomputed_weighted_gain good p _ hp hsum _ _ hmass
  · intro j hj
    obtain ⟨hlo, hhi, herr⟩ := vp4_small_probability_angle θ (pHat j) hθ hs (hgood j hj)
    have h := vp4_capped_good ρ θ _ hρ (hclip.trans hlo) hhi herr
    rw [vp4_grover_rotation_exact] at h
    exact h
  · intro j
    exact Real.neg_one_le_sin _


theorem vp4_diluted_angle (a L : ℝ) (hL : 0 < L) (hlo : L ≤ a) (hup : a ≤ 1) :
    let θ := Real.arcsin (a/16)
    L/16 ≤ θ ∧ 0 < θ ∧ θ ≤ 1/8 ∧ Real.sin θ = a/16 := by
  let θ := Real.arcsin (a/16)
  have hp : 0 < a/16 := by linarith
  have hθ : 0 < θ := Real.arcsin_pos.mpr hp
  have heq : Real.sin θ = a/16 := Real.sin_arcsin (by linarith) (by linarith)
  refine ⟨?_, hθ, ?_, heq⟩
  · linarith [Real.sin_lt hθ]
  · have hx : a/16 ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hy : (1/8:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
      constructor <;> linarith [Real.pi_gt_three]
    apply (Real.arcsin_le_iff_le_sin hx hy).mpr
    have h := Real.sin_gt_sub_cube (by norm_num : (0:ℝ) < 1/8)
    norm_num at h
    linarith


theorem vp4_born_column {J : Type} [Fintype J] [DecidableEq J]
    (W : Matrix J J ℂ) (z : J) (hW : Wᴴ * W = 1) :
    let p (j : J) := Complex.normSq (W j z)
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      (∀ j, star (W j z) * W j z = (p j : ℂ)) := by
  dsimp only
  refine ⟨fun _ => Complex.normSq_nonneg _, ?_, fun _ => Complex.normSq_eq_conj_mul_self.symm⟩
  have h : (Wᴴ * W) z z = (1:ℂ) := by rw [hW, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
  exact h


theorem vp4_estimation_repetition (δ : ℝ) (hδ : 0 < δ) :
    let n := ⌈Real.log 32 / (2 * δ^2)⌉₊
    0 < n ∧ 2 * Real.exp (-(n : ℝ) * (2 * δ^2)) ≤ 1/16 := by
  let q := 2 * δ^2
  let n := ⌈Real.log 32 / q⌉₊
  have hq : 0 < q := by dsimp [q]; positivity
  have hlog : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hn : Real.log 32 / q ≤ (n:ℝ) := Nat.le_ceil _
  have hn0 : 0 < n := by exact_mod_cast (div_pos hlog hq).trans_le hn
  have hb : Real.log 32 ≤ (n:ℝ) * q := (div_le_iff₀ hq).mp hn
  refine ⟨hn0, ?_⟩
  change 2 * Real.exp (-(n:ℝ) * q) ≤ _
  calc
    _ ≤ 2 * Real.exp (-Real.log 32) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      linarith
    _ = 1/16 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

end
end T4OldGrover

namespace T4Gain
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open T4Pad (vp4_rankOne vp4_grover_matrix_action)
open T4OldGrover (vp4_super vp4_G vp4_G_iteration_project vp4_super_orthonormal vp4_phase_safe_gain vp4_capGrover)

theorem vp4_physicalGrover_power {H : Type} [Fintype H] [DecidableEq H]
    (B P : Matrix H H ℂ) (hB : B*Bᴴ=1) (z : H → ℂ) (m : ℕ) :
    let D0 := (2:ℂ) • vp4_rankOne z - 1
    let Dg := 1 - (2:ℂ) • P
    let v := B *ᵥ z
    ((B*(D0*(Bᴴ*Dg)))^m) *ᵥ v = (vp4_G P v)^[m] v := by
  dsimp only
  induction m with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    exact vp4_grover_matrix_action B P hB z _

theorem vp4_physicalGrover_good {H : Type} [Fintype H] [DecidableEq H]
    (B P : Matrix H H ℂ) (hB : B*Bᴴ=1) (z u w : H → ℂ) (θ : ℝ) (m : ℕ)
    (hprep : B *ᵥ z = vp4_super u w (Real.sin θ,Real.cos θ))
    (hu : P *ᵥ u = u) (hw : P *ᵥ w = 0)
    (huu : star u ⬝ᵥ u = 1) (hww : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (hwu : star w ⬝ᵥ u = 0) :
    let D0 := (2:ℂ) • vp4_rankOne z - 1
    let Dg := 1 - (2:ℂ) • P
    P *ᵥ (((B*(D0*(Bᴴ*Dg)))^m) *ᵥ (B *ᵥ z)) =
      (Real.sin ((2*(m:ℝ)+1)*θ) : ℂ) • u := by
  dsimp only
  rw [vp4_physicalGrover_power B P hB z m, hprep]
  have hs := vp4_super_orthonormal u w (Real.sin θ) (Real.cos θ) huu hww huw hwu
  exact vp4_G_iteration_project P u w θ hu hw hs.1 hs.2 m

theorem vp4_physicalGrover_capped_good {H K : Type}
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    (B P : Matrix H H ℂ) (hB : B*Bᴴ=1) (z u w : H → ℂ)
    (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ) (hs : θ ≤ 1/8)
    (hclip : ρ ≤ (9:ℝ)/10 * θ)
    (hprep : B *ᵥ z = vp4_super u w (Real.sin θ,Real.cos θ))
    (hu : P *ᵥ u = u) (hw : P *ᵥ w = 0)
    (huu : star u ⬝ᵥ u = 1) (hww : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (hwu : star w ⬝ᵥ u = 0)
    (good : Finset K) (p pHat : K → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hgood : ∀ j ∈ good, |pHat j - Real.sin θ ^ 2| ≤ Real.sin θ ^ 2 / 32)
    (hmass : (15:ℝ)/16 ≤ ∑ j ∈ good, p j) :
    let m (j : K) := vp4_capGrover ρ (Real.sqrt (pHat j))
    let amp (j : K) := Real.sin ((2*(m j : ℝ)+1)*θ)
    let cap := ⌊Real.pi/(4*ρ)⌋₊
    let D0 := (2:ℂ) • vp4_rankOne z - 1
    let Dg := 1 - (2:ℂ) • P
    (∀ j, m j ≤ cap) ∧ (97:ℝ)/128 ≤ ∑ j, p j*amp j ∧
      (1:ℝ)/2 < (∑ j, p j*amp j)^2 ∧
      (∀ j, P *ᵥ (((B*(D0*(Bᴴ*Dg))) ^ (min cap (m j))) *ᵥ (B *ᵥ z)) =
        (amp j : ℂ) • u) := by
  dsimp only
  obtain ⟨hc,hlo,hsq⟩ := vp4_phase_safe_gain ρ θ hρ hθ hs hclip good p pHat hp hsum hgood hmass
  have hcap (j : K) : vp4_capGrover ρ (Real.sqrt (pHat j)) ≤ ⌊Real.pi/(4*ρ)⌋₊ :=
    Nat.le_floor (hc j)
  refine ⟨hcap,hlo,hsq,fun j => ?_⟩
  rw [min_eq_right (hcap j)]
  exact vp4_physicalGrover_good B P hB z u w θ _ hprep hu hw huu hww huw hwu

end
end T4Gain

namespace T4Wide
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Sample (vp_bd vp_bd_mul vp_bd_star vp_bd_one vp4_qLift vp4_qLiftGate vp4_qLift_eval_list vp4_qLift_counts vp4_qLiftGate_unitary vp4_qAdj vp4_eval_qAdjList vp4_qAdjList_counts vp4_eval_append vp4_gateOK vp4_eval_unitary)

section
variable {K R a I : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
  [Fintype a] [DecidableEq a] [Fintype I] [DecidableEq I]

local notation "H" => (R × a × I)
local notation "X" => ((K × R) × a × I)

def vp4_wReindex := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc K R (a × I)).symm

def vp4_wBlock (M : K → Matrix H H ℂ) : Matrix X X ℂ :=
  vp4_wReindex (vp_bd M)

theorem vp4_wBlock_entries (M : K → Matrix H H ℂ) (x y : X) :
    vp4_wBlock M x y = if x.1.1 = y.1.1 then M x.1.1 (x.1.2,x.2) (y.1.2,y.2) else 0 := rfl

theorem vp4_wBlock_one : vp4_wBlock (fun _ : K => (1 : Matrix H H ℂ)) = 1 := by
  rw [vp4_wBlock, vp_bd_one, map_one]

theorem vp4_wBlock_mul (M N : K → Matrix H H ℂ) :
    vp4_wBlock M * vp4_wBlock N = vp4_wBlock (fun k => M k * N k) := by
  rw [vp4_wBlock, vp4_wBlock, ← map_mul, vp_bd_mul]
  rfl

theorem vp4_wBlock_star (M : K → Matrix H H ℂ) :
    (vp4_wBlock M)ᴴ = vp4_wBlock (fun k => (M k)ᴴ) := by
  ext x y
  by_cases h : x.1.1 = y.1.1
  · simp only [Matrix.conjTranspose_apply, vp4_wBlock_entries, if_pos h, if_pos h.symm]
    rw [h]
  · simp only [Matrix.conjTranspose_apply, vp4_wBlock_entries, if_neg h, if_neg (Ne.symm h), star_zero]

theorem vp4_wBlock_unitary (M : K → Matrix H H ℂ)
    (hM : ∀ k, M k ∈ unitaryGroup H ℂ) : vp4_wBlock M ∈ unitaryGroup X ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (vp4_wBlock M)ᴴ * vp4_wBlock M = 1
  rw [vp4_wBlock_star, vp4_wBlock_mul]
  exact (congrArg vp4_wBlock (funext fun k => Matrix.mem_unitaryGroup_iff'.mp (hM k))).trans
    vp4_wBlock_one

theorem vp4_wLift_asBlock (M : Matrix H H ℂ) :
    vp4_qLiftGate (K:=K) M = vp4_wBlock (fun _ => M) := rfl

def vp4_wMask (m : K → ℕ) (j : ℕ) (D : Matrix H H ℂ) : Matrix X X ℂ :=
  vp4_wBlock (fun k => if j < m k then D else 1)

theorem vp4_wMask_legal (m : K → ℕ) (j : ℕ) (D : Matrix H H ℂ)
    (hD : D ∈ unitaryGroup H ℂ) : vp4_wMask m j D ∈ unitaryGroup X ℂ := by
  apply vp4_wBlock_unitary
  intro k
  by_cases hk : j < m k
  · simpa only [if_pos hk] using hD
  · simpa only [if_neg hk] using (unitaryGroup H ℂ).one_mem

def vp4_wRound (B : List (QStep R a I)) (D0 Dg : Matrix H H ℂ)
    (m : K → ℕ) (j : ℕ) : List (QStep (K×R) a I) :=
  let b := B.map (vp4_qLift (K:=K))
  [.gate (vp4_wMask m j Dg)] ++ b.reverse.map vp4_qAdj ++
    [.gate (vp4_wMask m j D0)] ++ b

theorem vp4_wRound_eval (B : List (QStep R a I)) (D0 Dg : Matrix H H ℂ)
    (m : K → ℕ) (j : ℕ)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hB : (evalSteps B OA Ob) * (evalSteps B OA Ob)ᴴ = 1) :
    let V := evalSteps B OA Ob
    evalSteps (vp4_wRound B D0 Dg m j) OA Ob =
      vp4_wBlock (fun k => if j < m k then V*(D0*(Vᴴ*Dg)) else 1) := by
  dsimp only [vp4_wRound]
  repeat rw [vp4_eval_append]
  rw [vp4_eval_qAdjList, vp4_qLift_eval_list, vp4_wLift_asBlock]
  simp only [evalSteps, List.foldl_cons, List.foldl_nil, QStep.toMatrix, mul_one]
  rw [vp4_wMask, vp4_wMask, vp4_wBlock_star, vp4_wBlock_mul, vp4_wBlock_mul, vp4_wBlock_mul]
  apply congrArg vp4_wBlock
  funext k
  by_cases hk : j < m k
  · simp only [if_pos hk]
  · simp only [if_neg hk, one_mul, mul_one]
    exact hB

def vp4_wProgram (B : List (QStep R a I)) (D0 Dg : Matrix H H ℂ)
    (m : K → ℕ) (cap : ℕ) : List (QStep (K×R) a I) :=
  B.map (vp4_qLift (K:=K)) ++ (List.range cap).flatMap (vp4_wRound B D0 Dg m)

theorem vp4_wProgram_eval (B : List (QStep R a I)) (D0 Dg : Matrix H H ℂ)
    (m : K → ℕ) (cap : ℕ)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hB : (evalSteps B OA Ob) * (evalSteps B OA Ob)ᴴ = 1) :
    let V := evalSteps B OA Ob
    evalSteps (vp4_wProgram B D0 Dg m cap) OA Ob =
      vp4_wBlock (fun k => (V*(D0*(Vᴴ*Dg))) ^ min cap (m k) * V) := by
  dsimp only
  induction cap with
  | zero => simp [vp4_wProgram, vp4_qLift_eval_list, vp4_wLift_asBlock]
  | succ n ih =>
    have hr : vp4_wProgram B D0 Dg m (n+1) =
        vp4_wProgram B D0 Dg m n ++ vp4_wRound B D0 Dg m n := by
      simp [vp4_wProgram, List.range_succ, List.flatMap_append, List.append_assoc]
    rw [hr, vp4_eval_append, ih, vp4_wRound_eval B D0 Dg m n OA Ob hB, vp4_wBlock_mul]
    apply congrArg vp4_wBlock
    funext k
    by_cases hk : n < m k
    · rw [if_pos hk, min_eq_left (by omega : n ≤ m k),
        min_eq_left (by omega : n+1 ≤ m k), pow_succ']
      simp only [mul_assoc]
    · rw [if_neg hk, one_mul, min_eq_right (by omega : m k ≤ n),
        min_eq_right (by omega : m k ≤ n+1)]

theorem vp4_wProgram_counts (B : List (QStep R a I)) (D0 Dg : Matrix H H ℂ)
    (m : K → ℕ) (cap : ℕ) :
    (vp4_wProgram B D0 Dg m cap).countP QStep.isCallA = (2*cap+1)*B.countP QStep.isCallA ∧
    (vp4_wProgram B D0 Dg m cap).countP QStep.isCallB = (2*cap+1)*B.countP QStep.isCallB := by
  have hc := vp4_qLift_counts (K:=K) B
  have hd := vp4_qAdjList_counts (B.map (vp4_qLift (K:=K)))
  induction cap with
  | zero => simpa [vp4_wProgram] using hc
  | succ n ih =>
    have hr : vp4_wProgram B D0 Dg m (n+1) =
        vp4_wProgram B D0 Dg m n ++ vp4_wRound B D0 Dg m n := by
      simp [vp4_wProgram, List.range_succ, List.flatMap_append, List.append_assoc]
    constructor
    · rw [hr,List.countP_append,ih.1]
      simp only [vp4_wRound,List.countP_append,List.countP_cons,List.countP_nil,
        QStep.isCallA,Bool.false_eq_true,if_false,zero_add,Nat.add_zero,hd.1,hc.1,
        Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega
    · rw [hr,List.countP_append,ih.2]
      simp only [vp4_wRound,List.countP_append,List.countP_cons,List.countP_nil,
        QStep.isCallB,Bool.false_eq_true,if_false,zero_add,Nat.add_zero,hd.2,hc.2,
        Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega

theorem vp4_wLift_legal (B : List (QStep R a I)) (hB : ∀ s ∈ B, vp4_gateOK s) :
    ∀ s ∈ B.map (vp4_qLift (K:=K)), vp4_gateOK s := by
  intro s hs V he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  cases t with
  | gate W =>
    have e : vp4_qLiftGate (K:=K) W = V := QStep.gate.inj he
    rw [← e]
    exact vp4_qLiftGate_unitary W (hB _ ht W rfl)
  | callA d C => cases he
  | callB d C => cases he

theorem vp4_wAdj_legal {T : Type} [Fintype T] [DecidableEq T]
    (B : List (QStep T a I)) (hB : ∀ s ∈ B, vp4_gateOK s) :
    ∀ s ∈ B.reverse.map vp4_qAdj, vp4_gateOK s := by
  intro s hs V he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  cases t with
  | gate W =>
    have e : Wᴴ = V := QStep.gate.inj he
    rw [← e, Matrix.mem_unitaryGroup_iff']
    change Wᴴᴴ * Wᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (hB _ (List.mem_reverse.mp ht) W rfl)
  | callA d C => cases he
  | callB d C => cases he

theorem vp4_wProgram_legal (B : List (QStep R a I)) (hB : ∀ s ∈ B, vp4_gateOK s)
    (D0 Dg : Matrix H H ℂ) (h0 : D0 ∈ unitaryGroup H ℂ) (hg : Dg ∈ unitaryGroup H ℂ)
    (m : K → ℕ) (cap : ℕ) : ∀ s ∈ vp4_wProgram B D0 Dg m cap, vp4_gateOK s := by
  have hl := vp4_wLift_legal (K:=K) B hB
  have ha := vp4_wAdj_legal _ hl
  intro s hs
  simp only [vp4_wProgram, List.mem_append, List.mem_flatMap] at hs
  rcases hs with hs | ⟨j,_,hs⟩
  · exact hl _ hs
  · simp only [vp4_wRound, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((rfl | hs) | rfl) | hs
    · intro V e
      rw [← QStep.gate.inj e]
      exact vp4_wMask_legal m j Dg hg
    · exact ha _ hs
    · intro V e
      rw [← QStep.gate.inj e]
      exact vp4_wMask_legal m j D0 h0
    · exact hl _ hs

end
end
end T4Wide

namespace T4Refocus
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Sample (vp4_qLift vp4_qLift_eval_list vp4_qLiftGate vp4_qLift_counts vp4_eval_append vp4_reindex_step vp4_eval_reindex vp4_reindex_legal vp4_reindex_counts vp4_gateOK vp4_eval_qAdjList vp4_qAdjList_counts vp4_qAdj)
open T4Wide (vp4_wBlock vp4_wBlock_entries vp4_wLift_legal vp4_wAdj_legal vp4_wProgram vp4_wProgram_eval vp4_wProgram_counts vp4_wProgram_legal)

section
variable {S R a I : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype a] [DecidableEq a] [Fintype I] [DecidableEq I]

local notation "CalK" => (S × a × I)
local notation "H" => (R × a × I)
local notation "X" => ((CalK × R) × a × I)

def vp4_wWorkEquiv : H × S ≃ CalK × R where
  toFun x := ((x.2,x.1.2),x.1.1)
  invFun x := ((x.2,x.1.2),x.1.1)
  left_inv x := by rcases x with ⟨⟨r,b,i⟩,s⟩; rfl
  right_inv x := by rcases x with ⟨⟨s,b,i⟩,r⟩; rfl

def vp4_wSwap : Equiv.Perm X where
  toFun x := (((x.1.1.1,x.2),x.1.2),x.1.1.2)
  invFun x := (((x.1.1.1,x.2),x.1.2),x.1.1.2)
  left_inv x := by rcases x with ⟨⟨⟨s,b,i⟩,r⟩,c,j⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨s,b,i⟩,r⟩,c,j⟩; rfl

def vp4_wCalRoute (E : List (QStep S a I)) : List (QStep (CalK×R) a I) :=
  let e : Equiv.Perm X := vp4_wSwap
  [.gate (e.permMatrix ℂ)] ++
    ((E.map (vp4_qLift (K:=H))).map (vp4_reindex_step (vp4_wWorkEquiv (S:=S) (R:=R) (a:=a) (I:=I)))) ++
    [.gate ((e⁻¹).permMatrix ℂ)]

def vp4_wCalMatrix (W : Matrix CalK CalK ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y => if x.1.2 = y.1.2 ∧ x.2 = y.2 then W x.1.1 y.1.1 else 0

theorem vp4_wCalRoute_eval (E : List (QStep S a I))
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) :
    evalSteps (vp4_wCalRoute (R:=R) E) OA Ob = vp4_wCalMatrix (evalSteps E OA Ob) := by
  unfold vp4_wCalRoute
  repeat rw [vp4_eval_append]
  rw [vp4_eval_reindex, vp4_qLift_eval_list]
  simp only [evalSteps, List.foldl_cons, List.foldl_nil, QStep.toMatrix, mul_one]
  rw [vp4_perm_reindex]
  ext x y
  simp [vp4_wCalMatrix, vp4_wSwap, vp4_wWorkEquiv, vp4_qLiftGate, Matrix.reindex_apply, Matrix.submatrix_apply, Prod.ext_iff]

theorem vp4_wCalRoute_counts (E : List (QStep S a I)) :
    (vp4_wCalRoute (R:=R) E).countP QStep.isCallA = E.countP QStep.isCallA ∧
    (vp4_wCalRoute (R:=R) E).countP QStep.isCallB = E.countP QStep.isCallB := by
  let e : H × S ≃ CalK × R := vp4_wWorkEquiv
  have hl := vp4_qLift_counts (K:=H) E
  have hr := vp4_reindex_counts e (E.map (vp4_qLift (K:=H)))
  simpa [vp4_wCalRoute,List.countP_append,QStep.isCallA,QStep.isCallB,e] using
    And.intro (hr.1.trans hl.1) (hr.2.trans hl.2)

theorem vp4_wCalRoute_legal (E : List (QStep S a I)) (hE : ∀ s ∈ E, vp4_gateOK s) :
    ∀ s ∈ vp4_wCalRoute (R:=R) E, vp4_gateOK s := by
  intro s hs V he
  simp only [vp4_wCalRoute, List.mem_append, List.mem_singleton] at hs
  rcases hs with (rfl | hs) | rfl
  · rw [← QStep.gate.inj he]
    exact vp4_permutation_legal _
  · exact vp4_reindex_legal _ _ (vp4_wLift_legal (K:=H) E hE) _ hs V he
  · rw [← QStep.gate.inj he]
    exact vp4_permutation_legal _

def vp4_wFull (E : List (QStep S a I)) (B : List (QStep R a I))
    (D0 Dg : Matrix H H ℂ) (m : CalK → ℕ) (cap : ℕ) : List (QStep (CalK×R) a I) :=
  let e := vp4_wCalRoute (R:=R) E
  e ++ vp4_wProgram B D0 Dg m cap ++ e.reverse.map vp4_qAdj

theorem vp4_wFull_eval (E : List (QStep S a I)) (B : List (QStep R a I))
    (D0 Dg : Matrix H H ℂ) (m : CalK → ℕ) (cap : ℕ)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hB : (evalSteps B OA Ob) * (evalSteps B OA Ob)ᴴ = 1) :
    let V := evalSteps B OA Ob
    let T := vp4_wCalMatrix (R:=R) (evalSteps E OA Ob)
    evalSteps (vp4_wFull E B D0 Dg m cap) OA Ob =
      Tᴴ * (vp4_wBlock (fun k => (V*(D0*(Vᴴ*Dg))) ^ min cap (m k) * V) * T) := by
  dsimp only [vp4_wFull]
  repeat rw [vp4_eval_append]
  rw [vp4_eval_qAdjList, vp4_wCalRoute_eval E OA Ob, vp4_wProgram_eval B D0 Dg m cap OA Ob hB]

theorem vp4_wFull_counts (E : List (QStep S a I)) (B : List (QStep R a I))
    (D0 Dg : Matrix H H ℂ) (m : CalK → ℕ) (cap : ℕ) :
    (vp4_wFull E B D0 Dg m cap).countP QStep.isCallA =
      2*E.countP QStep.isCallA+(2*cap+1)*B.countP QStep.isCallA ∧
    (vp4_wFull E B D0 Dg m cap).countP QStep.isCallB =
      2*E.countP QStep.isCallB+(2*cap+1)*B.countP QStep.isCallB := by
  have he := vp4_wCalRoute_counts (R:=R) E
  have ha := vp4_qAdjList_counts (vp4_wCalRoute (R:=R) E)
  have hb := vp4_wProgram_counts B D0 Dg m cap
  simp only [vp4_wFull, List.countP_append, ha.1, ha.2, he.1, he.2, hb.1, hb.2]
  omega

theorem vp4_wFull_legal (E : List (QStep S a I)) (B : List (QStep R a I))
    (D0 Dg : Matrix H H ℂ) (m : CalK → ℕ) (cap : ℕ)
    (hE : ∀ s ∈ E, vp4_gateOK s) (hB : ∀ s ∈ B, vp4_gateOK s)
    (h0 : D0 ∈ unitaryGroup H ℂ) (hg : Dg ∈ unitaryGroup H ℂ) :
    ∀ s ∈ vp4_wFull E B D0 Dg m cap, vp4_gateOK s := by
  have he := vp4_wCalRoute_legal (R:=R) E hE
  intro s hs
  simp only [vp4_wFull, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · exact he _ hs
  · exact vp4_wProgram_legal B hB D0 Dg h0 hg m cap _ hs
  · exact vp4_wAdj_legal _ he _ hs

end
end
end T4Refocus

namespace T4Column
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Wide (vp4_wBlock vp4_wBlock_entries)
open T4Refocus (vp4_wCalMatrix vp4_wFull vp4_wFull_eval)
section
variable {S R a I : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype a] [DecidableEq a] [Fintype I] [DecidableEq I]
local notation "CalK" => (S × a × I)
local notation "H" => (R × a × I)
local notation "X" => ((CalK × R) × a × I)

theorem vp4_wCalMatrix_entries (W : Matrix CalK CalK ℂ) (x y : X) :
    vp4_wCalMatrix (R:=R) W x y = if x.1.2 = y.1.2 ∧ x.2 = y.2 then W x.1.1 y.1.1 else 0 := rfl

theorem vp4_wMid_column (W : Matrix CalK CalK ℂ)
    (M : CalK → Matrix H H ℂ) (j z : CalK) (u v : H) :
    (vp4_wBlock M * vp4_wCalMatrix (R:=R) W) ((j,u.1),u.2) ((z,v.1),v.2) =
      M j u v * W j z := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [vp4_wCalMatrix_entries, vp4_wBlock_entries, ite_and, ite_mul, mul_ite, eq_comm (a:=j),
    eq_comm (a:=v.1), eq_comm (a:=v.2)]

theorem vp4_wRefocused_column (W : Matrix CalK CalK ℂ)
    (M : CalK → Matrix H H ℂ) (z : CalK) (u v : H) :
    ((vp4_wCalMatrix (R:=R) W)ᴴ * (vp4_wBlock M * vp4_wCalMatrix (R:=R) W))
        ((z,u.1),u.2) ((z,v.1),v.2) =
      ∑ j, star (W j z) * W j z * M j u v := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, vp4_wCalMatrix_entries, Prod.fst, Prod.snd]
  apply Finset.sum_congr rfl
  intro j _
  apply Eq.trans (b := star (W j z) * (vp4_wBlock M * vp4_wCalMatrix (R:=R) W) ((j,u.1),u.2) ((z,v.1),v.2))
  · simp [ite_and, apply_ite, ite_mul, eq_comm (a:=u.1), eq_comm (a:=u.2)]
  · rw [vp4_wMid_column]
    ring

theorem vp4_wRefocused_scalar (W : Matrix CalK CalK ℂ)
    (M : CalK → Matrix H H ℂ) (z : CalK) (u v : H) (amp : CalK → ℝ) (target : ℂ)
    (hM : ∀ j, M j u v = (amp j:ℂ)*target) :
    ((vp4_wCalMatrix (R:=R) W)ᴴ * (vp4_wBlock M * vp4_wCalMatrix (R:=R) W))
        ((z,u.1),u.2) ((z,v.1),v.2) =
      ((∑ j, Complex.normSq (W j z) * amp j : ℝ) : ℂ) * target := by
  rw [vp4_wRefocused_column]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hM, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

theorem vp4_wFull_output_scale (E : List (QStep S a I)) (B : List (QStep R a I))
    (D0 Dg : Matrix H H ℂ) (m : CalK → ℕ) (cap : ℕ)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hB : (evalSteps B OA Ob) * (evalSteps B OA Ob)ᴴ = 1)
    (z : CalK) (u v : H) (amp : CalK → ℝ) (target : ℂ)
    (hM : ∀ j,
      let V := evalSteps B OA Ob
      ((V*(D0*(Vᴴ*Dg))) ^ min cap (m j) * V) u v = (amp j:ℂ)*target) :
    evalSteps (vp4_wFull E B D0 Dg m cap) OA Ob ((z,u.1),u.2) ((z,v.1),v.2) =
      ((∑ j, Complex.normSq (evalSteps E OA Ob j z) * amp j : ℝ) : ℂ) * target := by
  rw [vp4_wFull_eval E B D0 Dg m cap OA Ob hB]
  exact vp4_wRefocused_scalar (evalSteps E OA Ob) _ z u v amp target hM

end
end
end T4Column

namespace T4FinalGain
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Refocus (vp4_wFull)
open T4Column (vp4_wFull_output_scale)
open T4Gain (vp4_physicalGrover_capped_good)
open T4Pad (vp4_rankOne)
open T4OldGrover (vp4_super vp4_capGrover vp4_born_column)
open T4Sample (vp4_signGate vp4_boolProj vp4_signGate_as_flip vp4_input_reflect_general)

section
variable {S R a I : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype a] [DecidableEq a] [Fintype I] [DecidableEq I]
local notation "CalK" => (S × a × I)
local notation "H" => (R × a × I)

set_option maxHeartbeats 1000000 in
theorem vp4_wFull_positive_output
    (E : List (QStep S a I)) (B : List (QStep R a I)) (goodPred : H → Bool)
    (z : CalK) (start : H) (u w : H → ℂ)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ)
    (hE : (evalSteps E OA Ob)ᴴ * evalSteps E OA Ob = 1)
    (hB : (evalSteps B OA Ob) * (evalSteps B OA Ob)ᴴ = 1)
    (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ) (hs : θ ≤ 1/8) (hclip : ρ ≤ (9:ℝ)/10*θ)
    (hprep : evalSteps B OA Ob *ᵥ Pi.single start 1 =
      vp4_super u w (Real.sin θ,Real.cos θ))
    (hu : vp4_boolProj goodPred *ᵥ u = u) (hw : vp4_boolProj goodPred *ᵥ w = 0)
    (huu : star u ⬝ᵥ u = 1) (hww : star w ⬝ᵥ w = 1)
    (huw : star u ⬝ᵥ w = 0) (hwu : star w ⬝ᵥ u = 0)
    (good : Finset CalK) (pHat : CalK → ℝ)
    (hgood : ∀ j ∈ good, |pHat j-Real.sin θ^2| ≤ Real.sin θ^2/32)
    (hmass : (15:ℝ)/16 ≤ ∑ j ∈ good, Complex.normSq (evalSteps E OA Ob j z)) :
    let m (j : CalK) := vp4_capGrover ρ (Real.sqrt (pHat j))
    let cap := ⌊Real.pi/(4*ρ)⌋₊
    let D0 := vp4_signGate (fun i => !(decide (i = start)))
    let Dg := vp4_signGate goodPred
    ∃ g : ℝ, (97:ℝ)/128 ≤ g ∧ (1:ℝ)/2 < g^2 ∧
      ∀ o : H, goodPred o = true →
        evalSteps (vp4_wFull E B D0 Dg m cap) OA Ob ((z,o.1),o.2) ((z,start.1),start.2) =
          (g:ℂ) * u o := by
  dsimp only
  let V := evalSteps B OA Ob
  let W := evalSteps E OA Ob
  let P := vp4_boolProj goodPred
  let ket : H → ℂ := Pi.single start 1
  let m (j : CalK) := vp4_capGrover ρ (Real.sqrt (pHat j))
  let amp (j : CalK) := Real.sin ((2*(m j : ℝ)+1)*θ)
  let cap := ⌊Real.pi/(4*ρ)⌋₊
  let p (j : CalK) := Complex.normSq (W j z)
  obtain ⟨hp,hpsum,_⟩ := vp4_born_column W z hE
  obtain ⟨_,hlo,hsq,hproj⟩ := vp4_physicalGrover_capped_good V P hB ket u w ρ θ hρ hθ hs hclip
    hprep hu hw huu hww huw hwu good p pHat hp hpsum hgood hmass
  have hD0 : vp4_signGate (fun i => !(decide (i = start))) = (2:ℂ) • vp4_rankOne ket - 1 := by
    rw [vp4_input_reflect_general]
    rfl
  have hDg : vp4_signGate goodPred = 1 - (2:ℂ) • P := vp4_signGate_as_flip goodPred
  refine ⟨∑ j, p j * amp j,hlo,hsq,fun o ho => ?_⟩
  rw [hD0,hDg]
  apply vp4_wFull_output_scale E B _ _ m cap OA Ob hB z o start amp (u o)
  intro j
  have hh := congrFun (hproj j) o
  change (Matrix.diagonal (fun i => if goodPred i then (1:ℂ) else 0) *ᵥ _) o = _ at hh
  rw [Matrix.mulVec_diagonal, if_pos ho, one_mul, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hh
  exact hh

end
end
end T4FinalGain

namespace T4Dilution
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped Kronecker ComplexConjugate
open T4Sample (vp4_qLift vp4_qLift_eval_list vp4_qLiftGate_reindex vp4_qLift_counts vp4_gateOK vp4_eval_append)
open T4Wide (vp4_wLift_legal)

def vp4_flagRotate (a b : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j then (a:ℂ) else if j then -(b:ℂ) else (b:ℂ)

theorem vp4_flagRotate_unitary (a b : ℝ) (hn : (a:ℂ)^2+(b:ℂ)^2=1) :
    (vp4_flagRotate a b)ᴴ * vp4_flagRotate a b = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [vp4_flagRotate, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;>
    first | simpa [pow_two, add_comm] using hn | ring

theorem vp4_flagRotate_column (a b : ℝ) :
    vp4_flagRotate a b false false = (a:ℂ) ∧ vp4_flagRotate a b true false = (b:ℂ) := by
  simp [vp4_flagRotate]



section
variable {R a I : Type} [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a]
  [Fintype I] [DecidableEq I]
local notation "H" => (R × a × I)
local notation "X" => ((Bool × R) × a × I)

def vp4_dilutionGate (d e : ℝ) : Matrix X X ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc Bool R (a×I)).symm
    (vp4_flagRotate d e ⊗ₖ (1 : Matrix H H ℂ))

theorem vp4_dilutionGate_legal (d e : ℝ) (h : (d:ℂ)^2+(e:ℂ)^2=1) :
    vp4_dilutionGate d e ∈ unitaryGroup X ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  let F := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc Bool R (a×I)).symm
  let U := vp4_flagRotate d e ⊗ₖ (1 : Matrix H H ℂ)
  change F (star U) * F U = 1
  rw [← map_mul, show star U * U = 1 from ?_, map_one]
  change Uᴴ * U = 1
  simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, vp4_flagRotate_unitary d e h, Matrix.one_kronecker_one]

def vp4_dilutedSteps (ss : List (QStep R a I)) (d e : ℝ) : List (QStep (Bool×R) a I) :=
  ss.map (vp4_qLift (K:=Bool)) ++ [.gate (vp4_dilutionGate d e)]

theorem vp4_dilutedSteps_legal (ss : List (QStep R a I))
    (hss : ∀ s ∈ ss, vp4_gateOK s) (d e : ℝ) (h : (d:ℂ)^2+(e:ℂ)^2=1) :
    ∀ s ∈ vp4_dilutedSteps ss d e, vp4_gateOK s := by
  intro s hs V he
  simp only [vp4_dilutedSteps, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact vp4_wLift_legal (K:=Bool) ss hss _ hs V he
  · rw [← QStep.gate.inj he]
    exact vp4_dilutionGate_legal d e h

theorem vp4_dilutedSteps_counts (ss : List (QStep R a I)) (d e : ℝ) :
    (vp4_dilutedSteps ss d e).countP QStep.isCallA = ss.countP QStep.isCallA ∧
    (vp4_dilutedSteps ss d e).countP QStep.isCallB = ss.countP QStep.isCallB := by
  simpa [vp4_dilutedSteps,List.countP_append,QStep.isCallA,QStep.isCallB] using
    vp4_qLift_counts (K:=Bool) ss

theorem vp4_dilutedSteps_eval (ss : List (QStep R a I)) (d e : ℝ)
    (OA : Matrix (a×I) (a×I) ℂ) (Ob : Matrix I I ℂ) (x y : X) :
    evalSteps (vp4_dilutedSteps ss d e) OA Ob x y =
        vp4_flagRotate d e x.1.1 y.1.1 * evalSteps ss OA Ob (x.1.2,x.2) (y.1.2,y.2) := by
  rw [vp4_dilutedSteps,vp4_eval_append,vp4_qLift_eval_list,vp4_qLiftGate_reindex]
  simp only [evalSteps,List.foldl_cons,List.foldl_nil,QStep.toMatrix,mul_one]
  let F := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc Bool R (a×I)).symm
  change (F (vp4_flagRotate d e ⊗ₖ (1 : Matrix H H ℂ)) *
      F ((1 : Matrix Bool Bool ℂ) ⊗ₖ evalSteps ss OA Ob)) x y = _
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rfl

end
end
end T4Dilution

namespace T4Relative
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false
noncomputable section

/-- From independent bounded flags to a two-sided additive error bound.
Producing the requisite independent flags from the circuit is a separate step. -/
theorem vp4_mean_tail {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (p δ : ℝ) (hδ : 0 ≤ δ)
    (hind : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (hbox : ∀ j ω, X j ω ∈ Set.Icc (0:ℝ) 1)
    (hexp : ∀ j, ∫ ω, X j ω ∂μ = p) :
    μ.real {ω | δ < |(∑ j, X j ω) / (n : ℝ) - p|} ≤
      2 * Real.exp (-(n : ℝ) * (2 * δ^2)) := by
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω - p
  let E : ℝ := (n : ℝ) * δ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hi : iIndepFun Y μ := hind.comp (fun _ (z : ℝ) => z - p)
    (fun _ => measurable_id.sub_const p)
  have hi' : iIndepFun (fun j => - Y j) μ := hi.comp (fun _ (z : ℝ) => -z)
    (fun _ => measurable_neg)
  have hg : ∀ j, HasSubgaussianMGF (Y j) (1/4 : ℝ≥0) μ := by
    intro j
    have hh := hasSubgaussianMGF_of_mem_Icc (hm j).aemeasurable (ae_of_all μ (hbox j))
    rw [hexp j] at hh
    convert hh using 1 <;> norm_num [Y]
  have h₁ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (fun j _ => hg j) hE
  have h₂ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi'
    (s := Finset.univ) (fun j _ => (hg j).neg) hE
  have heq : - E^2 / (2 * ∑ _j : Fin n, (1/4 : ℝ)) =
      -(n : ℝ) * (2 * δ^2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [E]
    field_simp [hn'.ne']
    <;> ring
  push_cast at h₁ h₂
  rw [heq] at h₁ h₂
  let A : Set Ω := {ω | E ≤ ∑ j, Y j ω}
  let B : Set Ω := {ω | E ≤ ∑ j, (-Y j) ω}
  have hsub : {ω | δ < |(∑ j, X j ω) / (n : ℝ) - p|} ⊆ A ∪ B := by
    intro ω hω
    change δ < |(∑ j, X j ω) / (n : ℝ) - p| at hω
    have hsum : (∑ j, Y j ω) = (∑ j, X j ω) - (n : ℝ)*p := by
      simp [Y, Finset.sum_sub_distrib, nsmul_eq_mul]
    by_cases hz : 0 ≤ (∑ j, X j ω) / (n : ℝ) - p
    · rw [abs_of_nonneg hz] at hω
      left
      change E ≤ ∑ j, Y j ω
      rw [hsum]
      have hh : p + δ < (∑ j, X j ω) / (n : ℝ) := by linarith
      have hk := (lt_div_iff₀ hn').mp hh
      dsimp [E]
      linarith only [hk]
    · rw [abs_of_neg (lt_of_not_ge hz)] at hω
      right
      change E ≤ ∑ j, -(Y j ω)
      rw [Finset.sum_neg_distrib, hsum]
      have hh : (∑ j, X j ω) / (n : ℝ) < p - δ := by linarith
      have hk := (div_lt_iff₀ hn').mp hh
      dsimp [E]
      linarith only [hk]
  calc
    _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le A B
    _ ≤ _ := by change μ.real A ≤ Real.exp (-(n : ℝ) * (2 * δ^2)) at h₁
                change μ.real B ≤ Real.exp (-(n : ℝ) * (2 * δ^2)) at h₂
                linarith


/-- Allocate error 1/(3m) per scale, with a logarithmic repetition budget. -/
theorem vp4_repetition_budget (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 2048 * Real.log (6*m) + 1 ∧
      (m : ℝ) * (2 * Real.exp (-(n : ℝ)/2048)) ≤ 1/3 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  let z : ℝ := 2048 * Real.log (6*m)
  let n := ⌈z⌉₊
  have hz : 0 < z := by
    dsimp [z]
    have hp : 0 < Real.log (6 * (m : ℝ)) := Real.log_pos (by linarith)
    positivity
  have hceil : z ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < n := by exact_mod_cast hz.trans_le hceil
  refine ⟨n,hn,(Nat.ceil_lt_add_one hz.le).le,?_⟩
  have harg : -(n : ℝ)/2048 ≤ - Real.log (6*m) := by
    dsimp [z] at hceil
    linarith
  have he : Real.exp (-(n : ℝ)/2048) ≤ (6*(m : ℝ))⁻¹ := by
    calc
      _ ≤ Real.exp (- Real.log (6 * (m : ℝ))) := Real.exp_le_exp.mpr harg
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  calc
    _ ≤ (m : ℝ) * (2 * (6*(m : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) hm'.le
    _ = 1/3 := by field_simp [hm'.ne'] <;> ring

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

/-- Once a circuit output is a tensor product, its finite Born weights on
rectangular events factor into the one-register Born weights. -/
theorem vp4_born_rectangle {J : Type} [Fintype J] [DecidableEq J]
    (K : J → Type) [∀ j, Fintype (K j)]
    (ψ : ∀ j, K j → ℂ) (P : ∀ j, K j → Prop) :
    (∑ x : (∀ j, K j), if ∀ j, P j (x j) then ‖∏ j, ψ j (x j)‖ ^ 2 else 0) =
      ∏ j, ∑ k, if P j k then ‖ψ j k‖ ^ 2 else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ j, P j (x j)
  · simp [h, Complex.norm_prod, Finset.prod_pow]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    have hzero : (∏ j, if P j (x j) then ‖ψ j (x j)‖ ^ 2 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [h,hzero]

theorem vp4_born_normalized {J : Type} [Fintype J] [DecidableEq J]
    (K : J → Type) [∀ j, Fintype (K j)] (ψ : ∀ j, K j → ℂ)
    (hn : ∀ j, ∑ k, ‖ψ j k‖^2 = 1) :
    ∑ x : (∀ j, K j), ‖∏ j, ψ j (x j)‖ ^ 2 = 1 := by
  simpa [hn] using vp4_born_rectangle K ψ (fun _ _ => True)


open MeasureTheory ProbabilityTheory
open scoped ENNReal

def vp4_bornPMF {K : Type} [Fintype K]
    (ψ : K → ℂ) (hn : ∑ k, ‖ψ k‖^2 = 1) : PMF K :=
  PMF.ofFintype (fun k => ENNReal.ofReal (‖ψ k‖^2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hn]
    simp)

theorem vp4_born_singleton {K : Type} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ψ : K → ℂ) (hn : ∑ k, ‖ψ k‖^2 = 1) (k : K) :
    (vp4_bornPMF ψ hn).toMeasure {k} = ENNReal.ofReal (‖ψ k‖^2) := by
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rfl

/-- The Born measure of a tensor product equals the product of the marginal
Born measures. This supplies the measure-theoretic independence bridge,
conditional on the actual circuit output having the product form. -/
theorem vp4_born_product_measure {J : Type} [Fintype J] [DecidableEq J]
    (K : J → Type) [∀ j, Fintype (K j)] [∀ j, MeasurableSpace (K j)]
    [∀ j, MeasurableSingletonClass (K j)]
    (ψ : ∀ j, K j → ℂ) (hn : ∀ j, ∑ k, ‖ψ j k‖^2 = 1) :
    (vp4_bornPMF (K := ∀ j, K j) (fun x => ∏ j, ψ j (x j)) (vp4_born_normalized K ψ hn)).toMeasure =
      Measure.pi (fun j => (vp4_bornPMF (ψ j) (hn j)).toMeasure) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [vp4_born_singleton, Measure.pi_singleton]
  simp only [vp4_born_singleton, Complex.norm_prod, ← Finset.prod_pow]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)


theorem vp4_born_flag_integral {K : Type} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ψ : K → ℂ) (hn : ∑ k, ‖ψ k‖^2 = 1) (P : K → Prop) :
    (∫ k, (if P k then 1 else 0 : ℝ) ∂(vp4_bornPMF ψ hn).toMeasure) =
      ∑ k, if P k then ‖ψ k‖^2 else 0 := by
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (ENNReal.ofReal (‖ψ k‖^2)).toReal • (if P k then 1 else 0 : ℝ) = _
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  by_cases h : P k <;> simp [h, smul_eq_mul]

theorem vp4_born_coordinate_indep {J : Type} [Fintype J] [DecidableEq J]
    (K : J → Type) [∀ j, Fintype (K j)] [∀ j, MeasurableSpace (K j)]
    [∀ j, MeasurableSingletonClass (K j)]
    (ψ : ∀ j, K j → ℂ) (hn : ∀ j, ∑ k, ‖ψ j k‖^2 = 1)
    (X : ∀ j, K j → ℝ) (hm : ∀ j, Measurable (X j)) :
    iIndepFun (fun j (x : ∀ j, K j) => X j (x j))
      (vp4_bornPMF (K := ∀ j, K j) (fun x => ∏ j, ψ j (x j)) (vp4_born_normalized K ψ hn)).toMeasure := by
  rw [vp4_born_product_measure K ψ hn]
  exact iIndepFun_pi (fun j => (hm j).aemeasurable)


def vp4_tensor_matrix {J : Type} [Fintype J] (K : J → Type)
    (M : ∀ j, Matrix (K j) (K j) ℂ) :
    Matrix (∀ j, K j) (∀ j, K j) ℂ :=
  Matrix.of fun x y => ∏ j, M j (x j) (y j)

/-- Compiling independent-register gates has no cross terms. -/
theorem vp4_tensor_mul {J : Type} [Fintype J] [DecidableEq J] (K : J → Type)
    [∀ j, Fintype (K j)] (M N : ∀ j, Matrix (K j) (K j) ℂ) :
    vp4_tensor_matrix K M * vp4_tensor_matrix K N = vp4_tensor_matrix K (fun j => M j * N j) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, vp4_tensor_matrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib]

theorem vp4_tensor_mulVec {J : Type} [Fintype J] [DecidableEq J] (K : J → Type)
    [∀ j, Fintype (K j)] (M : ∀ j, Matrix (K j) (K j) ℂ) (v : ∀ j, K j → ℂ) :
    (vp4_tensor_matrix K M).mulVec (fun x => ∏ j, v j (x j)) =
      fun x => ∏ j, (M j).mulVec (v j) (x j) := by
  classical
  funext x
  simp only [Matrix.mulVec, dotProduct, vp4_tensor_matrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib]

theorem vp4_tensor_id {J : Type} [Fintype J] [DecidableEq J] (K : J → Type)
    [∀ j, DecidableEq (K j)] :
    vp4_tensor_matrix K (fun _ => 1) = 1 := by
  classical
  ext x y
  simp only [vp4_tensor_matrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y; simp
  · have hj' : ¬ (∀ j, x j = y j) := fun hh => h (funext hh)
    obtain ⟨j, hj⟩ := not_forall.mp hj'
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)


theorem vp4_born_event {K : Type} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ψ : K → ℂ) (hn : ∑ k, ‖ψ k‖^2 = 1) (s : Set K) :
    (vp4_bornPMF ψ hn).toMeasure.real s = ∑ k, if k ∈ s then ‖ψ k‖^2 else 0 := by
  classical
  rw [measureReal_def, PMF.toMeasure_apply _ (Set.toFinite s).measurableSet, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∈ s <;>
      simp [Set.indicator, h, vp4_bornPMF, ENNReal.toReal_ofReal (sq_nonneg ‖ψ k‖)]
  · intro k _
    by_cases h : k ∈ s <;> simp [Set.indicator, h, vp4_bornPMF]


/-- Tail bound expressed directly as a sum of circuit-style Born weights,
assuming the state is an exact tensor product of repeated trial states. -/
theorem vp4_repeated_born_tail {K : Type} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ψ : K → ℂ) (hnorm : ∑ k, ‖ψ k‖^2 = 1)
    (flag : K → Prop) (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 ≤ δ) :
    let X : K → ℝ := fun k => if flag k then 1 else 0
    let p : ℝ := ∑ k, if flag k then ‖ψ k‖^2 else 0
    (∑ x : Fin n → K, if δ < |(∑ j, X (x j)) / (n : ℝ) - p| then
      ‖∏ j, ψ (x j)‖^2 else 0) ≤ 2 * Real.exp (-(n : ℝ) * (2 * δ^2)) := by
  classical
  let X : K → ℝ := fun k => if flag k then 1 else 0
  let p : ℝ := ∑ k, if flag k then ‖ψ k‖^2 else 0
  let ψT : (Fin n → K) → ℂ := fun x => ∏ j, ψ (x j)
  have hnT : ∑ x, ‖ψT x‖^2 = 1 :=
    vp4_born_normalized (fun _ : Fin n => K) (fun _ => ψ) (fun _ => hnorm)
  let μ : Measure (Fin n → K) := (vp4_bornPMF ψT hnT).toMeasure
  have hμ : μ = Measure.pi (fun _ : Fin n => (vp4_bornPMF ψ hnorm).toMeasure) :=
    vp4_born_product_measure (fun _ : Fin n => K) (fun _ => ψ) (fun _ => hnorm)
  have hm := measurable_of_finite X
  have hX : iIndepFun (fun j : Fin n => fun (x : Fin n → K) => X (x j)) μ :=
    vp4_born_coordinate_indep (fun _ : Fin n => K) (fun _ => ψ)
      (fun _ => hnorm) (fun _ => X) (fun _ => hm)
  have hI (j : Fin n) : (∫ x, X (x j) ∂μ) = p := by
    rw [hμ]
    have hp := (measurePreserving_eval (fun _ : Fin n =>
      (vp4_bornPMF ψ hnorm).toMeasure) j).map_eq
    have he := integral_map (f := X) (μ := Measure.pi (fun _ : Fin n =>
      (vp4_bornPMF ψ hnorm).toMeasure))
      ((measurable_pi_apply j).aemeasurable)
      (by rw [hp]; exact hm.aestronglyMeasurable)
    rw [hp] at he
    rw [← he]
    exact vp4_born_flag_integral ψ hnorm flag
  have h := vp4_mean_tail μ n hn (fun j x => X (x j)) p δ hδ hX
    (fun j => hm.comp (measurable_pi_apply j))
    (fun j x => by by_cases h : flag (x j) <;> simp [X,h]) hI
  dsimp only
  rw [show μ.real {x | δ < |(∑ j, X (x j)) / (n : ℝ) - p|} = _ from
    vp4_born_event ψT hnT _] at h
  exact h


/-- Lifting per-scale failure estimates to the joint experiment only requires
the marginal law at each scale, not independence between scales. -/
theorem vp4_failure_union {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : J → Set Ω)
    (hm : ∀ j, MeasurableSet (bad j)) (budget : J → ℝ)
    (he : ∀ j, μ.real (bad j) ≤ budget j) (hs : (∑ j, budget j) ≤ 1/3) :
    2/3 ≤ μ.real {ω | ∀ j, ω ∉ bad j} := by
  classical
  have hB : MeasurableSet (⋃ j, bad j) := MeasurableSet.iUnion hm
  have hEq : {ω | ∀ j, ω ∉ bad j} = (⋃ j, bad j)ᶜ := by
    ext ω; simp
  rw [hEq, measureReal_compl hB]
  have h := (measureReal_iUnion_fintype_le (μ := μ) bad).trans
    ((Finset.sum_le_sum (fun j _ => he j)).trans hs)
  have hone : μ.real Set.univ = 1 := by simp [measureReal_def]
  linarith


theorem vp4_estimation_repetition (δ : ℝ) (hδ : 0 < δ) :
    let n := ⌈Real.log 32 / (2 * δ^2)⌉₊
    0 < n ∧ 2 * Real.exp (-(n : ℝ) * (2 * δ^2)) ≤ 1/16 := by
  let q := 2 * δ^2
  let n := ⌈Real.log 32 / q⌉₊
  have hq : 0 < q := by dsimp [q]; positivity
  have hlog : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hn : Real.log 32 / q ≤ (n:ℝ) := Nat.le_ceil _
  have hn0 : 0 < n := by exact_mod_cast (div_pos hlog hq).trans_le hn
  have hb : Real.log 32 ≤ (n:ℝ) * q := (div_le_iff₀ hq).mp hn
  refine ⟨hn0, ?_⟩
  change 2 * Real.exp (-(n:ℝ) * q) ≤ _
  calc
    _ ≤ 2 * Real.exp (-Real.log 32) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      linarith
    _ = 1/16 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num



/-- A parameter-dependent lower bound L on the success amplitude determines
the number of flags before any instance-specific query has run. -/
theorem vp4_relative_born_mass {K : Type} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ψ : K → ℂ) (hnorm : ∑ k, ‖ψ k‖^2 = 1)
    (flag : K → Prop) (L : ℝ) (hL : 0 < L)
    (hl : (L/16)^2 ≤ ∑ k, if flag k then ‖ψ k‖^2 else 0) :
    let p : ℝ := ∑ k, if flag k then ‖ψ k‖^2 else 0
    let δ : ℝ := (L/16)^2/32
    let n : ℕ := ⌈Real.log 32 / (2 * δ^2)⌉₊
    let est (x : Fin n → K) := (∑ j, if flag (x j) then (1:ℝ) else 0) / (n:ℝ)
    0 < n ∧ (15:ℝ)/16 ≤ (∑ x : Fin n → K,
      if |est x - p| ≤ p/32 then ‖∏ j, ψ (x j)‖^2 else 0) := by
  classical
  let p : ℝ := ∑ k, if flag k then ‖ψ k‖^2 else 0
  let δ : ℝ := (L/16)^2/32
  let n : ℕ := ⌈Real.log 32 / (2 * δ^2)⌉₊
  let est (x : Fin n → K) := (∑ j, if flag (x j) then (1:ℝ) else 0) / (n:ℝ)
  let w (x : Fin n → K) := ‖∏ j, ψ (x j)‖^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨hn, hexp⟩ := vp4_estimation_repetition δ hδ
  have htail := (vp4_repeated_born_tail ψ hnorm flag n hn δ hδ.le).trans hexp
  change (∑ x : Fin n → K, if δ < |est x-p| then w x else 0) ≤ 1/16 at htail
  have hpδ : δ ≤ p/32 := by change (L/16)^2/32 ≤ p/32; linarith
  have hb : (∑ x : Fin n → K, if p/32 < |est x-p| then w x else 0) ≤ 1/16 := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) htail
    by_cases hx : p/32 < |est x-p|
    · simp [hx, hpδ.trans_lt hx]
    · simp only [if_neg hx]
      split <;> (try dsimp [w]) <;> positivity
  have htot : (∑ x : Fin n → K, w x) = 1 :=
    vp4_born_normalized (fun _ : Fin n => K) (fun _ => ψ) (fun _ => hnorm)
  have hadd : (∑ x : Fin n → K, if |est x-p| ≤ p/32 then w x else 0) +
      (∑ x : Fin n → K, if p/32 < |est x-p| then w x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← htot]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : |est x-p| ≤ p/32
    · simp [hx, not_lt_of_ge hx]
    · simp [hx, lt_of_not_ge hx]
  exact ⟨hn, by linarith⟩



/-- A deliberately loose instance-uniform lower bound on the real
filter amplitude, so repetitions and padding may depend only on μ. -/
theorem vp4_filter_amplitude_lower (μ t a : ℝ) (hμ : 1 ≤ μ)
    (hlo : 1/(2*μ) ≤ t) (hhi : t ≤ 2*μ)
    (ha : |a - t/(1+t^2)| ≤ (1/2) * (t/(1+t^2))) :
    0 < 1/(4*μ*(1+4*μ^2)) ∧ 1/(4*μ*(1+4*μ^2)) ≤ a := by
  have hμ0 : 0 < μ := by linarith
  have hM : 0 < 1+4*μ^2 := by positivity
  have hv : 0 < 1+t^2 := by positivity
  have ht : 0 ≤ t := le_trans (by positivity) hlo
  have hd : 1+t^2 ≤ 1+4*μ^2 := by
    nlinarith only [(sq_le_sq₀ ht (by positivity)).mpr hhi]
  have hq : (1/(2*μ))/(1+4*μ^2) ≤ t/(1+t^2) :=
    le_trans (div_le_div_of_nonneg_right hlo hM.le) (div_le_div_of_nonneg_left ht hv hd)
  have hhalf : (1/2) * (t/(1+t^2)) ≤ a := by linarith [(abs_le.mp ha).1]
  refine ⟨by positivity, ?_⟩
  calc
    _ = (1/2) * ((1/(2*μ))/(1+4*μ^2)) := by field_simp [hμ0.ne',hM.ne'] <;> ring
    _ ≤ (1/2) * (t/(1+t^2)) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ ≤ a := hhalf


end
end
end T4Relative

namespace T4Grid
set_option autoImplicit false

noncomputable def vp4_q (t : ℝ) : ℝ := t / (1+t^2)

theorem vp4_q_small {t : ℝ} (_h0 : 0 ≤ t) (h : t ≤ 1/4) :
    vp4_q t ≤ 1/4 := by
  have hp : 0 < 1+t^2 := by positivity
  unfold vp4_q
  apply (div_le_iff₀ hp).2
  nlinarith [sq_nonneg t]

theorem vp4_q_large {t : ℝ} (h₁ : 1 ≤ t) (h₂ : t ≤ 2) :
    2/5 ≤ vp4_q t := by
  have hp : 0 < 1+t^2 := by positivity
  have hh : 0 ≤ (2-t)*(2*t-1) :=
    mul_nonneg (sub_nonneg.mpr h₂) (by linarith)
  unfold vp4_q
  apply (le_div_iff₀ hp).2
  nlinarith

theorem vp4_emp_small {t y z : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/4)
    (hy : 0 ≤ y) (hrel : |y-vp4_q t| ≤ vp4_q t / 32)
    (he : |z-y^2| ≤ 1/32) : z < 1/9 := by
  have hq := vp4_q_small h0 ht
  have hr := (abs_le.mp hrel).2
  have hy' : y ≤ 33/128 := by linarith
  have hys := pow_le_pow_left₀ hy hy' 2
  have he' := (abs_le.mp he).2
  norm_num at hys
  linarith

theorem vp4_emp_large {t y z : ℝ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2)
    (hrel : |y-vp4_q t| ≤ vp4_q t / 32)
    (he : |z-y^2| ≤ 1/32) : 1/9 < z := by
  have hq := vp4_q_large ht₁ ht₂
  have hr := (abs_le.mp hrel).1
  have hy' : 31/80 ≤ y := by linarith
  have hys := pow_le_pow_left₀ (show (0:ℝ) ≤ 31/80 by norm_num) hy' 2
  have he' := (abs_le.mp he).1
  norm_num at hys
  linarith

theorem vp4_dyadic_threshold {n : ℝ} {M : ℕ} (hn : 1 ≤ n) (hcap : n ≤ (2 : ℝ)^M)
    (y z : ℕ → ℝ) (hy : ∀ j ≤ M, 0 ≤ y j)
    (hr : ∀ j ≤ M, |y j-vp4_q ((2:ℝ)^j/n)| ≤ vp4_q ((2:ℝ)^j/n)/32)
    (he : ∀ j ≤ M, |z j-(y j)^2| ≤ 1/32) :
    ∃ j ≤ M, 1/9 < z j ∧ (∀ i < j, z i ≤ 1/9) ∧
      1/4 ≤ n/(2:ℝ)^j ∧ n/(2:ℝ)^j < 4 := by
  classical
  have hn' : 0 < n := by linarith
  have hcross : ∃ j : ℕ, n ≤ (2:ℝ)^j := ⟨M,hcap⟩
  let k := Nat.find hcross
  have hk : n ≤ (2:ℝ)^k := Nat.find_spec hcross
  have hkM : k ≤ M := Nat.find_min' hcross hcap
  have hkLt : (2:ℝ)^k < 2*n := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]; linarith
    · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
      have hp : (2:ℝ)^i < n := lt_of_not_ge (Nat.find_min hcross (by omega : i < k))
      rw [hi,pow_succ]
      linarith
  have hkHit : 1/9 < z k := vp4_emp_large
    ((le_div_iff₀ hn').2 (by simpa using hk))
    ((div_le_iff₀ hn').2 hkLt.le) (hr k hkM) (he k hkM)
  have hhit : ∃ j : ℕ, 1/9 < z j := ⟨k,hkHit⟩
  let j := Nat.find hhit
  have hjk : j ≤ k := Nat.find_min' hhit hkHit
  have hjM : j ≤ M := hjk.trans hkM
  have hjHit : 1/9 < z j := Nat.find_spec hhit
  have hp : 0 < (2:ℝ)^j := by positivity
  have hjpow : (2:ℝ)^j ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hjk
  have hlow : 1/4 ≤ n/(2:ℝ)^j := (le_div_iff₀ hp).2 (by linarith)
  have hhigh : n/(2:ℝ)^j < 4 := by
    by_contra! h
    have hh : (2:ℝ)^j/n ≤ 1/4 := (div_le_iff₀ hn').2 (by
      have := (le_div_iff₀ hp).1 h
      linarith)
    have hsmall := vp4_emp_small (by positivity) hh (hy j hjM) (hr j hjM) (he j hjM)
    exact (not_lt_of_ge hjHit.le) hsmall
  exact ⟨j,hjM,hjHit,fun i hi => le_of_not_gt (Nat.find_min hhit hi),hlow,hhigh⟩



end T4Grid

namespace T4Concentration
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open T4Relative (vp4_bornPMF vp4_born_normalized vp4_born_product_measure vp4_born_coordinate_indep vp4_born_flag_integral vp4_born_event vp4_mean_tail vp4_failure_union)

def vp4_bit (b : Bool) : ℝ := if b then 1 else 0
def vp4_weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def vp4_bitamp (p : ℝ) (b : Bool) : ℂ := (Real.sqrt (vp4_weight p b) : ℝ)

theorem vp4_bitamp_mass {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    ‖vp4_bitamp p b‖^2 = vp4_weight p b := by
  have h : 0 ≤ vp4_weight p b := by cases b <;> simp [vp4_weight, h0, sub_nonneg.mpr h1]
  rw [vp4_bitamp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h]

theorem vp4_bitamp_norm {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ b, ‖vp4_bitamp p b‖^2 = 1 := by
  simp_rw [vp4_bitamp_mass h0 h1]
  simp [Fintype.sum_bool, vp4_weight]

def vp4_empirical {J : Type} {r : ℕ} (x : J × Fin r → Bool) (i : J) : ℝ :=
  (∑ j, vp4_bit (x (i,j))) / (r:ℝ)

open Classical in
theorem vp4_grouped_bernoulli {J : Type} [Fintype J] [DecidableEq J] (r : ℕ) (hr : 0 < r)
    (p : J → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbudget : (Fintype.card J : ℝ) * (2 * Real.exp (-(r:ℝ)*(2*δ^2))) ≤ 1/3) :
    2/3 ≤ ∑ x : J × Fin r → Bool,
      if ∀ i, |vp4_empirical x i-p i| ≤ δ then
        ∏ j, vp4_weight (p j.1) (x j) else 0 := by
  classical
  let K : J × Fin r → Type := fun _ => Bool
  let ψ : (J × Fin r) → Bool → ℂ := fun j => vp4_bitamp (p j.1)
  have hn : ∀ j, ∑ b, ‖ψ j b‖^2 = 1 :=
    fun j => vp4_bitamp_norm (hp0 j.1) (hp1 j.1)
  let ψT : (J × Fin r → Bool) → ℂ := fun x => ∏ j, ψ j (x j)
  have hnT : ∑ x, ‖ψT x‖^2 = 1 := vp4_born_normalized K ψ hn
  let μ : Measure (J × Fin r → Bool) := (vp4_bornPMF ψT hnT).toMeasure
  have hm : Measurable vp4_bit := measurable_of_finite _
  have hprod : μ = Measure.pi (fun j => (vp4_bornPMF (ψ j) (hn j)).toMeasure) :=
    vp4_born_product_measure K ψ hn
  have hfull : iIndepFun (fun j (x : J × Fin r → Bool) => vp4_bit (x j)) μ :=
    vp4_born_coordinate_indep K ψ hn (fun _ => vp4_bit) (fun _ => hm)
  have hI (j : J × Fin r) : (∫ x, vp4_bit (x j) ∂μ) = p j.1 := by
    rw [hprod]
    let ν := fun j => (vp4_bornPMF (ψ j) (hn j)).toMeasure
    have hp := (measurePreserving_eval ν j).map_eq
    have he := integral_map (f := vp4_bit) (μ := Measure.pi ν)
      ((measurable_pi_apply j).aemeasurable) (by rw [hp]; exact hm.aestronglyMeasurable)
    rw [hp] at he
    rw [← he]
    change (∫ x, vp4_bit x ∂(vp4_bornPMF (ψ j) (hn j)).toMeasure) = _
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp [vp4_bornPMF, vp4_bit, ψ, ENNReal.toReal_ofReal (sq_nonneg _),
      vp4_bitamp_mass (hp0 j.1) (hp1 j.1), vp4_weight, smul_eq_mul, hp0 j.1]
  let bad : J → Set (J × Fin r → Bool) :=
    fun i => {x | δ < |vp4_empirical x i - p i|}
  have hb (i : J) : μ.real (bad i) ≤ 2 * Real.exp (-(r : ℝ) * (2 * δ^2)) := by
    apply vp4_mean_tail μ r hr (fun j x => vp4_bit (x (i,j))) (p i) δ hδ
    · exact iIndepFun.precomp (g := fun j : Fin r => (i,j))
        (fun _ _ h => congrArg Prod.snd h) hfull
    · exact fun j => hm.comp (measurable_pi_apply (i,j))
    · intro j x
      cases h : x (i,j) <;> norm_num [vp4_bit, h]
    · exact fun j => hI (i,j)
  have hu := vp4_failure_union μ bad (fun i => (Set.toFinite (bad i)).measurableSet)
    (fun _ => 2 * Real.exp (-(r : ℝ) * (2 * δ^2))) hb (by simpa [nsmul_eq_mul] using hbudget)
  rw [show μ.real {x | ∀ j, x ∉ bad j} = _ from vp4_born_event ψT hnT _] at hu
  convert hu using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀ i, |vp4_empirical x i-p i| ≤ δ
  · have hy : x ∈ {x | ∀ j, x ∉ bad j} := by simpa [bad, not_lt] using hx
    rw [if_pos hx, if_pos hy]
    simp only [ψT, Complex.norm_prod, ← Finset.prod_pow, ψ, vp4_bitamp_mass (hp0 _) (hp1 _)]
  · have hy : x ∉ {x | ∀ j, x ∉ bad j} := by simpa [bad, not_lt] using hx
    rw [if_neg hx, if_neg hy]

theorem vp4_grouped_reps (M : ℕ) (hM : 0 < M) (δ : ℝ) (hδ : 0 < δ) :
    let r := ⌈Real.log (6*M) / (2*δ^2)⌉₊
    0 < r ∧ (M:ℝ) * (2 * Real.exp (-(r:ℝ)*(2*δ^2))) ≤ 1/3 := by
  let q := 2 * δ^2
  let r := ⌈Real.log (6*M) / q⌉₊
  have hq : 0 < q := by dsimp [q]; positivity
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hz : (1:ℝ) < 6*M := by linarith
  have hl := Real.log_pos hz
  have hr : Real.log (6*M) / q ≤ (r:ℝ) := Nat.le_ceil _
  have hrp : 0 < r := by exact_mod_cast (div_pos hl hq).trans_le hr
  refine ⟨hrp,?_⟩
  have hle := (div_le_iff₀ hq).mp hr
  change (M:ℝ) * (2*Real.exp (-(r:ℝ)*q)) ≤ 1/3
  have he := Real.exp_le_exp.mpr (show -(r:ℝ)*q ≤ -Real.log (6*M) by linarith)
  calc
    _ ≤ (M:ℝ)*(2*Real.exp (-Real.log (6*M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
    _ = 1/3 := by
      rw [Real.exp_neg, Real.exp_log (by positivity : (0:ℝ) < 6*M)]
      field_simp <;> ring


end
end T4Concentration

namespace T4Many
set_option autoImplicit false
noncomputable section
open BeyondKappaQLS Matrix
open scoped ComplexConjugate
open T4Sample (vp4_jobs vp4_calWork vp4_calIndex vp4_calEquiv vp4_calEquiv_zero vp4_calOrder vp4_calOrder_ok vp4_work vp4_ordinaryAlg vp4_ordinarySteps vp4_ordinary_counts vp4_sampleSteps vp4_sampleSteps_legal vp4_sampleSteps_exact vp4_sampleSteps_Bernoulli vp4_goodPred vp4_gateOK vp4_reindex_step vp4_reindex_counts vp4_reindex_legal vp4_eval_reindex)
open T4Calibration (vp4_calEncode)

def vp4_manyRaw (k N nA : ℕ) (p : ℕ × (vp4_jobs k → ℝ)) :
    List (QStep (vp4_calIndex N nA p.1 k) (Fin nA) (Fin N)) :=
  vp4_sampleSteps (0 : vp4_jobs k) (vp4_calOrder k)
    (fun j => vp4_ordinarySteps N nA (p.2 j,p.1))

theorem vp4_manyRaw_legal (k N nA : ℕ) (p : ℕ × (vp4_jobs k → ℝ)) :
    ∀ s ∈ vp4_manyRaw k N nA p, vp4_gateOK s :=
  vp4_sampleSteps_legal _ _ _ (fun j s hs V e => vp4_ordinaryAlg.gate_unitary N nA (p.2 j,p.1) s hs V e)

def vp4_manySteps (k N nA : ℕ) (p : ℕ × (vp4_jobs k → ℝ)) :
    List (QStep (Fin (vp4_calWork N nA p.1 k + 1)) (Fin nA) (Fin N)) :=
  if h : N ≠ 0 ∧ nA ≠ 0 then
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    (vp4_manyRaw k N nA p).map (vp4_reindex_step (vp4_calEquiv N nA p.1 k))
  else List.replicate ((k+1)*(2*p.1)) (.callA false ∅) ++
    List.replicate ((k+1)*(2*p.1)) (.callB false ∅)

def vp4_manyAlg (k : ℕ) : QueryAlg (ℕ × (vp4_jobs k → ℝ)) where
  work := fun N nA p => vp4_calWork N nA p.1 k
  steps := vp4_manySteps k
  gate_unitary := by
    intro N nA p s hs V hV
    unfold vp4_manySteps at hs
    split at hs
    · rename_i h
      letI : NeZero N := ⟨h.1⟩
      letI : NeZero nA := ⟨h.2⟩
      exact vp4_reindex_legal _ _ (vp4_manyRaw_legal k N nA p) s hs V hV
    · simp only [List.mem_append, List.mem_replicate] at hs
      rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hV

theorem vp4_manyRaw_counts (k N nA : ℕ) (p : ℕ × (vp4_jobs k → ℝ)) :
    (vp4_manyRaw k N nA p).countP QStep.isCallA = (k+1)*(2*p.1) ∧
    (vp4_manyRaw k N nA p).countP QStep.isCallB = (k+1)*(2*p.1) := by
  obtain ⟨hd,ha⟩ := vp4_calOrder_ok k
  have h := (vp4_sampleSteps_exact (R := Fin (vp4_work p.1+1)) (a := Fin nA) (I := Fin N) (0 : vp4_jobs k) (vp4_calOrder k)
    (fun j => vp4_ordinarySteps N nA (p.2 j,p.1)) hd ha
    (0 : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (0 : Matrix (Fin N) (Fin N) ℂ)).2
  have hc (j : vp4_jobs k) :=
    vp4_ordinary_counts N nA (p.2 j) p.1
  have hA (j : vp4_jobs k) :
      (vp4_ordinarySteps N nA (p.2 j,p.1)).countP QStep.isCallA = 2*p.1 := (hc j).1
  have hB (j : vp4_jobs k) :
      (vp4_ordinarySteps N nA (p.2 j,p.1)).countP QStep.isCallB = 2*p.1 := (hc j).2
  have hl : (vp4_calOrder k).length = k+1 := by rw [vp4_calOrder, List.length_ofFn]
  simpa only [vp4_manyRaw, hA, hB, List.map_const', List.sum_replicate, hl, nsmul_eq_mul, Nat.cast_id] using h

theorem vp4_manyAlg_counts (k N nA : ℕ) (p : ℕ × (vp4_jobs k → ℝ)) :
    (vp4_manyAlg k).queriesA N nA p = (k+1)*(2*p.1) ∧
    (vp4_manyAlg k).queriesB N nA p = (k+1)*(2*p.1) := by
  change (vp4_manySteps k N nA p).countP QStep.isCallA = _ ∧
    (vp4_manySteps k N nA p).countP QStep.isCallB = _
  unfold vp4_manySteps
  split
  · rename_i h
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    have hc := vp4_reindex_counts (vp4_calEquiv N nA p.1 k) (vp4_manyRaw k N nA p)
    exact ⟨hc.1.trans (vp4_manyRaw_counts k N nA p).1, hc.2.trans (vp4_manyRaw_counts k N nA p).2⟩
  · simp [List.countP_append,List.countP_replicate,QStep.isCallA,QStep.isCallB]

theorem vp4_manyRun_encoded (N nA : ℕ) [NeZero N] [NeZero nA]
    (m k : ℕ) (β : vp4_jobs k → ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (f : vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N) :
    (vp4_manyAlg k).run N nA (m,β) OA Ob (vp4_calEncode N nA m k f) (0,0,0) =
      evalSteps (vp4_manyRaw k N nA (m,β)) OA Ob
        (vp4_physical_basis (0 : vp4_jobs k) f) ((fun _ => (0,0,0),0),0,0) := by
  change evalSteps (vp4_manySteps k N nA (m,β)) OA Ob _ _ = _
  have hh : N ≠ 0 ∧ nA ≠ 0 := ⟨NeZero.ne N, NeZero.ne nA⟩
  unfold vp4_manySteps
  rw [dif_pos hh, vp4_eval_reindex]
  have hz : (vp4_calEquiv N nA m k).symm 0 = (fun _ => (0,0,0),0) :=
    (Equiv.symm_apply_eq _).2 (vp4_calEquiv_zero N nA m k).symm
  let r := vp4_physical_basis (0 : vp4_jobs k) f
  let e := vp4_calEquiv N nA m k
  change evalSteps (vp4_manyRaw k N nA (m,β)) OA Ob
      (e.symm (e r.1),r.2) (e.symm 0,0,0) =
    evalSteps (vp4_manyRaw k N nA (m,β)) OA Ob r ((fun _ => (0,0,0),0),0,0)
  rw [Equiv.symm_apply_apply, show e.symm 0 = _ from hz]

open Classical in
theorem vp4_manyOutcome (N nA : ℕ) [NeZero N] [NeZero nA]
    (m k : ℕ) (β : vp4_jobs k → ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (E : (vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N) → Prop) :
    (vp4_manyAlg k).outcomeProb N nA (m,β) OA Ob
        (fun o => E ((vp4_calEncode N nA m k).symm o)) =
      ∑ f : vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N,
        if E f then ‖evalSteps (vp4_manyRaw k N nA (m,β)) OA Ob
          (vp4_physical_basis (0 : vp4_jobs k) f) ((fun _ => (0,0,0),0),0,0)‖^2 else 0 := by
  classical
  unfold QueryAlg.outcomeProb
  rw [Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (vp4_calEncode N nA m k) _ _ ?_
  intro f
  by_cases hf : E f
  · have hg : E ((vp4_calEncode N nA m k).symm (vp4_calEncode N nA m k f)) := by simpa only [Equiv.symm_apply_apply] using hf
    rw [if_pos hf, if_pos hg, vp4_manyRun_encoded]
  · have hg : ¬ E ((vp4_calEncode N nA m k).symm (vp4_calEncode N nA m k f)) := by simpa only [Equiv.symm_apply_apply] using hf
    rw [if_neg hf, if_neg hg]

theorem vp4_manyOutcome_Bernoulli (N nA : ℕ) [NeZero N] [NeZero nA]
    (m k : ℕ) (β : vp4_jobs k → ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (bits : vp4_jobs k → Bool) :
    let p j := vnorm (vp4_ordinaryAlg.output N nA (β j,m) OA Ob)^2
    (vp4_manyAlg k).outcomeProb N nA (m,β) OA Ob
      (fun o => ∀ j, vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j) = bits j) =
        ∏ j, if bits j then p j else 1-p j := by
  dsimp only
  let E := fun f : vp4_jobs k → Fin (vp4_work m+1) × Fin nA × Fin N =>
    ∀ j, vp4_goodPred (vp4_work m+1) nA N (f j) = bits j
  change (vp4_manyAlg k).outcomeProb N nA (m,β) OA Ob (fun o => E ((vp4_calEncode N nA m k).symm o)) = _
  rw [vp4_manyOutcome]
  obtain ⟨hd,ha⟩ := vp4_calOrder_ok k
  have h := vp4_sampleSteps_Bernoulli (R := vp4_work m+1) (a := nA) (I := N) (0 : vp4_jobs k) (vp4_calOrder k)
    (fun j => vp4_ordinarySteps N nA (β j,m)) hd ha OA Ob hOA hOb
    (fun j s hs V e => vp4_ordinaryAlg.gate_unitary N nA (β j,m) s hs V e) bits
  dsimp only at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : ∀ j, vp4_goodPred (vp4_work m+1) nA N (f j) = bits j
  · have he : E f := hf
    rw [if_pos he, if_pos hf] <;> rfl
  · have he : ¬ E f := hf
    rw [if_neg he, if_neg hf]

theorem vp4_manyOutcome_flag_event (N nA : ℕ) [NeZero N] [NeZero nA]
    (m k : ℕ) (β : vp4_jobs k → ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (E : (vp4_jobs k → Bool) → Prop) :
    let p j := vnorm (vp4_ordinaryAlg.output N nA (β j,m) OA Ob)^2
    open Classical in
    (vp4_manyAlg k).outcomeProb N nA (m,β) OA Ob
      (fun o => E (fun j => vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j))) =
        ∑ bits : vp4_jobs k → Bool,
          if E bits then (∏ j, if bits j then p j else 1-p j) else 0 := by
  classical
  dsimp only
  let g := fun o : Fin (vp4_calWork N nA m k+1) × Fin nA × Fin N => fun j =>
    vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j)
  let w := fun o : Fin (vp4_calWork N nA m k+1) × Fin nA × Fin N =>
    ‖(vp4_manyAlg k).run N nA (m,β) OA Ob o (0,0,0)‖^2
  unfold QueryAlg.outcomeProb
  rw [Finset.sum_filter]
  refine vp4_push_event g w _ E (fun bits => ?_)
  have h := vp4_manyOutcome_Bernoulli N nA m k β OA Ob hOA hOb bits
  dsimp only at h
  unfold QueryAlg.outcomeProb at h
  rw [Finset.sum_filter] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g x = bits
  · have hyes : ∀ j, vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm x j) = bits j :=
      congrFun hx
    rw [if_pos hx, if_pos hyes]
  · have hno : ¬ ∀ j, vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm x j) = bits j :=
      fun he => hx (funext he)
    rw [if_neg hx, if_neg hno]



end
end T4Many

namespace T4Estimate
set_option autoImplicit false
noncomputable section
open BeyondKappaQLS Matrix
open scoped ComplexConjugate
open T4Sample (vp4_jobs vp4_calWork vp4_work vp4_goodPred vp4_ordinaryAlg vp4_ordinarySteps vp4_eval_unitary vp4_basis_mass_sum vp4_bad_flag_mass vp4_near_lower)
open T4Calibration (vp4_calEncode vp4_uniformDegree vp4_uniform_amplitude vp4_solution_le_alpha)
open T4Many (vp4_manyAlg vp4_manyAlg_counts vp4_manyOutcome_flag_event)
open T4Concentration (vp4_empirical vp4_weight vp4_grouped_bernoulli vp4_grouped_reps)
open T4Grid (vp4_q vp4_dyadic_threshold)

def vp4_scales (α : ℝ) : ℕ := ⌈Real.log α / Real.log 2⌉₊ + 1
def vp4_reps (α : ℝ) : ℕ := ⌈Real.log (6*vp4_scales α) / (2*(1/32 : ℝ)^2)⌉₊
abbrev vp4_width (α : ℝ) : ℕ := vp4_scales α * vp4_reps α - 1
abbrev vp4_gridCopies (α : ℝ) := Fin (vp4_scales α) × Fin (vp4_reps α)

theorem vp4_reps_pos (α : ℝ) : 0 < vp4_reps α :=
  (vp4_grouped_reps (vp4_scales α) (by unfold vp4_scales; omega)
    (1/32) (by norm_num)).1

theorem vp4_width_eq (α : ℝ) :
    vp4_scales α * vp4_reps α = vp4_width α + 1 := by
  have := Nat.mul_pos (show 0 < vp4_scales α by unfold vp4_scales; omega) (vp4_reps_pos α)
  simp only [vp4_width]
  omega

def vp4_gridEquiv (α : ℝ) : vp4_gridCopies α ≃ vp4_jobs (vp4_width α) :=
  finProdFinEquiv.trans (finCongr (vp4_width_eq α))

def vp4_gridBeta (α : ℝ) (j : vp4_jobs (vp4_width α)) : ℝ :=
  (2:ℝ)^((vp4_gridEquiv α).symm j).1.val

def vp4_gridAccess {s r : ℕ} (x : Fin s × Fin r → Bool) (i : ℕ) : ℝ :=
  if h : i < s then vp4_empirical x ⟨i,h⟩ else 0

def vp4_firstHit {s r : ℕ} (x : Fin s × Fin r → Bool) : ℝ :=
  if h : ∃ i : ℕ, i < s ∧ 1/9 < vp4_gridAccess x i then (2:ℝ)^(Nat.find h) else 1

theorem vp4_firstHit_correct {s r : ℕ} (hs : 0 < s) (x : Fin s × Fin r → Bool)
    (n : ℝ) (hn : 1 ≤ n) (hc : n ≤ (2:ℝ)^(s-1)) (y : ℕ → ℝ)
    (hy : ∀ j < s, 0 ≤ y j)
    (hrel : ∀ j < s, |y j-vp4_q ((2:ℝ)^j/n)| ≤ vp4_q ((2:ℝ)^j/n)/32)
    (happ : ∀ j : Fin s, |vp4_empirical x j-(y j)^2| ≤ 1/32) :
    1 / 4 ≤ n / vp4_firstHit x ∧ n / vp4_firstHit x < 4 := by
  obtain ⟨j,hj,hhit,hmin,hlo,hhi⟩ := vp4_dyadic_threshold hn hc y (vp4_gridAccess x)
    (fun i hi => hy i (by omega)) (fun i hi => hrel i (by omega))
    (fun i hi => by
      have h : i < s := by omega
      simpa only [vp4_gridAccess, dif_pos h] using happ ⟨i,h⟩)
  have hh : ∃ i : ℕ, i < s ∧ 1/9 < vp4_gridAccess x i := ⟨j,by omega,hhit⟩
  have he : Nat.find hh = j := (Nat.find_eq_iff hh).mpr
    ⟨⟨by omega, hhit⟩, fun i hi hz => (not_lt_of_ge (hmin i hi)) hz.2⟩
  rw [vp4_firstHit, dif_pos hh, he]
  exact ⟨hlo,hhi⟩

def vp4_gridDecode (α : ℝ) (N nA : ℕ) [NeZero N] [NeZero nA]
    (o : Fin (vp4_calWork N nA (vp4_uniformDegree α (1/32)) (vp4_width α) + 1) × Fin nA × Fin N) :
    vp4_gridCopies α → Bool :=
  fun j => vp4_goodPred (vp4_work (vp4_uniformDegree α (1/32))+1) nA N
    ((vp4_calEncode N nA (vp4_uniformDegree α (1/32)) (vp4_width α)).symm o ((vp4_gridEquiv α) j))

def vp4_gridEstimator : QueryEstimator ℝ where
  work := fun N nA α => (vp4_manyAlg (vp4_width α)).work N nA
    (vp4_uniformDegree α (1/32), vp4_gridBeta α)
  steps := fun N nA α => (vp4_manyAlg (vp4_width α)).steps N nA
    (vp4_uniformDegree α (1/32), vp4_gridBeta α)
  gate_unitary := fun N nA α => (vp4_manyAlg (vp4_width α)).gate_unitary N nA
    (vp4_uniformDegree α (1/32), vp4_gridBeta α)
  est := fun N nA α o =>
    if h : N ≠ 0 ∧ nA ≠ 0 then
      letI : NeZero N := ⟨h.1⟩
      letI : NeZero nA := ⟨h.2⟩
      vp4_firstHit (vp4_gridDecode α N nA o)
    else 1

theorem vp4_gridEstimator_counts (N nA : ℕ) (α : ℝ) :
    vp4_gridEstimator.toQueryAlg.queriesA N nA α =
      (vp4_scales α * vp4_reps α) * (2*vp4_uniformDegree α (1/32)) ∧
    vp4_gridEstimator.toQueryAlg.queriesB N nA α =
      (vp4_scales α * vp4_reps α) * (2*vp4_uniformDegree α (1/32)) := by
  rw [vp4_width_eq α]
  exact vp4_manyAlg_counts (vp4_width α) N nA (vp4_uniformDegree α (1/32), vp4_gridBeta α)

theorem vp4_grid_scales_cover (α : ℝ) (ha : 1 ≤ α) :
    α ≤ (2:ℝ)^(vp4_scales α-1) := by
  let z := Real.log α / Real.log 2
  let J := ⌈z⌉₊
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : z ≤ (J : ℝ) := Nat.le_ceil _
  have hlog : Real.log α ≤ (J : ℝ) * Real.log 2 := (div_le_iff₀ h2).mp hJ
  have ht : vp4_scales α-1 = J := by simp [vp4_scales,J,z]
  rw [ht]
  calc
    α = Real.exp (Real.log α) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((J : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog
    _ = (2 : ℝ)^J := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]


theorem vp4_grid_oneProb_bounds (N nA : ℕ) [NeZero N] [NeZero nA] (β : ℝ) (m : ℕ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) :
    0 ≤ vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2 ∧
    vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2 ≤ 1 := by
  let V := evalSteps (vp4_ordinarySteps N nA (β,m)) OA Ob
  have hv := Matrix.mem_unitaryGroup_iff'.mp
    (vp4_eval_unitary OA Ob hOA hOb _ (vp4_ordinaryAlg.gate_unitary N nA (β,m)))
  have ht := vp4_basis_mass_sum V hv (0,0,0)
  have hb := vp4_bad_flag_mass (fun i => V i (0,0,0)) ht
  refine ⟨sq_nonneg _,?_⟩
  change vnorm (fun i => V (0,0,i) (0,0,0))^2 ≤ 1
  rw [← sub_nonneg, ← hb]
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

theorem vp4_grid_measure (N nA : ℕ) [NeZero N] [NeZero nA] (α : ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1) (E : (vp4_gridCopies α → Bool) → Prop) :
    let p (j : Fin (vp4_scales α)) := vnorm (vp4_ordinaryAlg.output N nA
      ((2:ℝ)^j.val, vp4_uniformDegree α (1/32)) OA Ob)^2
    open Classical in
    vp4_gridEstimator.toQueryAlg.outcomeProb N nA α OA Ob
      (fun o => E (vp4_gridDecode α N nA o)) =
      ∑ x : vp4_gridCopies α → Bool, if E x then ∏ j, vp4_weight (p j.1) (x j) else 0 := by
  classical
  dsimp only
  let e := vp4_gridEquiv α
  let F := e.arrowCongr (Equiv.refl Bool)
  let P (x : vp4_jobs (vp4_width α) → Bool) := E (x ∘ e)
  change (vp4_manyAlg (vp4_width α)).outcomeProb N nA
    (vp4_uniformDegree α (1/32), vp4_gridBeta α) OA Ob
    (fun o => P (fun j => vp4_goodPred (vp4_work (vp4_uniformDegree α (1/32))+1) nA N
      ((vp4_calEncode N nA (vp4_uniformDegree α (1/32)) (vp4_width α)).symm o j))) = _
  rw [vp4_manyOutcome_flag_event N nA _ _ _ OA Ob hOA hOb P]
  symm
  refine Fintype.sum_equiv F _ _ ?_
  intro x
  have hx (j : vp4_gridCopies α) : F x (e j) = x j := by simp [F, Equiv.arrowCongr]
  have hPred : P (F x) = E x := by
    unfold P
    congr 1
    funext j
    exact hx j
  have h (j : vp4_gridCopies α) : vp4_gridBeta α (e j) = (2:ℝ)^j.1.val := by
    simp [vp4_gridBeta,e]
  have hm :
      (∏ j : vp4_jobs (vp4_width α), if F x j then
        vnorm (vp4_ordinaryAlg.output N nA (vp4_gridBeta α j, vp4_uniformDegree α (1/32)) OA Ob)^2
      else 1 - vnorm (vp4_ordinaryAlg.output N nA (vp4_gridBeta α j, vp4_uniformDegree α (1/32)) OA Ob)^2) =
      ∏ j : vp4_gridCopies α, vp4_weight
        (vnorm (vp4_ordinaryAlg.output N nA ((2:ℝ)^j.1.val, vp4_uniformDegree α (1/32)) OA Ob)^2) (x j) := by
    symm
    refine Fintype.prod_equiv e _ _ ?_
    intro j
    rw [hx,h]
    rfl
  by_cases he : E x
  · rw [if_pos he, if_pos (show P (F x) by simpa only [hPred] using he), hm]
  · rw [if_neg he, if_neg (show ¬ P (F x) by simpa only [hPred] using he)]

set_option maxHeartbeats 1500000 in
theorem vp4_gridEstimator_success (N nA : ℕ) [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (α : ℝ)
    (ha : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    2 / 3 ≤ vp4_gridEstimator.toQueryAlg.outcomeProb N nA α OA Ob (fun o =>
      1 / 4 ≤ vnorm (BeyondKappaQLS.solution A b) / vp4_gridEstimator.est N nA α o ∧
      vnorm (BeyondKappaQLS.solution A b) / vp4_gridEstimator.est N nA α o < 4) := by
  classical
  let n := vnorm (BeyondKappaQLS.solution A b)
  let y (j : ℕ) := vnorm (vp4_ordinaryAlg.output N nA
    ((2:ℝ)^j, vp4_uniformDegree α (1/32)) OA Ob)
  let p (j : Fin (vp4_scales α)) := y j.val ^ 2
  let Good (x : vp4_gridCopies α → Bool) := ∀ j, |vp4_empirical x j-p j| ≤ 1/32
  have hOA := Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.1.1
  have hOb := Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.2.1
  have hp (j : Fin (vp4_scales α)) : 0 ≤ p j ∧ p j ≤ 1 :=
    vp4_grid_oneProb_bounds N nA _ _ OA Ob hOA hOb
  have hpos : 0 < vp4_scales α := by unfold vp4_scales; omega
  have hreps := vp4_grouped_reps (vp4_scales α) hpos (1/32) (by norm_num)
  have hgood := @vp4_grouped_bernoulli (Fin (vp4_scales α)) _ (instDecidableEqFin _) (vp4_reps α) (vp4_reps_pos α) p
    (fun j => (hp j).1) (fun j => (hp j).2) (1/32) (by norm_num) (by simpa only [Fintype.card_fin, vp4_reps] using hreps.2)
  have hmeas := vp4_grid_measure N nA α OA Ob hOA hOb Good
  dsimp only at hmeas
  refine hgood.trans (le_trans ?_ (hmeas.ge.trans ?_))
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀ j, |vp4_empirical x j-p j| ≤ 1/32
    · have hy : Good x := hx
      rw [if_pos hx, if_pos hy] <;> rfl
    · have hy : ¬ Good x := hx
      rw [if_neg hx, if_neg hy]
  ·
    unfold QueryAlg.outcomeProb
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
      have hh : N ≠ 0 ∧ nA ≠ 0 := ⟨NeZero.ne N, NeZero.ne nA⟩
      have hest : vp4_gridEstimator.est N nA α o = vp4_firstHit (vp4_gridDecode α N nA o) := by
        change (if h : N ≠ 0 ∧ nA ≠ 0 then
          letI : NeZero N := ⟨h.1⟩
          letI : NeZero nA := ⟨h.2⟩
          vp4_firstHit (vp4_gridDecode α N nA o) else 1) = _
        rw [dif_pos hh]
      rw [hest]
      obtain ⟨hn,hα⟩ := vp4_near_lower A b OA Ob hi α ha
      refine vp4_firstHit_correct hpos (vp4_gridDecode α N nA o) n hn
        ((vp4_solution_le_alpha A b OA Ob hi α ha).trans (vp4_grid_scales_cover α hα))
        y (fun _ _ => norm_nonneg _) (fun j _ => ?_) ho
      have hb : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      have hu := vp4_uniform_amplitude A b OA Ob hi α ((2:ℝ)^j) (1/32) hb (by norm_num) ha
      calc
        _ ≤ (1/32 : ℝ) * vp4_q ((2:ℝ)^j/n) := hu
        _ = _ := by ring
    · intro o _ _
      exact sq_nonneg _


theorem vp4_grid_cost_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∃ α₀ : ℝ, ∀ (N nA : ℕ) (α : ℝ), α₀ ≤ α →
      (vp4_gridEstimator.toQueryAlg.queriesA N nA α : ℝ) ≤ C*α*Real.log α*Real.log (Real.log α) ∧
      (vp4_gridEstimator.toQueryAlg.queriesB N nA α : ℝ) ≤ C*α*Real.log α*Real.log (Real.log α) := by
  let L := 1 / Real.log 2 + 2
  let B := 512 * (Real.log (6*L)+1) + 1
  let D := 16 * Real.sqrt 2 + 1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 2 ≤ L := by
    dsimp [L]
    linarith [show 0 ≤ (1:ℝ)/Real.log 2 by positivity]
  have hB : 0 < B := by
    have := Real.log_nonneg (show 1 ≤ 6*L by linarith)
    dsimp [B]
    linarith
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2*L*B*D,by positivity,Real.exp (Real.exp 1),?_⟩
  intro N nA α ha
  have ha' : 0 < α := (Real.exp_pos _).trans_le ha
  have he : (1:ℝ) ≤ Real.exp 1 := by simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have haa : 1 ≤ α := by
    exact (show 1 ≤ Real.exp (Real.exp 1) by
      simpa using Real.exp_le_exp.mpr (Real.exp_pos 1).le).trans ha
  have hal : Real.exp 1 ≤ Real.log α := by
    have h := Real.log_le_log (Real.exp_pos _) ha
    rwa [Real.log_exp] at h
  have hla : 1 ≤ Real.log α := he.trans hal
  have hll : 1 ≤ Real.log (Real.log α) := by
    have h := Real.log_le_log (Real.exp_pos _) hal
    rwa [Real.log_exp] at h
  have hM0 : (0:ℝ) < vp4_scales α := by unfold vp4_scales; positivity
  have hM : (vp4_scales α : ℝ) ≤ L * Real.log α := by
    have hz : 0 ≤ Real.log α / Real.log 2 := by positivity
    have ht := (Nat.ceil_lt_add_one hz).le
    unfold vp4_scales
    push_cast
    dsimp [L]
    simp only [div_eq_mul_inv, one_mul] at ht ⊢
    nlinarith
  have hlog : Real.log (6 * vp4_scales α) ≤ Real.log (6*L) + Real.log (Real.log α) := by
    have h := Real.log_le_log (show (0:ℝ) < 6 * vp4_scales α by positivity)
      (show (6:ℝ) * vp4_scales α ≤ (6*L)*Real.log α by nlinarith)
    rwa [Real.log_mul (by positivity : (6*L:ℝ) ≠ 0) (by positivity : Real.log α ≠ 0)] at h
  have hLlog : 0 ≤ Real.log (6*L) := Real.log_nonneg (by linarith)
  have hR : (vp4_reps α : ℝ) ≤ B*Real.log (Real.log α) := by
    change (⌈Real.log (6*vp4_scales α) / (2*(1/32:ℝ)^2)⌉₊ : ℝ) ≤ _
    have hz : 0 ≤ Real.log (6*vp4_scales α) / (2*(1/32:ℝ)^2) := by
      apply div_nonneg (Real.log_nonneg _) (by norm_num)
      have : (1:ℝ) ≤ vp4_scales α := by exact_mod_cast (show 1 ≤ vp4_scales α by unfold vp4_scales; omega)
      linarith
    have hceil := (Nat.ceil_lt_add_one hz).le
    have hmul := mul_nonneg hLlog (sub_nonneg.mpr hll)
    norm_num [div_eq_mul_inv] at hceil
    dsimp [B]
    norm_num [div_eq_mul_inv]
    nlinarith
  have hD' : (vp4_uniformDegree α (1/32) : ℝ) ≤ D*α := by
    change (⌈Real.sqrt 2 * α / (2*(1/32:ℝ))⌉₊ : ℝ) ≤ _
    have hceil := (Nat.ceil_lt_add_one
      (show 0 ≤ Real.sqrt 2 * α / (2*(1/32:ℝ)) by positivity)).le
    dsimp [D]
    norm_num [div_eq_mul_inv] at hceil ⊢
    nlinarith
  have hcount : (((vp4_scales α * vp4_reps α) * (2*vp4_uniformDegree α (1/32)) : ℕ) : ℝ) ≤
      (2*L*B*D)*α*Real.log α*Real.log (Real.log α) := by
    push_cast
    calc
      _ ≤ (L * Real.log α) * (B * Real.log (Real.log α)) * (2*(D*α)) := by
        exact mul_le_mul (mul_le_mul hM hR (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hD' (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨hA,hO⟩ := vp4_gridEstimator_counts N nA α
  rw [hA,hO]
  exact ⟨hcount,hcount⟩


theorem vp4_theorem4_153 :
    ∃ Est : QueryEstimator ℝ, ∃ C : ℝ, 0 < C ∧ ∃ α₀ : ℝ,
      (∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ α : ℝ, vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α →
            2 / 3 ≤ Est.outcomeProb N nA α OA Ob (fun o =>
              1 / 4 ≤ vnorm (BeyondKappaQLS.solution A b) / Est.est N nA α o ∧
              vnorm (BeyondKappaQLS.solution A b) / Est.est N nA α o < 4)) ∧
      ∀ (N nA : ℕ) (α : ℝ), α₀ ≤ α →
        (Est.queriesA N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α) ∧
        (Est.queriesB N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α) := by
  obtain ⟨C,hC,a0,hcost⟩ := vp4_grid_cost_asymptotic
  exact ⟨vp4_gridEstimator,C,hC,a0,vp4_gridEstimator_success,hcost⟩


end
end T4Estimate

namespace T4CalBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open T4Relative (vp4_bornPMF vp4_born_normalized vp4_born_event vp4_repeated_born_tail vp4_estimation_repetition)

def vp4_bit (b : Bool) : ℝ := if b then 1 else 0
def vp4_weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def vp4_bitamp (p : ℝ) (b : Bool) : ℂ := (Real.sqrt (vp4_weight p b) : ℝ)

theorem vp4_bitamp_mass {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    ‖vp4_bitamp p b‖^2 = vp4_weight p b := by
  have h : 0 ≤ vp4_weight p b := by cases b <;> simp [vp4_weight, h0, sub_nonneg.mpr h1]
  rw [vp4_bitamp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h]

theorem vp4_bitamp_norm {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ b, ‖vp4_bitamp p b‖^2 = 1 := by
  simp_rw [vp4_bitamp_mass h0 h1]
  simp [Fintype.sum_bool, vp4_weight]


def vp4_wEmpirical {r : ℕ} (x : Fin r → Bool) : ℝ :=
  (∑ j, vp4_bit (x j)) / (r:ℝ)

open Classical in
theorem vp4_wBernoulliGood (p δ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 < δ) :
    let r := ⌈Real.log 32/(2*δ^2)⌉₊
    (15:ℝ)/16 ≤ ∑ x : Fin r → Bool,
      if |vp4_wEmpirical x-p| ≤ δ then ∏ j, vp4_weight p (x j) else 0 := by
  classical
  dsimp only
  let r := ⌈Real.log 32/(2*δ^2)⌉₊
  let ψ := vp4_bitamp p
  have hn : ∑ x, ‖ψ x‖^2 = 1 := vp4_bitamp_norm hp hp'
  let ψT : (Fin r → Bool) → ℂ := fun x => ∏ j, ψ (x j)
  have hnT : ∑ x, ‖ψT x‖^2 = 1 := vp4_born_normalized (fun _ : Fin r => Bool) (fun _ => ψ) (fun _ => hn)
  let μ : Measure (Fin r → Bool) := (vp4_bornPMF ψT hnT).toMeasure
  let bad : Set (Fin r → Bool) := {x | δ < |vp4_wEmpirical x - p|}
  have hbudget := vp4_estimation_repetition δ hδ
  have htail := vp4_repeated_born_tail ψ hn (· = true) r hbudget.1 δ hδ.le
  dsimp only at htail
  have hp2 : (∑ k : Bool, @ite ℝ (k = true) (Classical.propDecidable _) (‖ψ k‖^2) 0) = p := by
    simp [ψ, vp4_bitamp_mass hp hp', vp4_weight]
  simp only [hp2] at htail
  have hbad : μ.real bad ≤ 1/16 := by
    rw [show μ.real bad = _ from vp4_born_event ψT hnT bad]
    refine le_trans ?_ (htail.trans hbudget.2)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    have hx : (∑ j, @ite ℝ (x j = true) (Classical.propDecidable _) 1 0)/(r:ℝ) = vp4_wEmpirical x := by
      unfold vp4_wEmpirical
      congr 1 <;> (apply Finset.sum_congr rfl; intro j _; cases h : x j <;> simp [h,vp4_bit])
    by_cases hh : δ < |vp4_wEmpirical x-p|
    · have h₁ : x ∈ bad := hh
      have h₂ : δ < |(∑ j, @ite ℝ (x j = true) (Classical.propDecidable _) 1 0)/(r:ℝ)-p| := by rw [hx]; exact hh
      rw [if_pos h₁, if_pos h₂]
    · have h₁ : x ∉ bad := hh
      have h₂ : ¬ δ < |(∑ j, @ite ℝ (x j = true) (Classical.propDecidable _) 1 0)/(r:ℝ)-p| := by rw [hx]; exact hh
      rw [if_neg h₁, if_neg h₂]
  have hgood : (15:ℝ)/16 ≤ μ.real badᶜ := by
    rw [measureReal_compl (Set.toFinite bad).measurableSet]
    have h1 : μ.real Set.univ = 1 := by simp [measureReal_def]
    linarith
  rw [show μ.real badᶜ = _ from vp4_born_event ψT hnT badᶜ] at hgood
  refine hgood.trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : |vp4_wEmpirical x-p| ≤ δ
  · have hu : x ∈ badᶜ := not_lt_of_ge hx
    rw [if_pos hu, if_pos hx]
    simp only [ψT, Complex.norm_prod, ← Finset.prod_pow, ψ, vp4_bitamp_mass hp hp'] <;> rfl
  · have hu : x ∉ badᶜ := by exact not_not_intro (lt_of_not_ge hx)
    rw [if_neg hu, if_neg hx]

end
end T4CalBound

namespace T4CalBridge
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Sample (vp4_jobs vp4_calWork vp4_calAlg vp4_work vp4_goodPred vp4_ordinaryAlg)
open T4Calibration (vp4_calEncode vp4_calOutcome_flag_event)
open T4CalBound (vp4_wEmpirical vp4_weight vp4_wBernoulliGood)

def vp4_wFlags (N nA m k : ℕ) [NeZero N] [NeZero nA]
    (o : Fin (vp4_calWork N nA m k+1) × Fin nA × Fin N) : vp4_jobs k → Bool :=
  fun j => vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j)

open Classical in
theorem vp4_wCalibratedBorn_mass (N nA m k : ℕ) [NeZero N] [NeZero nA]
    (β δ : ℝ) (hδ : 0 < δ) (hk : k+1 = ⌈Real.log 32/(2*δ^2)⌉₊)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOA : OAᴴ*OA=1) (hOb : Obᴴ*Ob=1)
    (hp : vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2 ≤ 1) :
    let p := vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2
    let W := vp4_calAlg.run N nA (β,m,k) OA Ob
    let good : Finset (Fin (vp4_calWork N nA m k+1) × Fin nA × Fin N) :=
      Finset.univ.filter (fun o => |vp4_wEmpirical (vp4_wFlags N nA m k o)-p| ≤ δ)
    (15:ℝ)/16 ≤ ∑ o ∈ good, Complex.normSq (W o (0,0,0)) := by
  classical
  dsimp only
  simp_rw [Complex.normSq_eq_norm_sq]
  let p := vnorm (vp4_ordinaryAlg.output N nA (β,m) OA Ob)^2
  let E : (vp4_jobs k → Bool) → Prop := fun x => |vp4_wEmpirical x-p| ≤ δ
  change (15:ℝ)/16 ≤ vp4_calAlg.outcomeProb N nA (β,m,k) OA Ob (fun o =>
    E (vp4_wFlags N nA m k o))
  change (15:ℝ)/16 ≤ vp4_calAlg.outcomeProb N nA (β,m,k) OA Ob (fun o =>
    E (fun j => vp4_goodPred (vp4_work m+1) nA N ((vp4_calEncode N nA m k).symm o j)))
  rw [vp4_calOutcome_flag_event N nA β m k OA Ob hOA hOb E]
  have h : (15:ℝ)/16 ≤ ∑ x : Fin (k+1) → Bool,
      if |vp4_wEmpirical x-p| ≤ δ then ∏ j, vp4_weight p (x j) else 0 := by
    rw [hk]
    exact vp4_wBernoulliGood p δ (sq_nonneg _) hp hδ
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : |vp4_wEmpirical x-p| ≤ δ
  · have hE : E x := hx
    rw [if_pos hx, if_pos hE]
    rfl
  · have hE : ¬ E x := hx
    rw [if_neg hx, if_neg hE]

end
end T4CalBridge

namespace T4WideParams
noncomputable section

theorem vp4_ratio_signal_lower (μ t a η : ℝ)
    (hμ : 1 ≤ μ) (ht0 : 1/μ ≤ t) (ht1 : t ≤ μ) (hη : 0 ≤ η) (hc : η ≤ 1/32)
    (herr : |a-t/(1+t^2)| ≤ η*(t/(1+t^2))) :
    1/(3*μ) ≤ a := by
  have hμp : 0 < μ := by linarith
  have ht : 0 < t := (by positivity : 0 < 1/μ).trans_le ht0
  have hinv : 1/t ≤ μ := by
    apply (div_le_iff₀ ht).2
    have hh := (div_le_iff₀ hμp).mp ht0
    simpa [mul_comm] using hh
  have hsum : t+1/t ≤ 2*μ := by linarith
  have hq : t/(1+t^2) = 1/(t+1/t) := by
    field_simp [ht.ne'] <;> ring
  have hl : 1/(2*μ) ≤ t/(1+t^2) := by
    rw [hq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsum
  have hpos : 0 ≤ t/(1+t^2) := by positivity
  have hε := mul_le_mul_of_nonneg_right hc hpos
  have hh := (abs_le.mp herr).1
  have hbase : 1 / (3*μ) ≤ (31/32)*(1/(2*μ)) := by
    field_simp [hμp.ne'] <;> norm_num
  calc
    _ ≤ _ := hbase
    _ ≤ (31/32)*(t/(1+t^2)) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ ≤ a := by linarith

theorem vp4_original_calibration_transfer (μ a e θ : ℝ)
    (hμ : 1 ≤ μ) (hlo : 1/(3*μ) ≤ a) (ha : a ≤ 1)
    (hsin : Real.sin θ = a/16) (hθ : a/16 ≤ θ)
    (he : |e-a^2| ≤ 1/(288*μ^2)) :
    0 < (1:ℝ)/(64*μ) ∧ 1/(64*μ) ≤ (9:ℝ)/10*θ ∧
      |e/256 - Real.sin θ^2| ≤ Real.sin θ^2/32 := by
  have hμp : 0 < μ := by linarith
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ 1/(3*μ)).trans hlo
  refine ⟨by positivity,?_,?_⟩
  · have h : 1/(64*μ) ≤ (9/10:ℝ)*((1/(3*μ))/16) := by
      field_simp [hμp.ne'] <;> norm_num
    exact h.trans (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hlo (by norm_num)).trans hθ)
      (by norm_num))
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(3*μ)) hlo 2
    have hbase : 1/(288*μ^2) = (1/(3*μ))^2/32 := by
      field_simp [hμp.ne'] <;> ring
    have hb := he.trans (hbase.le.trans (div_le_div_of_nonneg_right hsq (by norm_num)))
    rw [hsin, show (a/16)^2 = a^2/256 by ring, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 256)]
    exact (div_le_div_of_nonneg_right hb (by norm_num)).trans_eq (by ring)

end
end T4WideParams

namespace T4Direction
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Sample (vp4_degree vp4_ordinaryAlg vp4_ordinarySteps vp4_solution_norm_pos vp4_normalized_scale vp4_ordinary_relative vp4_vnorm_real_smul vp4_vnorm_reverse vp4_normalize_err vp4_normalize_pos_scale vp4_eval_unitary vp4_basis_mass_sum vp4_bad_flag_mass)
open T4WideParams (vp4_ratio_signal_lower)

theorem vp4_wideDirection {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (β α η μ : ℝ) (hμ : 1 ≤ μ)
    (hη : 0 < η) (hη₁ : η ≤ 1/32)
    (ht : IsNormApprox μ β (BeyondKappaQLS.solution A b))
    (hα : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    let y := vp4_ordinaryAlg.output N nA (β,vp4_degree α β η) OA Ob
    1/(3*μ) ≤ vnorm y ∧ vnorm y ≤ 1 ∧
      vnorm (normalize y-normalize (BeyondKappaQLS.solution A b)) ≤ 2*η := by
  let x := BeyondKappaQLS.solution A b
  let n := vnorm x
  let s := β/(n^2+β^2)
  let y := vp4_ordinaryAlg.output N nA (β,vp4_degree α β η) OA Ob
  let z := (s:ℂ) • x
  let a := vnorm y
  let t := β / n
  have hμp : 0 < μ := by linarith
  have hn : 0 < n := vp4_solution_norm_pos A b OA Ob hi
  have ht₀ : 1/μ ≤ t := ht.1
  have ht₁ : t ≤ μ := ht.2
  have hβ : 0 < β := by
    apply (div_pos_iff_of_pos_right hn).mp
    exact (by positivity : 0 < 1/μ).trans_le ht₀
  have hs : 0 < s := by dsimp [s]; positivity
  have hnormz : vnorm z = n*s := by
    change vnorm ((s:ℂ) • x) = n*s
    rw [vp4_vnorm_real_smul, abs_of_pos hs, mul_comm]
  have hz : 0 < vnorm z := by rw [hnormz]; exact mul_pos hn hs
  have hal := mul_le_mul_of_nonneg_left hα hn.le
  have hal' : vnorm ((A⁻¹)ᴴ *ᵥ x) ≤ n*α :=
    (vp4_normalized_scale (A⁻¹)ᴴ x hn).le.trans hal
  have he0 : vnorm (y-z) ≤ (η*n)*s := vp4_ordinary_relative A b OA Ob hi β α η hβ hη hal'
  have he : vnorm (y-z) ≤ η * vnorm z := by rw [hnormz, ← mul_assoc]; exact he0
  have hq : vnorm z = t/(1+t^2) := by
    rw [hnormz]
    dsimp [t,s]
    have hd : n^2 + β^2 ≠ 0 := by positivity
    have he : 1 + (β / n)^2 ≠ 0 := by positivity
    field_simp [hn.ne', hd, he] <;> ring
  have ha : |a-t/(1+t^2)| ≤ η*(t/(1+t^2)) := by
    rw [← hq]
    exact (vp4_vnorm_reverse y z).trans he
  have hlow := vp4_ratio_signal_lower μ t a η hμ ht₀ ht₁ hη.le hη₁ ha
  have hy : 0 < vnorm y := (by positivity : 0 < 1/(3*μ)).trans_le hlow
  let ss := vp4_ordinarySteps N nA (β,vp4_degree α β η)
  let V := evalSteps ss OA Ob
  have hV := Matrix.mem_unitaryGroup_iff'.mp
    (vp4_eval_unitary OA Ob (Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.1.1)
      (Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.2.1) ss
      (vp4_ordinaryAlg.gate_unitary N nA (β,vp4_degree α β η)))
  have ht := vp4_basis_mass_sum V hV (0,0,0)
  have hb := vp4_bad_flag_mass (fun i => V i (0,0,0)) ht
  have hsq : a^2 ≤ 1 := by
    change vnorm (fun i => V (0,0,i) (0,0,0))^2 ≤ 1
    rw [← sub_nonneg, ← hb]
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  refine ⟨hlow,by nlinarith only [hsq,sq_nonneg (a-1)],?_⟩
  have h := vp4_normalize_err y z η hy hz he
  rw [show normalize z = normalize x from vp4_normalize_pos_scale s hs x hn] at h
  exact h

end
end T4Direction

namespace T4WideAlg
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Sample (vp4_degree vp4_work vp4_calWork vp4_calSteps vp4_calAlg vp4_calAlg_counts vp4_ordinaryAlg vp4_ordinarySteps vp4_ordinary_counts vp4_gateOK vp4_signGate vp4_signGate_unitary vp4_goodPred vp4_reindex_step vp4_reindex_counts vp4_reindex_legal vp4_eval_reindex)
open T4Refocus (vp4_wFull vp4_wFull_legal vp4_wFull_counts)
open T4Dilution (vp4_dilutedSteps vp4_dilutedSteps_counts vp4_dilutedSteps_legal)
open T4CalBridge (vp4_wFlags)
open T4CalBound (vp4_wEmpirical)
open T4OldGrover (vp4_capGrover)

abbrev VP4Params := ℝ × ℝ × ℝ × ℝ
def vp4_wm (p : VP4Params) := vp4_degree p.1 p.2.1 (min (1/32) p.2.2.1)
def vp4_wδ (p : VP4Params) : ℝ := 1/(288*p.2.2.2^2)
def vp4_wρ (p : VP4Params) : ℝ := 1/(64*p.2.2.2)
def vp4_wk (p : VP4Params) : ℕ := ⌈Real.log 32/(2*(vp4_wδ p)^2)⌉₊ - 1
def vp4_wcap (p : VP4Params) : ℕ := ⌊Real.pi/(4*vp4_wρ p)⌋₊
abbrev vp4_wCal (N nA : ℕ) (p : VP4Params) :=
  Fin (vp4_calWork N nA (vp4_wm p) (vp4_wk p)+1) × Fin nA × Fin N
abbrev vp4_wMain (p : VP4Params) := Bool × Fin (vp4_work (vp4_wm p)+1)
abbrev vp4_wIndex (N nA : ℕ) (p : VP4Params) := vp4_wCal N nA p × vp4_wMain p
def vp4_wWidth (N nA : ℕ) (p : VP4Params) : ℕ := Fintype.card (vp4_wIndex N nA p)-1

def vp4_wZero (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    vp4_wIndex N nA p := ((0,0,0),(false,0))

def vp4_wEquiv (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    vp4_wIndex N nA p ≃ Fin (vp4_wWidth N nA p+1) := by
  classical
  have hpos : 0 < Fintype.card (vp4_wIndex N nA p) :=
    Fintype.card_pos_iff.mpr ⟨vp4_wZero N nA p⟩
  have he : Fintype.card (vp4_wIndex N nA p) = vp4_wWidth N nA p+1 := by
    unfold vp4_wWidth
    omega
  let e := (Fintype.equivFin (vp4_wIndex N nA p)).trans (finCongr he)
  exact e.trans (Equiv.swap (e (vp4_wZero N nA p)) 0)

theorem vp4_wEquiv_zero (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    vp4_wEquiv N nA p (vp4_wZero N nA p) = 0 := by simp [vp4_wEquiv]

def vp4_wd : ℝ := 1/16
def vp4_we : ℝ := Real.sqrt (1-vp4_wd^2)

theorem vp4_wd_we : (vp4_wd:ℂ)^2+(vp4_we:ℂ)^2=1 := by
  have h : vp4_wd^2+vp4_we^2=1 := by
    rw [vp4_we, Real.sq_sqrt (by norm_num [vp4_wd])]
    ring
  exact_mod_cast h

def vp4_wGood (N nA : ℕ) (p : VP4Params) (o : vp4_wMain p × Fin nA × Fin N) : Bool :=
  !o.1.1 && vp4_goodPred (vp4_work (vp4_wm p)+1) nA N (o.1.2,o.2)

def vp4_wStart (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    vp4_wMain p × Fin nA × Fin N := ((false,0),0,0)

def vp4_wChoose (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA]
    (o : vp4_wCal N nA p) : ℕ :=
  vp4_capGrover (vp4_wρ p) (Real.sqrt
    (vp4_wEmpirical (vp4_wFlags N nA (vp4_wm p) (vp4_wk p) o)/256))

def vp4_wRaw (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    List (QStep (vp4_wIndex N nA p) (Fin nA) (Fin N)) :=
  vp4_wFull (vp4_calSteps N nA (p.2.1,vp4_wm p,vp4_wk p))
    (vp4_dilutedSteps (vp4_ordinarySteps N nA (p.2.1,vp4_wm p)) vp4_wd vp4_we)
    (vp4_signGate (fun i => !(decide (i=vp4_wStart N nA p))))
    (vp4_signGate (vp4_wGood N nA p)) (vp4_wChoose N nA p) (vp4_wcap p)

theorem vp4_wRaw_legal (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    ∀ s ∈ vp4_wRaw N nA p, vp4_gateOK s := by
  unfold vp4_wRaw
  apply vp4_wFull_legal
  · exact vp4_calAlg.gate_unitary N nA (p.2.1,vp4_wm p,vp4_wk p)
  · apply vp4_dilutedSteps_legal
    · exact vp4_ordinaryAlg.gate_unitary N nA (p.2.1,vp4_wm p)
    · exact vp4_wd_we
  · exact vp4_signGate_unitary _
  · exact vp4_signGate_unitary _

def vp4_wCost (p : VP4Params) : ℕ :=
  2*((vp4_wk p+1)*(2*vp4_wm p))+(2*vp4_wcap p+1)*(2*vp4_wm p)

theorem vp4_wRaw_counts (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA] :
    (vp4_wRaw N nA p).countP QStep.isCallA = vp4_wCost p ∧
    (vp4_wRaw N nA p).countP QStep.isCallB = vp4_wCost p := by
  have hc := vp4_calAlg_counts N nA (p.2.1,vp4_wm p,vp4_wk p)
  change (vp4_calSteps N nA (p.2.1,vp4_wm p,vp4_wk p)).countP QStep.isCallA = _ ∧
    (vp4_calSteps N nA (p.2.1,vp4_wm p,vp4_wk p)).countP QStep.isCallB = _ at hc
  have hb := vp4_ordinary_counts N nA p.2.1 (vp4_wm p)
  change (vp4_ordinarySteps N nA (p.2.1,vp4_wm p)).countP QStep.isCallA = _ ∧
    (vp4_ordinarySteps N nA (p.2.1,vp4_wm p)).countP QStep.isCallB = _ at hb
  have hd := vp4_dilutedSteps_counts (vp4_ordinarySteps N nA (p.2.1,vp4_wm p)) vp4_wd vp4_we
  simpa only [vp4_wRaw,vp4_wCost,hc.1,hc.2,hd.1,hd.2,hb.1,hb.2] using
    (vp4_wFull_counts (vp4_calSteps N nA (p.2.1,vp4_wm p,vp4_wk p))
      (vp4_dilutedSteps (vp4_ordinarySteps N nA (p.2.1,vp4_wm p)) vp4_wd vp4_we)
      (vp4_signGate (fun i => !(decide (i=vp4_wStart N nA p))))
      (vp4_signGate (vp4_wGood N nA p)) (vp4_wChoose N nA p) (vp4_wcap p))

def vp4_wSteps (N nA : ℕ) (p : VP4Params) :
    List (QStep (Fin (vp4_wWidth N nA p+1)) (Fin nA) (Fin N)) :=
  if h : N ≠ 0 ∧ nA ≠ 0 then
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    (vp4_wRaw N nA p).map (vp4_reindex_step (vp4_wEquiv N nA p))
  else List.replicate (vp4_wCost p) (.callA false ∅) ++ List.replicate (vp4_wCost p) (.callB false ∅)

def vp4_wideAlg : QueryAlg VP4Params where
  work := vp4_wWidth
  steps := vp4_wSteps
  gate_unitary := by
    intro N nA p s hs V hV
    unfold vp4_wSteps at hs
    split at hs
    · rename_i h
      letI : NeZero N := ⟨h.1⟩
      letI : NeZero nA := ⟨h.2⟩
      exact vp4_reindex_legal _ _ (vp4_wRaw_legal N nA p) s hs V hV
    · simp only [List.mem_append, List.mem_replicate] at hs
      rcases hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hV

theorem vp4_wideAlg_counts (N nA : ℕ) (p : VP4Params) :
    vp4_wideAlg.queriesA N nA p = vp4_wCost p ∧ vp4_wideAlg.queriesB N nA p = vp4_wCost p := by
  change (vp4_wSteps N nA p).countP QStep.isCallA = _ ∧ (vp4_wSteps N nA p).countP QStep.isCallB = _
  unfold vp4_wSteps
  split
  · rename_i h
    letI : NeZero N := ⟨h.1⟩
    letI : NeZero nA := ⟨h.2⟩
    obtain ⟨hcA,hcB⟩ := vp4_reindex_counts (vp4_wEquiv N nA p) (vp4_wRaw N nA p)
    exact ⟨hcA.trans (vp4_wRaw_counts N nA p).1,hcB.trans (vp4_wRaw_counts N nA p).2⟩
  · simp [List.countP_append,List.countP_replicate,QStep.isCallA,QStep.isCallB]

theorem vp4_wideAlg_output (N nA : ℕ) (p : VP4Params) [NeZero N] [NeZero nA]
    (OA : Matrix (Fin nA×Fin N) (Fin nA×Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    vp4_wideAlg.output N nA p OA Ob i =
      evalSteps (vp4_wRaw N nA p) OA Ob (vp4_wZero N nA p,0,i) (vp4_wZero N nA p,0,0) := by
  change evalSteps (vp4_wSteps N nA p) OA Ob (0,0,i) (0,0,0) = _
  have h : N ≠ 0 ∧ nA ≠ 0 := ⟨NeZero.ne N,NeZero.ne nA⟩
  rw [vp4_wSteps,dif_pos h,vp4_eval_reindex]
  have hz : (vp4_wEquiv N nA p).symm 0 = vp4_wZero N nA p :=
    (Equiv.symm_apply_eq _).2 (vp4_wEquiv_zero N nA p).symm
  change evalSteps (vp4_wRaw N nA p) OA Ob ((vp4_wEquiv N nA p).symm 0,0,i)
    ((vp4_wEquiv N nA p).symm 0,0,0) = _
  rw [hz]

end
end T4WideAlg

namespace T4WideNorm
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open T4Sample (vp4_boolProj vp4_goodPred vp4_vnorm_real_smul vp4_normalize_pos_scale)

def vp4_dilutedGood (R a I : ℕ) (q : (Bool × Fin R) × Fin a × Fin I) : Bool :=
  !q.1.1 && vp4_goodPred R a I (q.1.2,q.2)

theorem vp4_diluted_good_norm (R a I : ℕ) [NeZero R] [NeZero a]
    (u : (Bool × Fin R) × Fin a × Fin I → ℂ)
    (hu : vp4_boolProj (vp4_dilutedGood R a I) *ᵥ u = u) :
    vnorm (fun i => u ((false,0),0,i)) = vnorm u := by
  have hzero (q : (Bool × Fin R) × Fin a × Fin I)
      (hq : vp4_dilutedGood R a I q = false) : u q = 0 := by
    have h := congrFun hu q
    rw [vp4_boolProj, Matrix.mulVec_diagonal] at h
    simpa [hq] using h.symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [vnorm, EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hf (r : Fin R) (q : Fin a × Fin I) : u ((true,r),q) = 0 :=
    hzero _ (by simp [vp4_dilutedGood])
  simp only [hf, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, zero_add]
  have hr (r : Fin R) (q : Fin a × Fin I) (h : r ≠ 0) : u ((false,r),q) = 0 := by
    apply hzero
    have hv : r.val ≠ 0 := by intro hv; exact h (Fin.ext hv)
    simp [vp4_dilutedGood, vp4_goodPred, hv]
  rw [Finset.sum_eq_single (0 : Fin R)]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin a)]
    · intro q _ hq
      apply Finset.sum_eq_zero
      intro i _
      have hv : q.val ≠ 0 := by intro hv; exact hq (Fin.ext hv)
      rw [hzero _ (by simp [vp4_dilutedGood, vp4_goodPred, hv])]
      simp
    · simp
  · intro r _ h
    simp [hr r _ h]
  · simp

theorem vp4_wPositive_preserves (g : ℝ) (hg : 0 < g) (hs : (1:ℝ)/2 < g^2)
    {I : ℕ} (v w : Fin I → ℂ) (hv : vnorm v = 1)
    (ε : ℝ) (herr : vnorm (normalize v-w) ≤ ε) :
    Succeeds ((g:ℂ) • v) w ε := by
  have hv' : 0 < vnorm v := by rw [hv]; norm_num
  constructor
  · rwa [vp4_vnorm_real_smul, abs_of_pos hg, hv, mul_one]
  · rwa [vp4_normalize_pos_scale g hg v hv']

end
end T4WideNorm

namespace T4WideCost
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4WideAlg (vp4_wm vp4_wk vp4_wcap vp4_wCost vp4_wideAlg vp4_wideAlg_counts)
open T4Sample (vp4_degree vp4_near_lower)

theorem vp4_wide_degree_cost (μ β α ε : ℝ)
    (hμ : 1 ≤ μ) (hβ : 1/μ ≤ β) (hα : 1 ≤ α)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    (2 * vp4_degree α β (min (1/32) ε) : ℝ) ≤ (32*(1+μ)+2)*α/ε := by
  let η := min (1/32:ℝ) ε
  have hμp : 0 < μ := by linarith
  have hb : 0 < β := (by positivity : 0 < 1/μ).trans_le hβ
  have hηp : 0 < η := lt_min (by norm_num) hε
  have hη : ε/32 ≤ η := le_min (by linarith) (by linarith)
  have hh : 1 ≤ μ*β := by
    have := (div_le_iff₀ hμp).mp hβ
    linarith
  have hd : Real.sqrt (β^2+1) ≤ (1+μ)*β := by
    have hsq : β^2+1 ≤ ((1+μ)*β)^2 := by
      have hx : 0 ≤ (μ*β)^2-1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ μ*β) (sub_nonneg.mpr hh)]
      nlinarith [mul_nonneg hμp.le (sq_nonneg β)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  let q := Real.sqrt (β^2+1)*α/(2*η*β)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hceil : (vp4_degree α β η:ℝ) ≤ q+1 := (Nat.ceil_lt_add_one hq).le
  have hq' : 2*q ≤ (32*(1+μ))*α/ε := by
    have hf : 2*q = (Real.sqrt (β^2+1)/β)*α/η := by dsimp [q]; field_simp <;> ring
    rw [hf]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hd) (by linarith)) hηp.le).trans
    have hz : (1+μ)*α/η ≤ (1+μ)*α/(ε/32) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hη
    exact hz.trans_eq (by ring)
  have hx : 1 ≤ α/ε := (le_div_iff₀ hε).2 (by linarith)
  change 2 * (vp4_degree α β η:ℝ) ≤ (32*(1+μ)+2)*α/ε
  calc
    _ ≤ 2*q+2 := by linarith
    _ ≤ (32*(1+μ))*α/ε + 2*(α/ε) := by linarith
    _ = _ := by ring

theorem vp4_wide_uniform_cost (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N nA : ℕ) [NeZero N] [NeZero nA]
      (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
      (OA : Matrix (Fin nA×Fin N) (Fin nA×Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
      IsQLSInstance A b OA Ob → ∀ β α ε : ℝ, IsNormApprox μ β (BeyondKappaQLS.solution A b) →
      vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α → 0 < ε → ε < 1 →
      (vp4_wideAlg.queriesA N nA (α,β,ε,μ):ℝ) ≤ C*α/ε ∧
      (vp4_wideAlg.queriesB N nA (α,β,ε,μ):ℝ) ≤ C*α/ε := by
  let k := vp4_wk (0,0,0,μ)
  let cap := vp4_wcap (0,0,0,μ)
  let Q : ℝ := 2*((k:ℝ)+1)+(2*(cap:ℝ)+1)
  refine ⟨Q*(32*(1+μ)+2),by dsimp [Q]; positivity,?_⟩
  intro N nA _ _ A b OA Ob hi β α ε hβ hα hε hε₁
  obtain ⟨hn,ha⟩ := vp4_near_lower A b OA Ob hi α hα
  have hn' : 0 < vnorm (BeyondKappaQLS.solution A b) := by linarith
  have hh : 1/μ ≤ β := by
    have h := (le_div_iff₀ hn').mp hβ.1
    have hh : 1/μ ≤ (1/μ)*vnorm (BeyondKappaQLS.solution A b) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 1/μ)
    exact hh.trans h
  have hd := vp4_wide_degree_cost μ β α ε hμ hh ha hε hε₁
  have hc := vp4_wideAlg_counts N nA (α,β,ε,μ)
  rw [hc.1,hc.2]
  have hr : (vp4_wCost (α,β,ε,μ):ℝ) =
      Q*(2*(vp4_degree α β (min (1/32) ε):ℝ)) := by
    unfold vp4_wCost
    push_cast
    change 2*((↑k+1)*(2*(vp4_degree α β (min (1/32) ε):ℝ)))+
      (2*(↑cap:ℝ)+1)*(2*(vp4_degree α β (min (1/32) ε):ℝ)) = _
    dsimp [Q]
    ring
  rw [hr]
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have h := mul_le_mul_of_nonneg_left hd hQ
  have hf : Q*((32*(1+μ)+2)*α/ε) = (Q*(32*(1+μ)+2))*α/ε := by ring
  rw [hf] at h
  exact ⟨h,h⟩

end
end T4WideCost

namespace T4Projection

open Matrix
set_option autoImplicit false
noncomputable section

theorem vp4_orthogonal_split {I : Type} [Fintype I]
    (P : Matrix I I ℂ) (hP : P.IsHermitian) (hPP : P*P=P)
    (v : I → ℂ) (hv : star v ⬝ᵥ v = 1) :
    let u := P *ᵥ v
    let w := v-u
    P *ᵥ u = u ∧ P *ᵥ w = 0 ∧
      star u ⬝ᵥ w = 0 ∧ star w ⬝ᵥ u = 0 ∧
      star w ⬝ᵥ w = 1 - (star u ⬝ᵥ u) := by
  let u := P *ᵥ v
  let w := v - u
  have hu : P *ᵥ u = u := by
    change P *ᵥ (P *ᵥ v) = _
    rw [mulVec_mulVec, hPP]
  have hw : P *ᵥ w = 0 := by
    change P *ᵥ (v-u) = 0
    rw [mulVec_sub, hu]
    exact sub_self _
  have hstar (x y : I → ℂ) : star (P *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (P *ᵥ y) := by
    rw [star_mulVec, ← dotProduct_mulVec, hP.eq]
  have huw : star u ⬝ᵥ w = 0 := by
    change star (P *ᵥ v) ⬝ᵥ w = _
    rw [hstar, hw, dotProduct_zero]
  have hwu : star w ⬝ᵥ u = 0 := by
    change star w ⬝ᵥ (P *ᵥ v) = _
    rw [← hstar, hw, star_zero, zero_dotProduct]
  have hsum : u+w = v := by dsimp [w]; abel
  have hvw : star v ⬝ᵥ w = star w ⬝ᵥ w := by
    rw [← hsum, star_add, add_dotProduct, huw, zero_add]
  have hvu : star v ⬝ᵥ u = star u ⬝ᵥ u := by
    rw [← hsum, star_add, add_dotProduct, hwu, add_zero]
  refine ⟨hu, hw, huw, hwu, ?_⟩
  rw [← hvw, show w = v-u from rfl, dotProduct_sub, hv, hvu]


/-- The good sector is normalized by a positive real number, so no phase
change is introduced when representing the Grover plane. -/
theorem vp4_normalized_split {I : Type} [Fintype I]
    (P : Matrix I I ℂ) (hP : P.IsHermitian) (hPP : P*P=P)
    (v : I → ℂ) (hv : star v ⬝ᵥ v = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hn : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = (a : ℂ)^2)
    (hab : (a:ℂ)^2+(b:ℂ)^2 = 1) :
    let u := (a:ℂ)⁻¹ • (P *ᵥ v)
    let w := (b:ℂ)⁻¹ • (v-P *ᵥ v)
    P *ᵥ u = u ∧ P *ᵥ w = 0 ∧
      v = (a:ℂ) • u + (b:ℂ) • w ∧
      star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧
      star u ⬝ᵥ w = 0 ∧ star w ⬝ᵥ u = 0 := by
  let U := P *ᵥ v
  let W := v-U
  have hna : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hnb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  obtain ⟨hu, hw, huw, hwu, hww⟩ := vp4_orthogonal_split P hP hPP v hv
  change P *ᵥ U = U at hu
  change P *ᵥ W = 0 at hw
  change star U ⬝ᵥ W = 0 at huw
  change star W ⬝ᵥ U = 0 at hwu
  change star W ⬝ᵥ W = 1 - (star U ⬝ᵥ U) at hww
  change star U ⬝ᵥ U = (a:ℂ)^2 at hn
  have hb2 : star W ⬝ᵥ W = (b:ℂ)^2 := by rw [hww, hn, ← hab]; ring
  have hS (x : I → ℂ) (r : ℝ) :
      star ((r:ℂ)⁻¹ • x) = (r:ℂ)⁻¹ • star x := by
    funext i
    change star ((r:ℂ)⁻¹ * x i) = (r:ℂ)⁻¹ * star (x i)
    simp [star_mul, mul_comm]
  change P *ᵥ ((a:ℂ)⁻¹ • U) = (a:ℂ)⁻¹ • U ∧ P *ᵥ ((b:ℂ)⁻¹ • W) = 0 ∧
    v = (a:ℂ) • ((a:ℂ)⁻¹ • U) + (b:ℂ) • ((b:ℂ)⁻¹ • W) ∧ _
  refine ⟨by rw [mulVec_smul, hu], by rw [mulVec_smul, hw, smul_zero], ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_smul, smul_smul, mul_inv_cancel₀ hna, mul_inv_cancel₀ hnb, one_smul, one_smul]
    dsimp [W]
    abel
  · rw [hS, smul_dotProduct, dotProduct_smul, hn]
    simp only [smul_eq_mul]
    field_simp
  · rw [hS, smul_dotProduct, dotProduct_smul, hb2]
    simp only [smul_eq_mul]
    field_simp
  · rw [hS, smul_dotProduct, dotProduct_smul, huw, smul_zero, smul_zero]
  · rw [hS, smul_dotProduct, dotProduct_smul, hwu, smul_zero, smul_zero]



/-- A fixed, real one-qubit gate introduces the positive dilution amplitude
without any change to the normalized good direction. -/
def vp4_flagRotate (a b : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j then (a:ℂ) else if j then -(b:ℂ) else (b:ℂ)

theorem vp4_flagRotate_unitary (a b : ℝ) (hn : (a:ℂ)^2+(b:ℂ)^2=1) :
    (vp4_flagRotate a b)ᴴ * vp4_flagRotate a b = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [vp4_flagRotate, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;>
    first | simpa [pow_two, add_comm] using hn | ring

theorem vp4_flagRotate_column (a b : ℝ) :
    vp4_flagRotate a b false false = (a:ℂ) ∧ vp4_flagRotate a b true false = (b:ℂ) := by
  simp [vp4_flagRotate]


def vp4_flaggedProjector {I : Type} (P : Matrix I I ℂ) :
    Matrix (Bool × I) (Bool × I) ℂ :=
  Matrix.of fun x y => if x.1 = false ∧ y.1 = false then P x.2 y.2 else 0

theorem vp4_diluted_projection {I : Type} [Fintype I]
    (P : Matrix I I ℂ) (v : I → ℂ) (a b : ℝ) :
    vp4_flaggedProjector P *ᵥ (fun y => vp4_flagRotate a b y.1 false * v y.2) =
      fun x => if x.1 = false then (a:ℂ) * (P *ᵥ v) x.2 else 0 := by
  funext ⟨flag,i⟩
  cases flag <;>
    simp [vp4_flaggedProjector, vp4_flagRotate, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]


theorem vp4_flagged_projector {I : Type} [Fintype I]
    (P : Matrix I I ℂ) (hP : P.IsHermitian) (hPP : P*P=P) :
    (vp4_flaggedProjector P).IsHermitian ∧
      vp4_flaggedProjector P * vp4_flaggedProjector P = vp4_flaggedProjector P := by
  constructor
  · change (vp4_flaggedProjector P)ᴴ = _
    ext ⟨x,i⟩ ⟨y,j⟩
    have hij : star (P j i) = P i j := congrFun (congrFun hP.eq i) j
    cases x <;> cases y <;> simp [vp4_flaggedProjector, hij]
  · ext ⟨x,i⟩ ⟨y,j⟩
    have hij : (∑ k, P i k * P k j) = P i j :=
      congrFun (congrFun hPP i) j
    cases x <;> cases y <;> simp [Matrix.mul_apply, vp4_flaggedProjector,
      Fintype.sum_prod_type, Fintype.sum_bool, hij]


end
end T4Projection

namespace T4WideSuccess
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate InnerProductSpace
open T4WideAlg (vp4_wm vp4_wk vp4_wδ vp4_wρ vp4_wcap vp4_wRaw vp4_wd vp4_we vp4_wideAlg vp4_wideAlg_output vp4_wZero vp4_wGood vp4_wStart vp4_wChoose vp4_wCal vp4_wMain)
open T4Sample (vp4_work vp4_calSteps vp4_calAlg vp4_ordinaryAlg vp4_ordinarySteps vp4_eval_unitary vp4_basis_mass_sum vp4_goodPred vp4_boolProj vp4_boolProj_properties vp4_vnorm_real_smul vp4_normalize_pos_scale)
open T4Dilution (vp4_dilutedSteps vp4_dilutedSteps_eval vp4_dilutedSteps_legal vp4_flagRotate vp4_flagRotate_column)
open T4WideAlg (vp4_wd_we)
open T4FinalGain (vp4_wFull_positive_output)
open T4Direction (vp4_wideDirection)
open T4Projection (vp4_normalized_split)
open T4OldGrover (vp4_diluted_angle vp4_super)
open T4Relative (vp4_estimation_repetition)
open T4CalBound (vp4_wEmpirical)
open T4CalBridge (vp4_wFlags vp4_wCalibratedBorn_mass)
open T4WideNorm (vp4_dilutedGood vp4_diluted_good_norm vp4_wPositive_preserves)
open T4WideParams (vp4_original_calibration_transfer)

theorem vp4_dot_vnorm_sq {H : Type} [Fintype H] (v : H → ℂ) :
    star v ⬝ᵥ v = (vnorm v : ℂ)^2 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
  rfl

set_option maxHeartbeats 4000000 in
theorem vp4_wide_success {N nA : ℕ} [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA×Fin N) (Fin nA×Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hi : IsQLSInstance A b OA Ob) (β α ε μ : ℝ) (hμ : 1 ≤ μ) (hε : 0 < ε)
    (ht : IsNormApprox μ β (BeyondKappaQLS.solution A b))
    (ha : vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α) :
    Succeeds (vp4_wideAlg.output N nA (α,β,ε,μ) OA Ob)
      (normalize (BeyondKappaQLS.solution A b)) (2*ε) := by
  classical
  let p := (α,β,ε,μ)
  let η := min (1/32:ℝ) ε
  let m := vp4_wm p
  let k := vp4_wk p
  let V₀ := vp4_ordinarySteps N nA (β,m)
  let B := vp4_dilutedSteps V₀ vp4_wd vp4_we
  let E := vp4_calSteps N nA (β,m,k)
  let W := evalSteps E OA Ob
  let V := evalSteps B OA Ob
  let Y := vp4_wMain p × Fin nA × Fin N
  let z : vp4_wCal N nA p := (0,0,0)
  let q : Y := vp4_wStart N nA p
  let o (i : Fin N) : Y := ((false,0),0,i)
  let ket : Y → ℂ := Pi.single q 1
  let v : Y → ℂ := V *ᵥ ket
  let P : Matrix Y Y ℂ := vp4_boolProj (vp4_wGood N nA p)
  let y := vp4_ordinaryAlg.output N nA (β,m) OA Ob
  let a := vnorm y
  have hμ' : 0 < μ := by linarith
  have hη : 0 < η := lt_min (by norm_num) hε
  obtain ⟨hal, hau, he⟩ := vp4_wideDirection A b OA Ob hi β α η μ hμ hη (min_le_left _ _) ht ha
  change 1/(3*μ) ≤ a at hal
  change a ≤ 1 at hau
  have ha0 : 0 < a := (by positivity : 0 < 1/(3*μ)).trans_le hal
  have hOA := Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.1.1
  have hOb := Matrix.mem_unitaryGroup_iff'.mp hi.2.2.2.2.1
  have hvU : V ∈ unitaryGroup Y ℂ :=
    vp4_eval_unitary OA Ob hOA hOb B
      (vp4_dilutedSteps_legal V₀ (vp4_ordinaryAlg.gate_unitary N nA (β,m)) _ _ vp4_wd_we)
  have hV := Matrix.mem_unitaryGroup_iff.mp hvU
  have hV' := Matrix.mem_unitaryGroup_iff'.mp hvU
  have hW := Matrix.mem_unitaryGroup_iff'.mp
    (vp4_eval_unitary OA Ob hOA hOb E (vp4_calAlg.gate_unitary N nA (β,m,k)))
  have hv : star v ⬝ᵥ v = 1 := by
    have hh := congrFun (congrFun hV' q) q
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hh
    try simp only [Matrix.conjTranspose_apply] at hh
    have hcol : v = fun i => V i q := by funext i; exact congrFun (Matrix.mulVec_single_one V q) i
    rw [hcol]
    exact hh
  obtain ⟨hPH,hPP⟩ := vp4_boolProj_properties (vp4_wGood N nA p)
  have hgood (i : Fin N) : vp4_wGood N nA p (o i) = true := by
    simp [vp4_wGood, o, vp4_goodPred]
  have hproj (i : Fin N) : (P *ᵥ v) (o i) = v (o i) := by
    change (Matrix.diagonal (fun i => if vp4_wGood N nA p i then (1:ℂ) else 0) *ᵥ v) (o i) = _
    rw [Matrix.mulVec_diagonal, if_pos (hgood i), one_mul]
  have hrow (i : Fin N) : v (o i) = (vp4_wd:ℂ)*y i := by
    change (V *ᵥ Pi.single q 1) (o i) = _
    rw [Matrix.mulVec_single_one]
    change evalSteps B OA Ob (o i) q = _
    rw [show B = vp4_dilutedSteps V₀ vp4_wd vp4_we from rfl, vp4_dilutedSteps_eval]
    change vp4_flagRotate vp4_wd vp4_we false false * y i = _
    rw [(vp4_flagRotate_column vp4_wd vp4_we).1]
  have hPV : vnorm (P *ᵥ v) = a/16 := by
    have hPPv : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [Matrix.mulVec_mulVec,hPP]
    have hn := vp4_diluted_good_norm (vp4_work m+1) nA N (P *ᵥ v) hPPv
    rw [← hn, show (fun i => (P *ᵥ v) (o i)) = (vp4_wd:ℂ) • y by
      funext i
      rw [hproj,hrow]
      rfl, vp4_vnorm_real_smul]
    norm_num [vp4_wd,a,div_eq_mul_inv,mul_comm]
  let θ := Real.arcsin (a/16)
  obtain ⟨_,hθ,hs,hsin⟩ := vp4_diluted_angle a (1/(3*μ)) (by positivity) hal hau
  have hθlow : a/16 ≤ θ := by rw [← hsin]; exact Real.sin_le (by positivity : 0 ≤ θ)
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hco : (Real.sin θ : ℂ)^2+(Real.cos θ:ℂ)^2=1 := by exact_mod_cast (Real.sin_sq_add_cos_sq θ)
  have hnorm : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = (Real.sin θ:ℂ)^2 := by
    rw [vp4_dot_vnorm_sq, hPV, hsin]
  let u : Y → ℂ := (Real.sin θ:ℂ)⁻¹ • (P *ᵥ v)
  let w : Y → ℂ := (Real.cos θ:ℂ)⁻¹ • (v-P *ᵥ v)
  obtain ⟨hu,hw,hprep,huu,hww,huw,hwu⟩ := vp4_normalized_split P hPH hPP v hv
    (Real.sin θ) (Real.cos θ) (by rw [hsin]; positivity) hcos hnorm hco
  let δ := vp4_wδ p
  let ρ := vp4_wρ p
  have hδ : 0 < δ := by dsimp [δ,vp4_wδ,p]; positivity
  have hk : k+1 = ⌈Real.log 32/(2*δ^2)⌉₊ := by
    have hr := (vp4_estimation_repetition δ hδ).1
    change (⌈Real.log 32/(2*δ^2)⌉₊ : ℕ)-1+1 = _
    omega
  let good : Finset (vp4_wCal N nA p) := Finset.univ.filter (fun o =>
    |vp4_wEmpirical (vp4_wFlags N nA m k o)-a^2| ≤ δ)
  let pHat (o : vp4_wCal N nA p) :=
    vp4_wEmpirical (vp4_wFlags N nA m k o)/256
  have hmass : (15:ℝ)/16 ≤ ∑ o ∈ good, Complex.normSq (W o z) :=
    vp4_wCalibratedBorn_mass N nA m k β δ hδ hk OA Ob hOA hOb
      (by simpa using (pow_le_pow_left₀ ha0.le hau 2))
  have htrans := vp4_original_calibration_transfer μ a (a^2) θ hμ hal hau hsin hθlow (by
    rw [sub_self,abs_zero]
    exact hδ.le)
  have hgoodEst (j : vp4_wCal N nA p) (hj : j ∈ good) :
      |pHat j-Real.sin θ^2| ≤ Real.sin θ^2/32 :=
    (vp4_original_calibration_transfer μ a (vp4_wEmpirical (vp4_wFlags N nA m k j))
      θ hμ hal hau hsin hθlow (Finset.mem_filter.mp hj).2).2.2
  obtain ⟨g,hg,hgsq,hgout⟩ := vp4_wFull_positive_output E B (vp4_wGood N nA p) z q u w OA Ob
    hW hV ρ θ htrans.1 hθ hs htrans.2.1 hprep hu hw huu hww huw hwu good pHat hgoodEst hmass
  let y' : Fin N → ℂ := fun i => u (o i)
  have hout : vp4_wideAlg.output N nA p OA Ob = (g:ℂ) • y' := by
    funext i
    rw [vp4_wideAlg_output]
    exact hgout (o i) (hgood i)
  have hscale : y' = ((a⁻¹:ℝ):ℂ) • y := by
    funext i
    change ((Real.sin θ:ℂ)⁻¹)* (P *ᵥ v) (o i) = ((a⁻¹:ℝ):ℂ)*y i
    rw [hproj,hrow,hsin,Complex.ofReal_div,Complex.ofReal_inv]
    have hane : (a:ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    norm_num [vp4_wd]
    field_simp [hane]
  have hy' : vnorm y' = 1 := by
    rw [hscale, vp4_vnorm_real_smul, abs_of_pos (inv_pos.mpr ha0)]
    exact inv_mul_cancel₀ ha0.ne'
  have herr : vnorm (normalize y' - normalize (BeyondKappaQLS.solution A b)) ≤ 2*ε := by
    rw [hscale,vp4_normalize_pos_scale _ (inv_pos.mpr ha0) _ ha0]
    exact he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  rw [show vp4_wideAlg.output N nA (α,β,ε,μ) OA Ob = (g:ℂ) • y' from hout]
  exact vp4_wPositive_preserves g (by linarith) hgsq y' _ hy' _ herr

end
end T4WideSuccess

namespace T4Root
set_option autoImplicit false
noncomputable section
open Matrix BeyondKappaQLS
open scoped ComplexConjugate
open T4Sample (vp4_nearBranch vp4_nearBranch_151 vp4_nearBranch_leading)
open T4WideAlg (vp4_wideAlg)
open T4WideSuccess (vp4_wide_success)
open T4WideCost (vp4_wide_uniform_cost)
open T4Estimate (vp4_theorem4_153)

abbrev Params := ℝ × ℝ × ℝ × ℝ

def vp4_bind (U : QueryAlg Params) (p : Params) : QueryAlg Unit where
  work := fun N nA _ => U.work N nA p
  steps := fun N nA _ => U.steps N nA p
  gate_unitary := fun N nA _ => U.gate_unitary N nA p

def vp4_selected (p : Params) : QueryAlg Unit :=
  if p.2.2.2 ≤ 5/4 then vp4_bind vp4_nearBranch p else vp4_bind vp4_wideAlg p

def vp4_fullSolver : QueryAlg Params where
  work := fun N nA p => (vp4_selected p).work N nA ()
  steps := fun N nA p => (vp4_selected p).steps N nA ()
  gate_unitary := fun N nA p => (vp4_selected p).gate_unitary N nA ()

theorem vp4_fullSolver_counts_near (N nA : ℕ) (p : Params) (h : p.2.2.2 ≤ 5/4) :
    vp4_fullSolver.queriesA N nA p = vp4_nearBranch.queriesA N nA p ∧
    vp4_fullSolver.queriesB N nA p = vp4_nearBranch.queriesB N nA p := by
  change (vp4_selected p).queriesA N nA () = vp4_nearBranch.queriesA N nA p ∧
    (vp4_selected p).queriesB N nA () = vp4_nearBranch.queriesB N nA p
  rw [vp4_selected,if_pos h]
  exact ⟨rfl,rfl⟩

theorem vp4_fullSolver_counts_wide (N nA : ℕ) (p : Params) (h : ¬ p.2.2.2 ≤ 5/4) :
    vp4_fullSolver.queriesA N nA p = vp4_wideAlg.queriesA N nA p ∧
    vp4_fullSolver.queriesB N nA p = vp4_wideAlg.queriesB N nA p := by
  change (vp4_selected p).queriesA N nA () = vp4_wideAlg.queriesA N nA p ∧
    (vp4_selected p).queriesB N nA () = vp4_wideAlg.queriesB N nA p
  rw [vp4_selected,if_neg h]
  exact ⟨rfl,rfl⟩

theorem vp4_fullSolver_out_near (N nA : ℕ) [NeZero N] [NeZero nA] (p : Params)
    (h : p.2.2.2 ≤ 5/4)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ) :
    vp4_fullSolver.output N nA p OA Ob = vp4_nearBranch.output N nA p OA Ob := by
  change (vp4_selected p).output N nA () OA Ob = vp4_nearBranch.output N nA p OA Ob
  rw [vp4_selected,if_pos h]
  rfl

theorem vp4_fullSolver_out_wide (N nA : ℕ) [NeZero N] [NeZero nA] (p : Params)
    (h : ¬ p.2.2.2 ≤ 5/4)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ) :
    vp4_fullSolver.output N nA p OA Ob = vp4_wideAlg.output N nA p OA Ob := by
  change (vp4_selected p).output N nA () OA Ob = vp4_wideAlg.output N nA p OA Ob
  rw [vp4_selected,if_neg h]
  rfl

theorem local_theorem_4 :
    ∃ c : ℝ, 0 < c ∧
    (∃ U : QueryAlg (ℝ × ℝ × ℝ × ℝ),
      -- (151)
      (∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ, 0 < C ∧
        ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ αx α ε : ℝ, IsNormApprox μ αx (solution A b) →
          vnorm ((A⁻¹)ᴴ *ᵥ normalize (solution A b)) ≤ α → 0 < ε → ε < 1 →
            Succeeds (U.output N nA (α, αx, ε, μ) OA Ob) (normalize (solution A b)) (c * ε) ∧
            (U.queriesA N nA (α, αx, ε, μ) : ℝ) ≤ C * α / ε ∧
            (U.queriesB N nA (α, αx, ε, μ) : ℝ) ≤ C * α / ε) ∧
      -- (152)
      (∀ δ : ℝ, 0 < δ → ∃ μ₀ : ℝ, 1 < μ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ X₀ A₀ : ℝ,
        ∀ μ αx α ε : ℝ, 1 ≤ μ → μ < μ₀ → 0 < ε → ε < ε₀ → X₀ ≤ αx → A₀ ≤ α →
        ∀ N nA : ℕ,
          |(U.queriesA N nA (α, αx, ε, μ) : ℝ) * ε / α - 3| ≤ δ ∧
          |(U.queriesB N nA (α, αx, ε, μ) : ℝ) * ε / α - 3| ≤ δ)) ∧
    -- (153)
    (∃ Est : QueryEstimator ℝ, ∃ C : ℝ, 0 < C ∧ ∃ α₀ : ℝ,
      (∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ α : ℝ, vnorm ((A⁻¹)ᴴ *ᵥ normalize (solution A b)) ≤ α →
            2 / 3 ≤ Est.outcomeProb N nA α OA Ob (fun o =>
              1 / 4 ≤ vnorm (solution A b) / Est.est N nA α o ∧
              vnorm (solution A b) / Est.est N nA α o < 4)) ∧
      ∀ (N nA : ℕ) (α : ℝ), α₀ ≤ α →
        (Est.queriesA N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α) ∧
        (Est.queriesB N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α)) := by
  refine ⟨2,by norm_num,⟨vp4_fullSolver,?_,?_⟩,vp4_theorem4_153⟩
  · intro μ hμ
    by_cases hnear : μ ≤ 5/4
    · refine ⟨224,by norm_num,?_⟩
      intro N nA _ _ A b OA Ob hi β α ε ht ha hε hε₁
      obtain ⟨hA,hB⟩ := vp4_fullSolver_counts_near N nA (α,β,ε,μ) hnear
      rw [vp4_fullSolver_out_near N nA (α,β,ε,μ) hnear OA Ob,hA,hB]
      exact vp4_nearBranch_151 A b OA Ob hi α β ε μ hμ hnear hε hε₁ ht ha
    · obtain ⟨C,hC,hc⟩ := vp4_wide_uniform_cost μ hμ
      refine ⟨C,hC,?_⟩
      intro N nA _ _ A b OA Ob hi β α ε ht ha hε hε₁
      obtain ⟨hA,hB⟩ := vp4_fullSolver_counts_wide N nA (α,β,ε,μ) hnear
      rw [vp4_fullSolver_out_wide N nA (α,β,ε,μ) hnear OA Ob,hA,hB]
      exact ⟨vp4_wide_success A b OA Ob hi β α ε μ hμ hε ht ha,
        hc N nA A b OA Ob hi β α ε ht ha hε hε₁⟩
  · intro δ hδ
    obtain ⟨X₀,A₀,h⟩ := vp4_nearBranch_leading δ hδ
    refine ⟨5/4,by norm_num,1/32,by norm_num,X₀,A₀,?_⟩
    intro μ β α ε hμ hμ' hε hε' hβ hα N nA
    obtain ⟨hA,hB⟩ := vp4_fullSolver_counts_near N nA (α,β,ε,μ) hμ'.le
    rw [hA,hB]
    exact h β α ε hε hε' hβ hα N nA μ

end
end T4Root

open Matrix BeyondKappaQLS
open scoped ComplexConjugate

theorem solution :
∃ c : ℝ, 0 < c ∧
    (∃ U : QueryAlg (ℝ × ℝ × ℝ × ℝ),
      -- (151)
      (∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ, 0 < C ∧
        ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ αx α ε : ℝ, IsNormApprox μ αx (BeyondKappaQLS.solution A b) →
          vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α → 0 < ε → ε < 1 →
            Succeeds (U.output N nA (α, αx, ε, μ) OA Ob) (normalize (BeyondKappaQLS.solution A b)) (c * ε) ∧
            (U.queriesA N nA (α, αx, ε, μ) : ℝ) ≤ C * α / ε ∧
            (U.queriesB N nA (α, αx, ε, μ) : ℝ) ≤ C * α / ε) ∧
      -- (152)
      (∀ δ : ℝ, 0 < δ → ∃ μ₀ : ℝ, 1 < μ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ X₀ A₀ : ℝ,
        ∀ μ αx α ε : ℝ, 1 ≤ μ → μ < μ₀ → 0 < ε → ε < ε₀ → X₀ ≤ αx → A₀ ≤ α →
        ∀ N nA : ℕ,
          |(U.queriesA N nA (α, αx, ε, μ) : ℝ) * ε / α - 3| ≤ δ ∧
          |(U.queriesB N nA (α, αx, ε, μ) : ℝ) * ε / α - 3| ≤ δ)) ∧
    -- (153)
    (∃ Est : QueryEstimator ℝ, ∃ C : ℝ, 0 < C ∧ ∃ α₀ : ℝ,
      (∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ α : ℝ, vnorm ((A⁻¹)ᴴ *ᵥ normalize (BeyondKappaQLS.solution A b)) ≤ α →
            2 / 3 ≤ Est.outcomeProb N nA α OA Ob (fun o =>
              1 / 4 ≤ vnorm (BeyondKappaQLS.solution A b) / Est.est N nA α o ∧
              vnorm (BeyondKappaQLS.solution A b) / Est.est N nA α o < 4)) ∧
      ∀ (N nA : ℕ) (α : ℝ), α₀ ≤ α →
        (Est.queriesA N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α) ∧
        (Est.queriesB N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α))
  := T4Root.local_theorem_4

#print axioms solution
