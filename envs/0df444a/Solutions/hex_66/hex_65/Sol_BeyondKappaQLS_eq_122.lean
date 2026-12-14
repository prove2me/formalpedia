-- Prove2me | solution 1 for BeyondKappaQLS.eq_122
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T14:10:56.520522+00:00
-- url     : https://prove2.me/submissions/41f4714a-0a4e-47c8-a630-54c26e40f3ba

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
import Definitions.hex_d6.hex_18.Def_BeyondKappaQLS_Augmented
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet
import Definitions.hex_d7.hex_28.Def_BeyondKappaQLS_PhaseCalc

open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator Kronecker

open Matrix BeyondKappaQLS
open scoped Kronecker
set_option maxHeartbeats 1500000

noncomputable section

private def vp_coord {ι J : Type*} [DecidableEq J] (e : ι → J) : Matrix J ι ℂ :=
  Matrix.of fun p i => if p = e i then 1 else 0

private theorem vp_coord_adj_mul {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix J K ℂ) (i : ι) (j : K) : ((vp_coord e)ᴴ * M) i j = M (e i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

private theorem vp_coord_isometry {ι J : Type*} [DecidableEq ι] [Fintype J] [DecidableEq J]
    (e : ι → J) (he : Function.Injective e) : (vp_coord e)ᴴ * vp_coord e = 1 := by
  ext i j
  rw [vp_coord_adj_mul]
  simp [vp_coord, Matrix.one_apply, he.eq_iff]

private theorem vp_augG0_isometry (N nA : ℕ) [NeZero N] [NeZero nA] :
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

private theorem vp_aug_factor {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ) :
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

private theorem vp_augG1_isometry {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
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

private theorem vp_mul_coord {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix K J ℂ) (i : K) (j : ι) : (M * vp_coord e) i j = M i (e j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

private theorem vp_aug_encodes {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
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

private theorem vp_aug_own {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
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

private theorem sum_sin_symm (m : ℕ) (θ : ℝ) :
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

private theorem exp_zpow_re (θ : ℝ) (k : ℤ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re = Real.cos (θ * (k : ℝ)) := by
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ) (θ : ℂ),
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem exp_zpow_im (θ : ℝ) (k : ℤ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).im = Real.sin (θ * (k : ℝ)) := by
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ) (θ : ℂ),
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem sum_cos_weighted (m : ℕ) (θ : ℝ) :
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

private theorem vp_dirichlet_own (m : ℕ) :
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
private theorem vp_reflect_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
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

private theorem vp_half_chord (θ : ℝ) :
    ‖((1:ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ = |Real.sin (θ/2)| := by
  rw [norm_div, norm_sub_rev, mul_comm (θ : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs]
  norm_num

private theorem vp_walk_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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

private theorem vp_mat_units_zpow {h : Type*} [Fintype h] [DecidableEq h]
    (U : (Matrix h h ℂ)ˣ) (k : ℤ) :
    ((U^k : (Matrix h h ℂ)ˣ) : Matrix h h ℂ) = (U : Matrix h h ℂ)^k := by
  cases k with
  | ofNat k =>
    change ((U ^ k : (Matrix h h ℂ)ˣ) : Matrix h h ℂ) = (U : Matrix h h ℂ) ^ k
    exact Units.val_pow_eq_pow_val U k
  | negSucc k =>
    simp only [zpow_negSucc, Matrix.nonsing_inv_eq_ringInverse, ← Units.val_pow_eq_pow_val,
      Ring.inverse_unit]

private theorem vp_cfc_dirichlet_mat {h : Type*} [Fintype h] [DecidableEq h]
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


private theorem vp_proj_of_iso {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (J : Matrix j i ℂ) (hJ : Jᴴ * J = 1) : IsStarProjection (J * Jᴴ) := by
  refine ⟨?_, ?_⟩
  · change (J*Jᴴ)*(J*Jᴴ) = J*Jᴴ
    calc
      _ = J * (Jᴴ * J) * Jᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one]
  · change star (J*Jᴴ) = J*Jᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem vp_vnorm_isometry {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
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

private theorem vp_dirichlet_gap_mat {h : Type*} [Fintype h] [DecidableEq h]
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

theorem solution {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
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
