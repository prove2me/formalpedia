-- Prove2me | solution 2 for AgnGaussTomo.near_vacuum_bargmann_identification
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:59:00.655539+00:00
-- url     : https://prove2.me/submissions/e00e896e-caca-4db7-bed6-9e16c1d3afe1

import Mathlib
import Definitions.hex_5e.hex_05.Def_AgnGaussTomo_psi
import Theorems.hex_43.hex_3e.Thm_AgnGaussTomo_lemma_3_10
import Theorems.hex_68.hex_8e.Thm_AgnGaussTomo_cayley_husimi_profile
import Theorems.hex_b3.hex_d8.Thm_AgnGaussTomo_coherent_fock_gaussian
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_b7.hex_97.Thm_AgnGaussTomo_gaussian_seed_measurement_exists
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_1d.hex_b3.Thm_BosonicResources_lemma_A3
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_5c.hex_fe.Def_AgnGaussTomo_frobNorm
import Definitions.hex_ac.hex_d6.Def_AgnGaussTomo_Pspace
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open Matrix Finset BosonicLearn BosonicResources
open scoped Matrix MatrixOrder
namespace AgnGaussTomo.InverseBargmann
noncomputable section
/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
private lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]

private theorem det_order_rigidity {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hle : B ≤ A) (heq : A.det = B.det) : A=B := by
  obtain ⟨T,a,hT,ha,hd,hi⟩ := sim_congr A B hA hB
  have hu := T.isUnit_iff_isUnit_det.mp hT
  have hv : IsUnit (Tᴴ).det := by simpa using hu
  have hcancel (D : Matrix ι ι ℝ) : T⁻¹ * (T*D*Tᴴ) * (T⁻¹)ᴴ = D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul,mul_assoc,
      ← conjTranspose_mul,Matrix.nonsing_inv_mul _ hu,conjTranspose_one,mul_one]
  have hD : 1 ≤ diagonal a := by
    apply le_iff.mpr
    have H := (le_iff.mp hle).mul_mul_conjTranspose_same T⁻¹
    rw [hd,hi,show T*Tᴴ=T*(1:Matrix ι ι ℝ)*Tᴴ by rw [mul_one], mul_sub, sub_mul,
      hcancel,hcancel] at H
    exact H
  have hge (i) : 1 ≤ a i := by
    simpa using (le_iff.mp hD).diag_nonneg (i:=i)
  have prod : A.det = B.det * ∏ i, a i := by
    rw [hd,hi,det_mul,det_mul,det_mul,det_diagonal]
    ring
  rw [heq] at prod
  have he : ∏ i, a i = 1 := (mul_right_inj' hB.det_pos.ne').mp (by simpa using prod.symm)
  have hall (i) : a i = 1 := by
    apply le_antisymm _ (hge i)
    by_contra! hn
    have H := Finset.prod_lt_prod (s := Finset.univ) (f := fun _ : ι => (1:ℝ)) (g := a)
      (by simp) (fun j _ => hge j) ⟨i, mem_univ i, hn⟩
    simp [he] at H
  rw [hd,hi,show diagonal a=(1:Matrix ι ι ℝ) by simp [funext hall,diagonal_one],mul_one]

private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Mat (n : ℕ) := Matrix (G n) (G n) ℝ
private def Ω (n : ℕ) : Mat n := fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

/-- Purity saturates the covariance uncertainty relation. -/
theorem pure_symplectic_covariance {n : ℕ} (ρ : State (Occupation (Fin n)))
    (μ : G n → ℝ) (S : Mat n) (hg : IsGaussianState ρ μ S) (hp : IsPure ρ) :
    S * Ω n * S = (1/4 : ℝ) • Ω n := by
  let V := (2 : ℝ) • S
  let K := Matrix.J (Fin n) ℝ
  have hs := (gaussian_overlap _ _ _ _ _ _ hg hg).1
  have hV : V.PosDef := hs.smul (by norm_num)
  have hdetS := (pure_iff_det _ _ _ hg).mp hp
  have hdet : V.det = 1 := by
    dsimp [V]
    rw [det_smul,hdetS,Fintype.card_sum,Fintype.card_fin,pow_add,← mul_pow,← mul_pow]
    norm_num
  have hsign : Ω n = -K := by simp [K,Ω,Matrix.J,fromBlocks_neg]
  have hVinv : S⁻¹ = (2 : ℝ) • V⁻¹ := by
    apply Matrix.inv_eq_left_inv
    have he : S = (1/2 : ℝ) • V := by dsimp [V]; rw [smul_smul]; norm_num
    nth_rw 1 [he]
    simp [smul_smul, Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hV.isUnit)]
  have hunc := gaussian_covariance_uncertainty _ _ _ hg
  change (S - (1/4 : ℝ) • ((Ω n)ᵀ * S⁻¹ * Ω n)).PosSemidef at hunc
  rw [hVinv,hsign] at hunc
  have hLo : Kᵀ * V⁻¹ * K ≤ V := by
    apply le_iff.mpr
    change (V-Kᵀ*V⁻¹*K).PosSemidef
    convert hunc.smul (show (0 : ℝ) ≤ 2 by norm_num) using 1
    simp only [V,smul_sub,transpose_neg,neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc,smul_smul]
    norm_num
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hK : (Kᵀ * V⁻¹ * K).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.inv.conjTranspose_mul_mul_same
      (B := K) (mulVec_injective_of_isUnit (K.isUnit_iff_isUnit_det.mpr (isUnit_det_J _ _)))
  have he : V = Kᵀ * V⁻¹ * K := by
    apply det_order_rigidity _ _ hV hK hLo
    rw [det_mul,det_mul,det_transpose,det_nonsing_inv,Ring.inverse_eq_inv,hdet,inv_one,mul_one]
    exact (J_det_mul_J_det _ _).symm
  have hk : K*Kᵀ=1 := by simp [K,J_transpose,J_squared]
  have hKV : K*V = V⁻¹*K := by
    conv_lhs => rw [he]
    rw [← mul_assoc, ← mul_assoc, hk, one_mul]
  have hVKV : V*K*V = K := by
    rw [mul_assoc,hKV,← mul_assoc,Matrix.mul_nonsing_inv V (V.isUnit_iff_isUnit_det.mp hV.isUnit),one_mul]
  simp only [V, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hVKV
  rw [hsign,mul_neg,neg_mul,smul_neg]
  have eh := congrArg ((1/4 : ℝ) • ·) hVKV
  norm_num [smul_smul] at eh
  exact congrArg Neg.neg eh

/-- The inverse Cayley transform of a pure Gaussian's covariance has the
symmetric, anticommuting real block structure of a Bargmann quadratic term. -/
theorem _root_.AgnGaussTomo.inverse_cayley_pure_gaussian {n : ℕ} (ρ : State (Occupation (Fin n)))
    (μ : G n → ℝ) (S : Mat n) (hg : IsGaussianState ρ μ S) (hp : IsPure ρ) :
    let C := S + (1/2 : ℝ) • 1
    let X := 1 - C⁻¹
    let J : Mat n := fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
    C.PosDef ∧ X.IsHermitian ∧ X*J = -(J*X) := by
  intro C X J
  have hS := (gaussian_overlap _ _ _ _ _ _ hg hg).1
  have hc : C.PosDef := hS.add (PosDef.one.smul (by norm_num))
  have hdet := C.isUnit_iff_isUnit_det.mp hc.isUnit
  have hpure : S*J*S = (1/4 : ℝ) • J := pure_symplectic_covariance ρ μ S hg hp
  refine ⟨hc, isHermitian_one.sub hc.inv.isHermitian,?_⟩
  have cx : C*X = C-1 := by dsimp only [X]; rw [mul_sub,mul_one,mul_nonsing_inv C hdet]
  have xc : X*C = C-1 := by dsimp only [X]; rw [sub_mul,one_mul,nonsing_inv_mul C hdet]
  have hzero : (C-1)*J*C + C*J*(C-1) = 0 := by
    dsimp only [C]
    simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hpure]
    module
  have h : C*(X*J+J*X)*C=0 := by
    calc _ = (C*X)*J*C + C*J*(X*C) := by noncomm_ring
         _ = _ := by rw [cx,xc,hzero]
  have hh := congrArg (fun A => C⁻¹*A*C⁻¹) h
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv C hdet,Matrix.mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet,mul_zero,zero_mul] at hh
  exact eq_neg_of_add_eq_zero_left hh

private def packed {n : ℕ} (b : G n → ℝ) (Q T : Matrix (Fin n) (Fin n) ℝ) : Pspace n :=
  WithLp.toLp 2 (Sum.elim (fun p => if p.2=0 then b (.inl p.1) else b (.inr p.1))
    (fun p => (if p.2=0 then Q p.1.1.1 p.1.1.2 else T p.1.1.1 p.1.1.2) /
      (if p.1.1.1=p.1.1.2 then Real.sqrt 2 else 1)))

private lemma packed_A {n : ℕ} (b : G n → ℝ) (Q T : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ=Q) (hT : Tᵀ=T) (i j : Fin n) :
    (packed b Q T).A i j = (Q i j : ℂ) + (T i j : ℂ) * Complex.I := by
  have qsym : Q j i = Q i j := congrFun (congrFun hQ i) j
  have tsym : T j i = T i j := congrFun (congrFun hT i) j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [Pspace.A,packed,hij.ne,min_eq_left hij.le,max_eq_right hij.le]
  · simp [Pspace.A,packed]
    field_simp
  · simp [Pspace.A,packed,hij.ne,hij.ne',min_eq_right hij.le,max_eq_left hij.le,qsym,tsym]

/-- Every real symmetric matrix anticommuting with the standard symplectic
form, together with every real linear coefficient, determines Bargmann
parameters in the diagonal normalization of `Pspace n`. -/
theorem _root_.AgnGaussTomo.inverse_bargmann_parameters {n : ℕ} (X : Mat n) (b : G n → ℝ)
    (hX : X.IsHermitian)
    (hΩ : let J : Mat n := fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
          X*J = -(J*X)) :
    ∃ θ : Pspace n, fromBlocks (fun i j => (θ.A i j).re) (fun i j => (θ.A i j).im)
        (fun i j => (θ.A i j).im) (-(fun i j => (θ.A i j).re : Matrix (Fin n) (Fin n) ℝ)) = X ∧
      Sum.elim (fun i => (θ.b i).re) (fun i => (θ.b i).im) = b := by
  let Q := X.toBlocks₁₁
  let T := X.toBlocks₁₂
  let V := X.toBlocks₂₁
  let W := X.toBlocks₂₂
  have eX : fromBlocks Q T V W = X := fromBlocks_toBlocks _
  have hel : (fromBlocks Q T V W)*Ω n = -(Ω n*(fromBlocks Q T V W)) := by
    rw [eX]
    exact hΩ
  simp [Ω,fromBlocks_multiply,fromBlocks_neg,fromBlocks_inj] at hel
  have hTV : T=V := by tauto
  have hQW : Q = -W := by tauto
  have hWQ : -Q=W := by rw [hQW,neg_neg]
  have hsym : Xᵀ=X := hX.eq
  have hQ : Qᵀ=Q := by ext i j; exact congrFun (congrFun hsym (Sum.inl i)) (Sum.inl j)
  have hT : Tᵀ=T := by
    ext i j
    have hh := congrFun (congrFun hsym (Sum.inr j)) (Sum.inl i)
    change T i j = V j i at hh
    rw [← hTV] at hh
    exact hh.symm
  refine ⟨packed b Q T,?_,?_⟩
  · simp_rw [packed_A b Q T hQ hT]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero,add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add, sub_self]
    change fromBlocks Q T T (-Q) = X
    simpa only [← hTV,← hWQ] using eX
  · funext p
    cases p <;> simp [Pspace.b, packed]

end
end AgnGaussTomo.InverseBargmann
end

open AgnGaussTomo MvPolynomial
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped NNReal ENNReal BigOperators

/-!
The polynomial embedding sends a Bargmann monomial coefficient to its Fock coefficient
by multiplying by the square root of the multi-index factorial. In these coordinates,
multiplication by the linear-plus-quadratic exponent is exactly the creation operator
`Kop`. The finite-photon estimate controls every polarized power of that exponent.
-/
namespace BargmannIdentification
noncomputable section
private abbrev Occ (n : ℕ) := Occupation (Fin n)
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Fock (n : ℕ) := Hilbert (Occ n)

private def fac {n : ℕ} (u : Occ n) : ℝ := ∏ i, ((u i).factorial : ℝ)

private def coef {n : ℕ} (p : Pol n) (u : Occ n) : ℂ :=
  (Real.sqrt (fac u) : ℂ) * coeff (Finsupp.equivFunOnFinite.symm u) p

private lemma coef_mem {n : ℕ} (p : Pol n) : Memℓp (coef p) 2 := by
  classical
  apply Memℓp.of_exponent_ge (q := 0) _ (by norm_num)
  apply memℓp_zero
  apply (p.support.finite_toSet.image (fun a : Fin n →₀ ℕ => (⇑a : Occ n))).subset
  intro u hu
  refine ⟨Finsupp.equivFunOnFinite.symm u, ?_, rfl⟩
  apply MvPolynomial.mem_support_iff.mpr
  intro hc
  exact hu (by simp [coef,hc])

private def embed {n : ℕ} : Pol n →ₗ[ℝ] Fock n where
  toFun p := ⟨coef p, coef_mem p⟩
  map_add' p q := by ext u; change coef (p+q) u = coef p u + coef q u; simp [coef,mul_add]
  map_smul' r p := by
    ext u
    change coef (r • p) u = r • coef p u
    simp [coef,Complex.real_smul, mul_left_comm]

private lemma embed_apply {n : ℕ} (p : Pol n) (u : Occ n) : embed p u = coef p u := rfl

private lemma fac_lower {n : ℕ} (u : Occ n) (i : Fin n) (hu : 1 ≤ u i) :
    fac u = (u i : ℝ) * fac (Function.update u i (u i-1)) := by
  classical
  have h (j : Fin n) : ((Function.update u i (u i-1) j).factorial : ℝ) =
      Function.update (fun j => ((u j).factorial : ℝ)) i ((u i-1).factorial : ℝ) j := by
    by_cases hj : j=i <;> simp [hj]
  unfold fac
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e : (u i).factorial = u i * (u i-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hu]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hu]
  push_cast [e]
  ring

private lemma embed_X {n : ℕ} (p : Pol n) (i : Fin n) (u : Occ n) :
    embed (X i * p) u = create i (embed p) u := by
  classical
  let a := Finsupp.equivFunOnFinite.symm u
  have he : i ∈ a.support ↔ 1 ≤ u i := by
    simp only [Finsupp.mem_support_iff]
    change u i ≠ 0 ↔ _
    omega
  change (Real.sqrt (fac u) : ℂ) * coeff a (X i*p) = _
  rw [coeff_X_mul']
  by_cases hu : 1 ≤ u i
  · rw [if_pos (he.mpr hu), create, if_pos hu]
    have hidx : a - Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm (Function.update u i (u i-1)) := by
      ext j
      by_cases e : j=i <;> simp [a,e,Function.update_of_ne]
    rw [hidx, embed_apply, coef, fac_lower u i hu, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    ring
  · simp [hu, create, he.not.mpr hu]

private def poly {n : ℕ} (θ : Pspace n) : Pol n :=
  ∑ i, C (θ.b i) * X i + C (1/2 : ℂ) * ∑ i, ∑ j, C (θ.A i j) * X i * X j

private lemma b_add {n : ℕ} (x y : Pspace n) (i : Fin n) :
    (x+y).b i = x.b i + y.b i := by simp [Pspace.b]; ring

private lemma A_add {n : ℕ} (x y : Pspace n) (i j : Fin n) :
    (x+y).A i j = x.A i j + y.A i j := by simp [Pspace.A]; ring

private lemma b_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i : Fin n) :
    (r • x).b i = (r : ℂ) * x.b i := by simp [Pspace.b]; ring

private lemma A_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i j : Fin n) :
    (r • x).A i j = (r : ℂ) * x.A i j := by simp [Pspace.A]; ring

private def polyMap (n : ℕ) : Pspace n →ₗ[ℝ] Pol n where
  toFun := poly
  map_add' x y := by
    simp only [poly, b_add,A_add,map_add,add_mul, Finset.sum_add_distrib,mul_add]
    ring
  map_smul' r x := by
    change poly (r • x) = (r:ℝ) • poly x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ (Pol n)]
    change poly (r • x) = C (r : ℂ) * poly x
    simp only [poly, b_smul, A_smul, map_mul, mul_assoc, ← Finset.mul_sum]
    ring

private lemma embed_Cmul {n : ℕ} (a : ℂ) (p : Pol n) (u : Occ n) :
    embed (C a * p) u = a * embed p u := by
  simp only [embed_apply, coef, coeff_C_mul]
  ring

private lemma embed_poly_mul {n : ℕ} (θ : Pspace n) (p : Pol n) :
    ⇑(embed (poly θ * p)) = Kop θ (embed p) := by
  funext u
  simp only [poly,add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, embed_Cmul, embed_X, Kop]
  have he (j : Fin n) : ⇑(embed (X j * p)) = create j (embed p) := funext (embed_X p j)
  simp_rw [he]

private def words (n k : ℕ) : MultilinearMap ℝ (fun _ : Fin k => Pspace n) (Fock n) :=
  embed.compMultilinearMap ((MultilinearMap.mkPiAlgebra ℝ (Fin k) (Pol n)).compLinearMap
    (fun _ => polyMap n))

@[simp] private lemma words_val {n k : ℕ} (h : Fin k → Pspace n) :
    words n k h = embed (∏ i, poly (h i)) := rfl

private lemma words_cons {n k : ℕ} (h : Fin (k+1) → Pspace n) :
    ⇑(words n (k+1) h) = Kop (h 0) (words n k (Fin.tail h)) := by
  rw [words_val, Fin.prod_univ_succ, embed_poly_mul, words_val]
  rfl

private lemma fock_norm_sq {n : ℕ} (f : Fock n) : ‖f‖ ^ 2 = ∑' u, ‖f u‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f

private lemma fock_norm {n : ℕ} (f : Fock n) : ‖f‖ = Real.sqrt (∑' u, ‖f u‖ ^ 2) := by
  rw [← fock_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma embed_one {n : ℕ} (u : Occ n) :
    embed (1 : Pol n) u = if u = 0 then 1 else 0 := by
  classical
  have h : (Finsupp.equivFunOnFinite.symm u = 0) ↔ u = 0 := by
    constructor
    · intro he
      funext i
      exact DFunLike.congr_fun he i
    · rintro rfl
      ext i
      rfl
  by_cases he : u=0
  · subst u
    simp [embed_apply, coef, fac, h.mpr rfl]
  · simp [embed_apply, coef, coeff_one, he, Ne.symm (h.not.mpr he)]

private lemma create_ne {n : ℕ} (f : Occ n → ℂ) (i : Fin n) (u : Occ n) (h : create i f u ≠ 0) :
    ∃ v : Occ n, f v ≠ 0 ∧ (∑ j, u j) = (∑ j, v j) + 1 := by
  by_cases hi : 1 ≤ u i
  · refine ⟨Function.update u i (u i-1), ?_, ?_⟩
    · intro he
      exact h (by simp [create, hi, he])
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
      have e := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
      omega
  · exact (h (by simp [create, hi])).elim

/-- A term of degree k in the parameters contains k to 2k photons. -/
private lemma word_band {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) (u : Occ n)
    (hu : words n k h u ≠ 0) : k ≤ ∑ j, u j ∧ ∑ j, u j ≤ 2*k := by
  classical
  induction k generalizing u with
  | zero =>
    have e : u=0 := by
      by_contra ne
      exact hu (by simp [words_val, embed_one, ne])
    simp [e]
  | succ k ih =>
    let f := words n k (Fin.tail h)
    have hrow : Kop (h 0) f u ≠ 0 := by
      rw [← words_cons] 
      exact hu
    by_cases hl : ∀ i, create i f u = 0
    · by_cases hq : ∀ i j, create i (create j f) u = 0
      · exact (hrow (by simp [Kop, hl, hq])).elim
      · push Not at hq
        obtain ⟨i,j,hij⟩ := hq
        obtain ⟨v,hv,ev⟩ := create_ne _ i u hij
        obtain ⟨w,hw,ew⟩ := create_ne _ j v hv
        have := ih (Fin.tail h) w hw
        omega
    · push Not at hl
      obtain ⟨i,hi⟩ := hl
      obtain ⟨v,hv,ev⟩ := create_ne _ i u hi
      have := ih (Fin.tail h) v hv
      omega

private lemma word_low {n k : ℕ} (h : Fin k → Pspace n) : LowPhoton (2*k) (words n k h) := by
  intro u hu
  by_contra hne
  exact (not_lt_of_ge (word_band k h u hne).2) hu

private lemma word_bound {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) :
    ‖words n k h‖ ≤ 4^k * k.factorial * ∏ i, ‖h i‖ := by
  classical
  induction k with
  | zero =>
    rw [fock_norm]
    simp [words_val, embed_one, apply_ite]
  | succ k ih =>
    have hstep := AgnGaussTomo.lemma_3_10 n (h 0) (2*k) (words n k (Fin.tail h))
      (word_low (Fin.tail h))
    rw [← words_cons, ← fock_norm, ← fock_norm] at hstep
    calc
      _ ≤ _ := hstep
      _ ≤ 2*((2*k:ℕ)+2 : ℝ)*‖h 0‖*(4^k * k.factorial * ∏ i, ‖Fin.tail h i‖) := by
        gcongr
        exact ih _
      _ = _ := by rw [Nat.factorial_succ, Fin.prod_univ_succ, pow_succ]; push_cast; dsimp [Fin.tail]; ring

/-- Multilinear Taylor coefficients of the unnormalized Fock vector. -/
noncomputable def rawSeries (n : ℕ) : FormalMultilinearSeries ℝ (Pspace n) (Fock n) :=
  fun k => ((k.factorial : ℝ)⁻¹) •
    (words n k).mkContinuous (4^k * k.factorial) (word_bound k)

theorem rawSeries_bound (n k : ℕ) : ‖rawSeries n k‖ ≤ 4^k := by
  rw [rawSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (4^k * k.factorial) := by
      gcongr
      apply MultilinearMap.mkContinuous_norm_le
      positivity
    _ = _ := by field_simp

private lemma raw_radius (n : ℕ) : (↑(1/4 : ℝ≥0) : ℝ≥0∞) ≤ (rawSeries n).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro k
  calc
    _ ≤ (4:ℝ)^k * ((1/4 : ℝ≥0):ℝ)^k := by gcongr; exact rawSeries_bound n k
    _ = _ := by rw [← mul_pow]; norm_num

private lemma inside {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    x ∈ Metric.eball (0 : Pspace n) (rawSeries n).radius := by
  apply lt_of_lt_of_le _ (raw_radius n)
  rw [edist_dist, dist_zero_right]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact_mod_cast hx

private def raw {n : ℕ} (x : Pspace n) : Fock n := (rawSeries n).sum x

private lemma raw_coords {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) (u : Occ n) :
    raw x u = Phi x u := by
  classical
  have h := (rawSeries n).hasSum (inside x hx)
  have e := (lp.evalCLM ℝ (fun _ : Occ n => ℂ) 2 u).hasSum h
  change HasSum (fun k => rawSeries n k (fun _ => x) u) (raw x u) at e
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.range (∑ i, u i + 1))]
  · unfold Phi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((k.factorial : ℝ)⁻¹) • (embed (∏ _ : Fin k, poly x) u) = _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, embed_apply, coef,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, fac, poly]
    ring
  · intro k hk
    have hlt : (∑ i, u i) < k := by simpa [Finset.mem_range] using hk
    have hw : words n k (fun _ => x) u = 0 := by
      by_contra hne
      exact (not_lt_of_ge (word_band k _ u hne).1) hlt
    change (k.factorial : ℝ)⁻¹ • (words n k (fun _ => x) u) = 0
    rw [hw, smul_zero]

private lemma raw_ne {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : raw x ≠ 0 := by
  intro he
  have h := raw_coords x hx 0
  rw [he] at h
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  simp [Phi, h0] at h

private lemma raw_analytic {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    AnalyticAt ℝ raw x :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).analyticAt_of_mem
    (inside x hx)

private lemma psi_normalized {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    psi x = ‖raw x‖⁻¹ • raw x := by
  classical
  let v := raw x
  have hsq : (∑' u, ‖Phi x u‖^2) = ‖v‖^2 := by simp_rw [← raw_coords x hx]; exact (fock_norm_sq _).symm
  have hscale : (∑' u, ‖Phi x u‖ ^ 2) ^ (-(1/2 : ℝ)) = ‖v‖⁻¹ := by
    rw [hsq,Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have eqc : (fun u => ((‖v‖⁻¹ : ℝ) : ℂ) * Phi x u) = ⇑(‖v‖⁻¹ • v) := by
    funext u
    rw [← raw_coords x hx]
    rfl
  let w : Occ n → ℂ := fun u => (((∑' z, ‖Phi x z‖^2)^(-(1/2 : ℝ)) : ℝ) : ℂ) * Phi x u
  have hw : w = ⇑(‖v‖⁻¹ • v) := by simpa only [w, hscale] using eqc
  have hm : Memℓp w 2 := hw ▸ lp.memℓp _
  change (if h : Memℓp w 2 then ⟨w, h⟩ else 0 : Fock n) = _
  rw [dif_pos hm]
  exact Subtype.ext hw

open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open BosonicLearn BosonicResources
open scoped InnerProductSpace Matrix MatrixOrder

private def weight {n : ℕ} (u : Occ n) : ℂ := (Real.sqrt (fac u) : ℂ)
private def mon {n : ℕ} (z : Fin n → ℂ) (u : Occ n) : ℂ := ∏ j, z j^(u j)
private def scale {n : ℕ} (z : Fin n → ℂ) : ℝ := ∏ j, Real.exp (-Complex.normSq (z j)/2)

private lemma wpos {n : ℕ} (u : Occ n) : weight u ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply (Real.sqrt_pos.mpr ?_).ne'
  exact Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (u j)

private lemma coherent_shape {n : ℕ} (z : Fin n → ℂ) (u : Occ n) :
    (∏ j, (Real.exp (-Complex.normSq (z j)/2) : ℂ) * z j^(u j) / (Real.sqrt ((u j).factorial : ℝ) : ℂ)) =
    (scale z : ℂ) * mon z u / weight u := by
  simp only [weight,fac,Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg ((u i).factorial)),
    scale,mon,Complex.ofReal_prod,Finset.prod_div_distrib,Finset.prod_mul_distrib]

private lemma inner_embed {n : ℕ} (z : Fin n → ℂ) (c : Fock n)
    (hc : ∀ u, c u = (scale z : ℂ)*mon z u / weight u) (p : Pol n) :
    inner ℂ c (embed p) = (scale z : ℂ)*MvPolynomial.eval (fun i => star (z i)) p := by
  classical
  let e := (Finsupp.equivFunOnFinite : (Fin n →₀ ℕ) ≃ (Fin n → ℕ))
  have term (u : Occ n) : inner ℂ (c u) ((embed p) u) =
      (scale z : ℂ) * (p.coeff (e.symm u) * mon (fun i => star (z i)) u) := by
    rw [RCLike.inner_apply, hc,embed_apply]
    simp only [map_div₀,map_mul,mon,map_prod,map_pow,Complex.conj_ofReal,coef]
    rw [show (starRingEnd ℂ) (weight u) = weight u from Complex.conj_ofReal _]
    change (weight u * p.coeff (e.symm u)) * ((scale z : ℂ) * _ / weight u) = _
    field_simp [wpos u]
    simp only [← starRingEnd_apply]
  rw [lp.inner_eq_tsum]
  simp_rw [term]
  rw [tsum_mul_left,←e.tsum_eq]
  congr 1
  rw [MvPolynomial.eval_eq',tsum_eq_sum (s:=p.support)]
  · apply Finset.sum_congr rfl; intro m hm
    simp [mon,e]
  · intro m hm
    simp [e, show p.coeff m=0 from notMem_support_iff.mp hm]

private lemma inner_raw {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ < 1/4) (z : Fin n → ℂ) (c : Fock n)
    (hc : ∀ u, c u = (scale z : ℂ)*mon z u / weight u) :
    inner ℂ c (raw θ) = (scale z : ℂ)*Complex.exp (MvPolynomial.eval (fun i => star (z i)) (poly θ)) := by
  let E := MvPolynomial.eval (fun i => star (z i)) (poly θ)
  have h := (((innerSL ℂ c).restrictScalars ℝ).hasSum ((rawSeries n).hasSum (inside θ hθ)))
  have hterm (k : ℕ) : inner ℂ c (rawSeries n k (fun _ => θ)) = (scale z : ℂ)*(E^k/(k.factorial:ℂ)) := by
    change inner ℂ c ((k.factorial : ℝ)⁻¹ • embed (∏ _ : Fin k, poly θ)) = _
    rw [inner_smul_right_eq_smul]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,inner_embed z c hc,map_pow]
    simp [E,div_eq_mul_inv,mul_comm,mul_left_comm]
  change HasSum (fun k => inner ℂ c (rawSeries n k (fun _ => θ))) (inner ℂ c (raw θ)) at h
  simp_rw [hterm] at h
  rw [Complex.exp_eq_exp_ℂ]
  exact h.unique ((NormedSpace.expSeries_div_hasSum_exp E).mul_left _)

/-! The coherent coefficient uniqueness lemma below is reused from the public proof
of `BosonicLearn.state_ext_characteristic`. -/
/-- A power series in one real variable that vanishes identically has vanishing coefficients. -/
private lemma ps_unique (c : ℕ → ℂ) (h : ∀ t : ℝ, HasSum (fun N => c N * (t : ℂ) ^ N) 0) :
    ∀ N, c N = 0 := by
  have hs : Summable fun N => ‖c N‖ := by
    have := (h 1).summable.norm
    simpa using this
  intro N
  induction N using Nat.strong_induction_on with
  | _ m ih =>
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖c m‖ ≤ t * ∑' N, ‖c N‖ := by
      intro t ht ht1
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have h1 : HasSum (fun N => c (N + m) * (t : ℂ) ^ (N + m)) 0 := by
        have := (hasSum_nat_add_iff' m).mpr (h t)
        rw [Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]),
          sub_zero] at this
        exact this
      have h2 : HasSum (fun N => c (N + m) * (t : ℂ) ^ N) 0 := by
        have := h1.mul_right (((t : ℂ) ^ m)⁻¹)
        simp only [zero_mul] at this
        have e : (fun N => c (N + m) * (t : ℂ) ^ N) =
            fun N => c (N + m) * (t : ℂ) ^ (N + m) * ((t : ℂ) ^ m)⁻¹ := by
          funext N
          rw [pow_add]
          field_simp
        rw [e]
        exact this
      have h3 : HasSum (fun N => c (N + 1 + m) * (t : ℂ) ^ (N + 1)) (0 - c m) := by
        have := (hasSum_nat_add_iff' 1).mpr h2
        simpa using this
      have h4 : ‖c m‖ = ‖∑' N, c (N + 1 + m) * (t : ℂ) ^ (N + 1)‖ := by
        rw [h3.tsum_eq]; simp
      have hsn : Summable fun N => ‖c (N + 1 + m)‖ := by
        have := (summable_nat_add_iff (1 + m)).mpr hs
        simpa [add_assoc] using this
      have hle : ∀ N, ‖c (N + 1 + m) * (t : ℂ) ^ (N + 1)‖ ≤ t * ‖c (N + 1 + m)‖ := by
        intro N
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc t ^ (N + 1) = t ^ N * t := pow_succ t N
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1) ht.le
          _ = t := one_mul t
      have hsn2 : Summable fun N => ‖c (N + 1 + m) * (t : ℂ) ^ (N + 1)‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hsn.mul_left t)
      rw [h4]
      calc ‖∑' N, c (N + 1 + m) * (t : ℂ) ^ (N + 1)‖
          ≤ ∑' N, ‖c (N + 1 + m) * (t : ℂ) ^ (N + 1)‖ := norm_tsum_le_tsum_norm hsn2
        _ ≤ ∑' N, t * ‖c (N + 1 + m)‖ := hsn2.tsum_le_tsum hle (hsn.mul_left t)
        _ = t * ∑' N, ‖c (N + 1 + m)‖ := tsum_mul_left
        _ ≤ t * ∑' N, ‖c N‖ := by
          refine mul_le_mul_of_nonneg_left ?_ ht.le
          have hinj : Function.Injective fun N : ℕ => N + 1 + m := fun a b hab => by
            simp only at hab; omega
          exact tsum_comp_le_tsum_of_inj hs (fun _ => norm_nonneg _) hinj
    by_contra hne
    have hpos : 0 < ‖c m‖ := norm_pos_iff.mpr hne
    have hS : ‖c m‖ ≤ ∑' N, ‖c N‖ := hs.le_tsum m (fun _ _ => norm_nonneg _)
    have hSpos : 0 < ∑' N, ‖c N‖ := lt_of_lt_of_le hpos hS
    have h := key (‖c m‖ / (2 * ∑' N, ‖c N‖)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    have e : ‖c m‖ / (2 * ∑' N, ‖c N‖) * ∑' N, ‖c N‖ = ‖c m‖ / 2 := by
      field_simp
    rw [e] at h
    linarith

private lemma circle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun x : ℝ => (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)) ?_ ?_
  · intro x y hxy
    have hx : (1 - (x : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hy : (1 - (y : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    simp only at hxy
    rw [div_eq_div_iff hx hy] at hxy
    have := congrArg Complex.im hxy
    simp at this
    linarith
  · intro x
    show ‖(1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)‖ = 1
    have hx : (1 - (x : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hc : (1 - (x : ℂ) * Complex.I) = (starRingEnd ℂ) (1 + (x : ℂ) * Complex.I) := by
      simp
      ring
    rw [norm_div, hc, Complex.norm_conj, div_self]
    rw [← Complex.norm_conj, ← hc]
    exact norm_ne_zero_iff.mpr hx

/-- One mode: a series `∑ b k l γ̄^k γ^l` vanishing for every complex `γ` has `b = 0`. -/
private lemma one_mode (b : ℕ → ℕ → ℂ)
    (h : ∀ γ : ℂ, HasSum (fun p : ℕ × ℕ => b p.1 p.2 * ((starRingEnd ℂ) γ ^ p.1 * γ ^ p.2)) 0) :
    ∀ k l, b k l = 0 := by
  have hA : ∀ (z : ℂ) (N : ℕ),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, b p.1 p.2 * ((starRingEnd ℂ) z ^ p.1 * z ^ p.2) = 0 := by
    intro z
    apply ps_unique
    intro t
    have h1 := h ((t : ℂ) * z)
    have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).mpr h1
    have h3 := h2.sigma (fun N => hasSum_fintype _)
    convert h3 using 1
    funext N
    rw [Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : (p : ℕ × ℕ).1 + (p : ℕ × ℕ).2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, map_mul,
      Complex.conj_ofReal, mul_pow]
    have ht : (t : ℂ) ^ N = (t : ℂ) ^ (p : ℕ × ℕ).1 * (t : ℂ) ^ (p : ℕ × ℕ).2 := by
      rw [← pow_add, hp]
    rw [ht]
    ring
  intro k l
  let Q : Polynomial ℂ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + l),
    Polynomial.C (b p.1 p.2) * Polynomial.X ^ (2 * p.2)
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q (circle_infinite.mono fun z hz => ?_)
    have hz1 : (starRingEnd ℂ) z * z = 1 := by
      rw [Complex.conj_mul', hz]; simp
    show Q.eval z = 0
    have e : Q.eval z = z ^ (k + l) *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + l), b p.1 p.2 * ((starRingEnd ℂ) z ^ p.1 * z ^ p.2) := by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p.1 + p.2 = k + l := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hp', pow_add]
      calc b p.1 p.2 * z ^ (2 * p.2)
          = b p.1 p.2 * (((starRingEnd ℂ) z * z) ^ p.1 * z ^ (2 * p.2)) := by
            rw [hz1, one_pow, one_mul]
        _ = z ^ p.1 * z ^ p.2 * (b p.1 p.2 * ((starRingEnd ℂ) z ^ p.1 * z ^ p.2)) := by
            rw [mul_pow, two_mul, pow_add]; ring
    rw [e, hA z, mul_zero]
  have hc : Q.coeff (2 * l) = b k l := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (k, l)]
    · simp
    · intro p hp hne
      have hp' : p.1 + p.2 = k + l := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [if_neg]
      intro h2
      apply hne
      ext <;> simp <;> omega
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : (k, l).1 + (k, l).2 = k + l)) hn
  rw [← hc, hQ, Polynomial.coeff_zero]

/-- `PU ι`: a power series in `γ̄ᵢ, γᵢ` (`i : ι`) vanishing identically has zero coefficients. -/
private def PU (ι : Type) [Fintype ι] : Prop :=
  ∀ a : (ι → ℕ) → (ι → ℕ) → ℂ,
    (∀ γ : ι → ℂ, HasSum (fun p : (ι → ℕ) × (ι → ℕ) =>
      a p.1 p.2 * ∏ i, ((starRingEnd ℂ) (γ i) ^ p.1 i * γ i ^ p.2 i)) 0) →
    ∀ u v, a u v = 0

private lemma PU_empty : PU PEmpty := by
  intro a h u v
  have h1 := h (fun _ => 0)
  have h2 := h1.unique (hasSum_single (u, v) (fun p hp => absurd
    (Prod.ext (funext fun i => i.elim) (funext fun i => i.elim) : p = (u, v)) hp))
  simpa using h2.symm

private lemma PU_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PU α) : PU β := by
  intro a h u v
  let E : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have key := ih (fun u v => a (E u) (E v)) (fun γ => ?_) (E.symm u) (E.symm v)
  · simpa using key
  · have h1 := h (fun j => γ (e.symm j))
    have h2 := (Equiv.hasSum_iff (E.prodCongr E)).mpr h1
    have e2 : (fun p : (α → ℕ) × (α → ℕ) =>
        a (E p.1) (E p.2) * ∏ i, ((starRingEnd ℂ) (γ i) ^ p.1 i * γ i ^ p.2 i)) =
        (fun p : (β → ℕ) × (β → ℕ) => a p.1 p.2 *
          ∏ i, ((starRingEnd ℂ) (γ (e.symm i)) ^ p.1 i * γ (e.symm i) ^ p.2 i)) ∘
            (E.prodCongr E) := by
      funext p
      simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
      congr 1
      exact (Equiv.prod_comp e.symm
        (fun i => (starRingEnd ℂ) (γ i) ^ p.1 i * γ i ^ p.2 i)).symm
    rw [e2]
    exact h2

private lemma PU_option (α : Type) [Fintype α] (ih : PU α) : PU (Option α) := by
  intro a h
  let cons : ℕ → (α → ℕ) → (Option α → ℕ) := fun k w =>
    (Equiv.piOptionEquivProd (β := fun _ => ℕ)).symm (k, w)
  let E : ((Option α → ℕ) × (Option α → ℕ)) ≃ (ℕ × ℕ) × ((α → ℕ) × (α → ℕ)) :=
    ((Equiv.piOptionEquivProd (β := fun _ => ℕ)).prodCongr
      (Equiv.piOptionEquivProd (β := fun _ => ℕ))).trans
        (Equiv.prodProdProdComm ℕ (α → ℕ) ℕ (α → ℕ))
  have hF : ∀ (γ₀ : ℂ) (γ' : α → ℂ), HasSum (fun x : (ℕ × ℕ) × ((α → ℕ) × (α → ℕ)) =>
      a (cons x.1.1 x.2.1) (cons x.1.2 x.2.2) * (((starRingEnd ℂ) γ₀ ^ x.1.1 * γ₀ ^ x.1.2) *
        ∏ i, ((starRingEnd ℂ) (γ' i) ^ x.2.1 i * γ' i ^ x.2.2 i))) 0 := by
    intro γ₀ γ'
    have h1 := h (fun o => Option.elim o γ₀ γ')
    have h2 := (Equiv.hasSum_iff E.symm).mpr h1
    have e : (fun x : (ℕ × ℕ) × ((α → ℕ) × (α → ℕ)) =>
        a (cons x.1.1 x.2.1) (cons x.1.2 x.2.2) * (((starRingEnd ℂ) γ₀ ^ x.1.1 * γ₀ ^ x.1.2) *
          ∏ i, ((starRingEnd ℂ) (γ' i) ^ x.2.1 i * γ' i ^ x.2.2 i))) =
        (fun p : (Option α → ℕ) × (Option α → ℕ) => a p.1 p.2 *
          ∏ i, ((starRingEnd ℂ) ((fun o => Option.elim o γ₀ γ') i) ^ p.1 i *
            (fun o => Option.elim o γ₀ γ') i ^ p.2 i)) ∘ E.symm := by
      funext x
      simp only [Function.comp_apply]
      rw [Fintype.prod_option]
      rfl
    rw [e]
    exact h2
  have hB : ∀ (γ' : α → ℂ) (k l : ℕ), HasSum (fun p' : (α → ℕ) × (α → ℕ) =>
      a (cons k p'.1) (cons l p'.2) *
        ∏ i, ((starRingEnd ℂ) (γ' i) ^ p'.1 i * γ' i ^ p'.2 i)) 0 := by
    intro γ'
    have hfib : ∀ q : ℕ × ℕ, Summable (fun p' : (α → ℕ) × (α → ℕ) =>
        a (cons q.1 p'.1) (cons q.2 p'.2) *
          ∏ i, ((starRingEnd ℂ) (γ' i) ^ p'.1 i * γ' i ^ p'.2 i)) := by
      intro q
      have := (hF 1 γ').summable.prod_factor q
      simpa using this
    have h1 : ∀ γ₀ : ℂ, HasSum (fun q : ℕ × ℕ =>
        (∑' p' : (α → ℕ) × (α → ℕ), a (cons q.1 p'.1) (cons q.2 p'.2) *
          ∏ i, ((starRingEnd ℂ) (γ' i) ^ p'.1 i * γ' i ^ p'.2 i)) *
            ((starRingEnd ℂ) γ₀ ^ q.1 * γ₀ ^ q.2)) 0 := by
      intro γ₀
      refine (hF γ₀ γ').prod_fiberwise (fun q => ?_)
      have := (hfib q).hasSum.mul_right ((starRingEnd ℂ) γ₀ ^ q.1 * γ₀ ^ q.2)
      have e : (fun c : (α → ℕ) × (α → ℕ) =>
          a (cons (q, c).1.1 (q, c).2.1) (cons (q, c).1.2 (q, c).2.2) *
            (((starRingEnd ℂ) γ₀ ^ (q, c).1.1 * γ₀ ^ (q, c).1.2) *
              ∏ i, ((starRingEnd ℂ) (γ' i) ^ (q, c).2.1 i * γ' i ^ (q, c).2.2 i))) =
          fun p' : (α → ℕ) × (α → ℕ) => (a (cons q.1 p'.1) (cons q.2 p'.2) *
            ∏ i, ((starRingEnd ℂ) (γ' i) ^ p'.1 i * γ' i ^ p'.2 i)) *
              ((starRingEnd ℂ) γ₀ ^ q.1 * γ₀ ^ q.2) := by
        funext c
        ring
      rw [e]
      exact this
    have h2 := one_mode (fun k l => ∑' p' : (α → ℕ) × (α → ℕ), a (cons k p'.1) (cons l p'.2) *
          ∏ i, ((starRingEnd ℂ) (γ' i) ^ p'.1 i * γ' i ^ p'.2 i)) h1
    intro k l
    have h3 := (hfib (k, l)).hasSum
    have h4 : (∑' p' : (α → ℕ) × (α → ℕ), a (cons k p'.1) (cons l p'.2) *
          ∏ i, ((starRingEnd ℂ) (γ' i) ^ p'.1 i * γ' i ^ p'.2 i)) = 0 := h2 k l
    rw [h4] at h3
    exact h3
  intro u v
  have key := ih (fun u' v' => a (cons (u none) u') (cons (v none) v'))
    (fun γ' => hB γ' (u none) (v none)) (fun i => u (some i)) (fun i => v (some i))
  have hu : cons (u none) (fun i => u (some i)) = u := by
    funext o; cases o <;> rfl
  have hv : cons (v none) (fun i => v (some i)) = v := by
    funext o; cases o <;> rfl
  simp only [hu, hv] at key
  exact key

private lemma PU_all (I : Type) [Fintype I] : PU I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PU α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PU_equiv α β e ih
  · exact PU_empty
  · intro α _ ih
    exact PU_option α ih

private lemma coeff_products {I : Type} (w u : Hilbert I) :
    HasSum (fun p : I × I => (u p.1 * star (w p.1))*(w p.2 * star (u p.2))) ((‖inner ℂ w u‖^2 : ℝ) : ℂ) := by
  let f (i : I) := u i * star (w i)
  let g (i : I) := w i * star (u i)
  have hf : HasSum f (inner ℂ w u) := lp.hasSum_inner (𝕜:=ℂ) w u
  have hg : HasSum g (inner ℂ u w) := lp.hasSum_inner (𝕜:=ℂ) u w
  have Mf : Summable (fun i => ‖f i‖) := hf.summable.norm
  have Mg : Summable (fun i => ‖g i‖) := hg.summable.norm
  have prod : Summable (fun p : I × I => f p.1 * g p.2) := summable_mul_of_summable_norm Mf Mg
  have h : HasSum (fun p : I × I => f p.1 * g p.2) (inner ℂ w u * inner ℂ u w) := hf.mul hg prod
  rw [←inner_conj_symm u w, Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact h

private lemma born_injective {n : ℕ} (u v : Fock n) (k : ℝ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (obs : ∀ z : Fin n → ℂ, ∃ w : Fock n,
      (∀ j, w j = (scale z : ℂ) * mon z j / weight j) ∧
      ‖inner ℂ w u‖^2 = k * ‖inner ℂ w v‖^2) : rankOne u = rankOne v := by
  classical
  let D (i j : Occ n) := (rankOne u i j - (k:ℂ)*rankOne v i j)/(weight i * weight j)
  have van : ∀ i j, D i j = 0 := by
    apply PU_all (Fin n) D
    intro z
    obtain ⟨w,hw,he⟩ := obs z
    have h := (coeff_products w u).sub ((coeff_products w v).mul_left (k:ℂ))
    rw [he,Complex.ofReal_mul, sub_self] at h
    have sc : scale z ≠ 0 := by apply (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hscaled := h.mul_left ((scale z : ℂ)^2)⁻¹
    rw [mul_zero] at hscaled
    apply hscaled.congr_fun
    intro p
    rcases p with ⟨i,j⟩
    simp only [hw,D,rankOne,mon,weight,← starRingEnd_apply,map_div₀,map_mul,map_prod,map_pow,
      Finset.prod_mul_distrib,Complex.conj_ofReal]
    field_simp [show (scale z : ℂ) ≠ 0 by exact_mod_cast sc, show (↑(Real.sqrt (fac i)):ℂ) ≠ 0 from wpos i,
      show (↑(Real.sqrt (fac j)):ℂ) ≠ 0 from wpos j]
  have same (i j : Occ n) : rankOne u i j = (k:ℂ)*rankOne v i j := by
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (van i j)).resolve_right (mul_ne_zero (wpos i) (wpos j)))
  have trace (i : Occ n) : ‖u i‖^2 = k * ‖v i‖^2 := by
    have h := congrArg Complex.re (same i i)
    simpa only [rankOne,Complex.star_def,Complex.mul_conj, Complex.ofReal_re,Complex.re_ofReal_mul,
      Complex.normSq_eq_norm_sq] using h
  have htrace := congrArg (fun f : Occ n → ℝ => ∑' i, f i) (funext trace)
  change ∑' i, ‖u i‖^2 = ∑' i, k*‖v i‖^2 at htrace
  rw [tsum_mul_left,←fock_norm_sq,←fock_norm_sq,hu,hv] at htrace
  have hk : k=1 := by linarith
  funext i j
  simpa [hk] using same i j

end
end BargmannIdentification


namespace AgnGaussTomo
open scoped BigOperators

private lemma coord_sq (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

/-- The squared Euclidean norm in Bargmann coordinates includes the symmetric
quadratic parameter with weight one half. -/
theorem parameter_norm_sq {n : ℕ} (θ : Pspace n) :
    2 * (∑ i, ‖θ.b i‖ ^ 2) + (∑ i, ∑ j, ‖θ.A i j‖ ^ 2) = 2 * ‖θ‖ ^ 2 := by
  classical
  let w (i j : Fin n) : ℝ := if h : i ≤ j then
    ∑ c : Fin 2, θ (Sum.inr (⟨(i,j), h⟩, c)) ^ 2 else 0
  have hA (i j : Fin n) : ‖θ.A i j‖ ^ 2 = w i j + w j i := by
    have htwo := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rcases lt_trichotomy i j with h | rfl | h
    · simp [Pspace.A, w, h.le, h.ne, not_le.mpr h,
        coord_sq, Fin.sum_univ_two]
    · simp [Pspace.A, w, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), htwo, coord_sq, Fin.sum_univ_two]
      ring
    · simp [Pspace.A, w, h.le, h.ne', not_le.mpr h,
        coord_sq, Fin.sum_univ_two]
  have hw : ∑ i, ∑ j, w i j =
      ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, ∑ c : Fin 2, θ (Sum.inr (p,c)) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => w p.1 p.2)]
    let t : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≤ p.2)
    have ht (p : Fin n × Fin n) : p ∈ t ↔ p.1 ≤ p.2 := by simp [t]
    calc
      _ = ∑ p ∈ t, w p.1 p.2 := (Finset.sum_subset (Finset.subset_univ _) (by
        intro x _ hx
        simp [w, (ht x).not.mp hx])).symm
      _ = ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, w p.val.1 p.val.2 :=
        Finset.sum_subtype t ht _
      _ = _ := by apply Finset.sum_congr rfl; intro p _; simp [w, p.property]
  simp_rw [hA, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => w j i), hw, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Pspace.b, coord_sq, Fin.sum_univ_two]
  ring

end AgnGaussTomo

open scoped Matrix BigOperators
open Matrix AgnGaussTomo
namespace BargmannChart
noncomputable section
private abbrev Jdx (n : ℕ) := Fin n ⊕ Fin n
private def realPart {n : ℕ} (θ : Pspace n) : Matrix (Fin n) (Fin n) ℝ := fun i j => (θ.A i j).re
private def imagPart {n : ℕ} (θ : Pspace n) : Matrix (Fin n) (Fin n) ℝ := fun i j => (θ.A i j).im

/-- The real quadratic part of the Husimi profile in the physical coherent-state coordinates
(q,p), for which the holomorphic Bargmann argument is q−ip. -/
def quadMatrix {n : ℕ} (θ : Pspace n) : Matrix (Jdx n) (Jdx n) ℝ :=
  fromBlocks (realPart θ) (imagPart θ) (imagPart θ) (-realPart θ)

private lemma A_symm {n : ℕ} (θ : Pspace n) (i j : Fin n) : θ.A i j = θ.A j i := by
  simp [Pspace.A, min_comm i j, max_comm i j, eq_comm (a:=i) (b:=j)]

private lemma quad_symm {n : ℕ} (θ : Pspace n) : (quadMatrix θ).IsHermitian := by
  ext i j
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Complex.re (A_symm θ j i)
    | inr j => exact congrArg Complex.im (A_symm θ j i)
  | inr i => cases j with
    | inl j => exact congrArg Complex.im (A_symm θ j i)
    | inr j => exact congrArg (fun z : ℂ => -z.re) (A_symm θ j i)

private lemma quad_anticommutes {n : ℕ} (θ : Pspace n) :
    let Ω : Matrix (Jdx n) (Jdx n) ℝ := fromBlocks 0 1 (-1) 0
    quadMatrix θ * Ω = -(Ω * quadMatrix θ) := by
  dsimp [quadMatrix]
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp [fromBlocks_neg]

private lemma frob_sq {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, (A i j)^2 := by
  unfold frobNorm
  rw [Real.sq_sqrt (by positivity)]
  simp

private lemma frob_nonneg {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

private lemma op_le_frob {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : opNorm A ≤ frobNorm A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (frob_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frob_nonneg _) (norm_nonneg x))).mp
  rw [mul_pow, frob_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)

private lemma quad_frob {n : ℕ} (θ : Pspace n) :
    frobNorm (quadMatrix θ)^2 = 2 * ∑ i, ∑ j, ‖θ.A i j‖^2 := by
  rw [frob_sq, Fintype.sum_sum_type]
  have negR (i j : Fin n) : (-realPart θ) i j = -(θ.A i j).re := rfl
  simp only [Fintype.sum_sum_type, quadMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, negR, neg_sq, Complex.sq_norm, Complex.normSq_apply,
    ← sq, Finset.sum_add_distrib,realPart,imagPart]
  ring

theorem quad_opNorm {n : ℕ} (θ : Pspace n) : opNorm (quadMatrix θ) ≤ 2*‖θ‖ := by
  refine (op_le_frob _).trans ?_
  have hl := parameter_norm_sq θ
  have hb : 0 ≤ ∑ i, ‖θ.b i‖^2 := by positivity
  have hh := quad_frob θ
  nlinarith only [hl,hb,hh,norm_nonneg θ, (Real.sqrt_nonneg _ : 0 ≤ frobNorm (quadMatrix θ))]

private lemma posDef_add {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ)
    (hs : X.IsHermitian) (hX : opNorm X < 1) : (1+X).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one.add hs,?_⟩
  intro x hx
  let v := WithLp.toLp 2 x
  have hv : (v : EuclideanSpace ℝ ι) ≠ 0 := fun h => hx (congrArg (WithLp.ofLp) h)
  have hl := (abs_real_inner_le_norm v ((Matrix.toEuclideanLin X) v)).trans
    (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanLin X).toContinuousLinearMap.le_opNorm v) (norm_nonneg _))
  have hn : 0 < ‖v‖*‖v‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
  have hlt : opNorm X*(‖v‖*‖v‖) < ‖v‖*‖v‖ := (mul_lt_mul_of_pos_right hX hn).trans_eq (one_mul _)
  have hd : inner ℝ v ((Matrix.toEuclideanLin X) v) = x ⬝ᵥ (X *ᵥ x) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,v, dotProduct_comm]
  rw [hd] at hl
  have hn' : ‖v‖^2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v, dotProduct, pow_two]
  simp only [star_trivial, add_mulVec, one_mulVec, dotProduct_add]
  have hlow := (abs_le.mp hl).1
  change -(‖v‖*(opNorm X*‖v‖)) ≤ _ at hlow
  nlinarith only [hlow,hlt,hn']

theorem covariance_hypotheses {n : ℕ} (θ : Pspace n) (h : ‖θ‖ ≤ 1/8) :
    (1-quadMatrix θ).PosDef ∧ (1+quadMatrix θ).PosDef ∧
    (let Ω : Matrix (Jdx n) (Jdx n) ℝ := fromBlocks 0 1 (-1) 0
     quadMatrix θ * Ω = -(Ω * quadMatrix θ)) := by
  have hn : opNorm (quadMatrix θ) < 1 := lt_of_le_of_lt (quad_opNorm θ) (by linarith)
  refine ⟨?_,posDef_add _ (quad_symm _) hn,quad_anticommutes _⟩
  rw [sub_eq_add_neg]
  apply posDef_add _ (quad_symm _).neg
  change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (-quadMatrix θ))‖ < 1
  rw [map_neg, map_neg, norm_neg]
  exact hn

end
end BargmannChart
namespace BargmannChart
open Matrix AgnGaussTomo MvPolynomial
open scoped Matrix
noncomputable section

def coords {n : ℕ} (z : Fin n → ℂ) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => (z i).re) (fun i => (z i).im)

private lemma linear_eval {n : ℕ} (a z : Fin n → ℂ) :
    (∑ i, a i * star (z i)).re = coords a ⬝ᵥ coords z := by
  simp [coords, dotProduct, Fintype.sum_sum_type,Complex.mul_re,Finset.sum_add_distrib]

private lemma quadratic_eval {n : ℕ} (θ : Pspace n) (z : Fin n → ℂ) :
    (∑ i, ∑ j, θ.A i j * star (z i) * star (z j)).re =
      coords z ⬝ᵥ (quadMatrix θ *ᵥ coords z) := by
  simp only [Complex.re_sum, dotProduct,Matrix.mulVec,Fintype.sum_sum_type,coords,Sum.elim_inl,Sum.elim_inr,
    quadMatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.neg_apply,
    realPart,imagPart,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re,Complex.mul_im]; ring

private lemma coords_sq {n : ℕ} (z : Fin n → ℂ) : coords z ⬝ᵥ coords z = ∑ i, Complex.normSq (z i) := by
  simp [coords,dotProduct,Fintype.sum_sum_type,Complex.normSq_apply,Finset.sum_add_distrib]

end
end BargmannChart
namespace BargmannIdentification
noncomputable section
open AgnGaussTomo BargmannChart Matrix BosonicResources BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open scoped Matrix MatrixOrder InnerProductSpace

private lemma square_scale {n : ℕ} (z : Fin n → ℂ) :
    scale z ^ 2 = Real.exp (-(coords z ⬝ᵥ coords z)) := by
  rw [scale,← Real.exp_sum,pow_two,← Real.exp_add,BargmannChart.coords_sq]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma exponent_re {n : ℕ} (θ : Pspace n) (z : Fin n → ℂ) :
    2*(MvPolynomial.eval (fun i => star (z i)) (poly θ)).re =
      coords z ⬝ᵥ ((quadMatrix θ) *ᵥ coords z) + 2*(coords θ.b ⬝ᵥ coords z) := by
  simp only [poly,map_sum,map_mul,map_add,MvPolynomial.eval_X,MvPolynomial.eval_C,Complex.add_re]
  rw [← BargmannChart.linear_eval,← BargmannChart.quadratic_eval]
  simp [Complex.mul_re]; ring

private lemma normalized_profile {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖<1/4)
    (z : Fin n → ℂ) (w : Fock n) (hw : ∀ u, w u = (scale z : ℂ)*mon z u / weight u) :
    ‖inner ℂ w (psi θ)‖^2 = (‖raw θ‖⁻¹)^2 * Real.exp (-(coords z ⬝ᵥ coords z) +
      coords z ⬝ᵥ ((quadMatrix θ) *ᵥ coords z) + 2*(coords θ.b ⬝ᵥ coords z)) := by
  rw [psi_normalized θ hθ,inner_smul_right_eq_smul,inner_raw θ hθ z w hw]
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,norm_mul, Complex.norm_real,
    abs_of_nonneg (show 0 ≤ scale z from Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
    Complex.norm_exp, mul_pow, square_scale]
  congr 1
  rw [pow_two,←Real.exp_add,←Real.exp_add]
  exact congrArg Real.exp (by linarith only [exponent_re θ z])

private lemma overlap {I : Type} (u v : Hilbert I) :
    (∑' i, ∑' j, rankOne u i j * rankOne v j i).re = ‖inner ℂ v u‖^2 := by
  have he : ∀ i j, rankOne u i j * rankOne v j i =
      (u i * star (v i)) * (v j * star (u j)) := by intro i j; simp only [rankOne]; ring
  simp_rw [he,tsum_mul_left]; rw [tsum_mul_right]
  have hi (x y : Hilbert I) : (∑' i, x i * star (y i)) = inner ℂ y x := by rw [lp.inner_eq_tsum]; rfl
  rw [hi, hi, ←inner_conj_symm u v,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private lemma psi_unit {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ < 1/4) : ‖psi θ‖=1 := by
  rw [psi_normalized θ hθ,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne θ hθ))]

/-- The normalized exponential Bargmann vector is the pure Gaussian with its Cayley
covariance and displacement throughout the ball used for optimization. -/
private theorem realization_with_moments {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ ≤ 1/8) :
    let X := quadMatrix θ
    let C := (1-X)⁻¹
    ∃ ρ : State (Occupation (Fin n)), ρ.coefficients = rankOne (psi θ) ∧
      IsGaussianState ρ (Real.sqrt 2 • (C *ᵥ coords θ.b)) (C-(1/2:ℝ) • 1) ∧ ρ ∈ OptGaussTomo.bosePure n := by
  let X := quadMatrix θ
  let b := coords θ.b
  have hθ' : ‖θ‖<1/4 := by linarith
  obtain ⟨hm,hp,ha⟩ := covariance_hypotheses θ hθ
  obtain ⟨ρ,⟨v,hv,hρ⟩,hgauss,prof⟩ := cayley_husimi_profile X b hm hp ha
  refine ⟨ρ,?_,hgauss,⟨⟨_,_,hgauss⟩,⟨v,hv,hρ⟩⟩⟩
  obtain ⟨τ,w₀,_,_,hτ,hgτ⟩ := coherent_fock_gaussian (0 : Fin n → ℂ)
  have hz : Sum.elim (fun j : Fin n => √2*(0:ℂ).re) (fun j : Fin n => √2*(0:ℂ).im) = 0 := by
    funext i; cases i <;> simp
  change IsGaussianState τ (Sum.elim (fun j : Fin n => √2*(0:ℂ).re) (fun j : Fin n => √2*(0:ℂ).im)) _ at hgτ
  rw [hz] at hgτ
  let a := (‖raw θ‖⁻¹)^2
  have apos : a ≠ 0 := pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr (raw_ne θ hθ')))
  rw [hρ]
  apply born_injective v (psi θ) (‖inner ℂ w₀ v‖^2/a) hv (psi_unit θ hθ')
  intro z
  obtain ⟨σ,w,_,coeffs,hσ,hgσ⟩ := coherent_fock_gaussian z
  have hw (u : Occ n) : w u = (scale z : ℂ)*mon z u / weight u := (coeffs u).trans (coherent_shape z u)
  refine ⟨w,hw,?_⟩
  have heq : Sum.elim (fun j => √2*(z j).re) (fun j => √2*(z j).im) = √2 • coords z := by
    funext i; cases i <;> rfl
  rw [heq] at hgσ
  have h := prof (coords z) σ τ hgσ hgτ
  rw [hρ,hσ,hτ,overlap,overlap] at h
  rw [h, normalized_profile θ hθ' z w hw]
  change _ = (_ / a) * (a * _)
  field_simp [apos]
  rfl
end
end BargmannIdentification

namespace BargmannIdentification
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open AgnGaussTomo BosonicLearn BosonicResources BargmannChart Matrix MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped Matrix MatrixOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator
noncomputable section

theorem _root_.AgnGaussTomo.bargmann_pure_realization {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ ≤ 1/8) :
    ∃ ρ : State (Occupation (Fin n)), ρ.coefficients = rankOne (psi θ) ∧ ρ ∈ OptGaussTomo.bosePure n := by
  obtain ⟨ρ,eq,_,pure⟩ := realization_with_moments θ hθ
  exact ⟨ρ,eq,pure⟩

private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- Lemma A.3 on arbitrary finite coordinate types. Coordinates can be grouped or interleaved
without affecting the bound. -/
private lemma gaussian_geometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 u) A)
      (multivariateGaussian (WithLp.toLp 2 v) B) ≤ t) (ht' : t ≤ 1/600) :
    Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ 200*t ∧
    Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))) ≤ 200*t := by
  let e := Fintype.equivFin ι
  let P := multivariateGaussian (WithLp.toLp 2 u) A
  let Q := multivariateGaussian (WithLp.toLp 2 v) B
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have ht2 := tv_map_contraction L L.continuous.measurable P Q
  change tvDist ((multivariateGaussian (WithLp.toLp 2 u) A).map L)
     ((multivariateGaussian (WithLp.toLp 2 v) B).map L) ≤ tvDist P Q at ht2
  rw [gaussian_coordinate_change e _ _ hA, gaussian_coordinate_change e _ _ hB] at ht2
  have h := (BosonicResources.lemma_A3 _ _ _ _ (hA.submatrix e.symm.injective)
      (hB.submatrix e.symm.injective) ((ht2.trans ht).trans ht')).1.trans (ht2.trans ht)
  have hi : ((B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm) *
      (B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm)).trace =
      (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace := by
    have hsub : A.submatrix e.symm e.symm - B.submatrix e.symm e.symm =
        (A-B).submatrix e.symm e.symm := rfl
    simp only [Matrix.inv_submatrix_equiv, hsub, Matrix.submatrix_mul_equiv,
      Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => (B⁻¹ * (A-B) * B⁻¹ * (A-B)) i i)
  have hz : ((v ∘ e.symm) - (u ∘ e.symm)) = (v-u) ∘ e.symm := rfl
  rw [hi, hz, Matrix.inv_submatrix_equiv, quadratic_reindex] at h
  constructor <;> linarith [le_max_left (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u)))), le_max_right (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))))]

private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Mat (n : ℕ) := Matrix (G n) (G n) ℝ

private theorem measured_bounds {n : ℕ} (σ : State (Occupation (Fin n))) (m : G n → ℝ) (S : Mat n)
    (hg : IsGaussianState σ m S) (t : ℝ) (ht : 0≤t) (ht1 : t ≤ 1/600)
    (h : traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal t) :
    let C := S + (1/2:ℝ) • 1
    C.PosDef ∧ frobNorm (1-C⁻¹) ≤ 200*t ∧ ‖(WithLp.toLp 2 m : EuclideanSpace ℝ (G n))‖ ≤ 200*t := by
  let V := (1/2:ℝ) • (1 : Mat n)
  let C := S+V
  obtain ⟨ρ,hρ,h0⟩ := vacuum_isGaussianState n
  have eq : ρ.coefficients = vacuum n := funext fun i => funext (hρ i)
  have hS := (gaussian_overlap _ _ _ _ _ _ hg hg).1
  have hC : C.PosDef := hS.add (PosDef.one.smul (by norm_num))
  obtain ⟨seed,hseed,hpure⟩ := pure_covariance_realization V (PosDef.one.smul (by norm_num)) (by
    dsimp only
    simp [V, smul_smul] <;> norm_num)
  obtain ⟨P,hP⟩ := gaussian_seed_measurement_exists seed V hseed hpure
  have tv := fockPOVM_tv_le_traceDist P σ ρ
  rw [←eq] at h
  have close := (ENNReal.ofReal_le_ofReal_iff ht).mp (tv.trans h)
  rw [gaussian_measurement_law P _ hP σ m S hg,gaussian_measurement_law P _ hP ρ _ _ h0] at close
  have vv : (1/2:ℝ) • (1 : Mat n) + (1/2:ℝ) • 1 = 1 := by rw [←add_smul]; norm_num
  rw [vv] at close
  change tvDist (multivariateGaussian (WithLp.toLp 2 m) C) (multivariateGaussian (WithLp.toLp 2 (0 : G n → ℝ)) 1) ≤ t at close
  have reverse : tvDist (multivariateGaussian (WithLp.toLp 2 (0 : G n → ℝ)) 1)
      (multivariateGaussian (WithLp.toLp 2 m) C) ≤ t := by
    convert close using 1; unfold tvDist; congr 1; ext r
    constructor <;> rintro ⟨B,hB,hv⟩ <;> exact ⟨B,hB,hv.trans (abs_sub_comm _ _)⟩
  have g1 := (gaussian_geometry m 0 C 1 hC PosDef.one t close ht1).2
  have g2 := (gaussian_geometry 0 m 1 C PosDef.one hC t reverse ht1).1
  have det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have dif : C⁻¹*(1-C) = -(1-C⁻¹) := by rw [Matrix.mul_sub,mul_one,Matrix.nonsing_inv_mul C det]; abel
  have hsquare : C⁻¹ * (1-C) * C⁻¹ * (1-C) = (1-C⁻¹)*(1-C⁻¹) := by rw [Matrix.mul_assoc (C⁻¹*(1-C)),dif]; exact neg_mul_neg _ _
  rw [hsquare] at g2
  have sym : (1-C⁻¹)ᵀ = 1-C⁻¹ := (Matrix.isHermitian_one.sub hC.inv.isHermitian).eq
  have cv : frobNorm (1-C⁻¹) = Real.sqrt ((1-C⁻¹)*(1-C⁻¹)).trace := by
    unfold frobNorm; congr 1
    simp only [Matrix.trace,diag,Matrix.mul_apply,Real.norm_eq_abs,sq_abs]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji := congrFun (congrFun sym i) j
    change (1-C⁻¹) j i = (1-C⁻¹) i j at hji
    rw [hji,pow_two]
  refine ⟨hC,cv ▸ g2,?_⟩
  simp only [zero_sub, inv_one, Matrix.one_mulVec, neg_dotProduct,dotProduct_neg,neg_neg] at g1
  have hm : ‖(WithLp.toLp 2 m : EuclideanSpace ℝ (G n))‖^2 = m ⬝ᵥ m := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct,pow_two]
  rwa [←hm,Real.sqrt_sq (norm_nonneg _)] at g1
private lemma complex_op {n : ℕ} (θ : Pspace n) : opNorm θ.A ≤ 2*‖θ‖ := by
  have par := parameter_norm_sq θ
  have hlin : 0 ≤ ∑ i, ‖θ.b i‖^2 := by positivity
  have sqbd : (∑ i, ∑ j, ‖θ.A i j‖^2) ≤ (2*‖θ‖)^2 := by nlinarith [sq_nonneg ‖θ‖]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have row (i : Fin n) : ‖∑ j, θ.A i j * x j‖^2 ≤ (∑ j, ‖θ.A i j‖^2) * ∑ j, ‖x j‖^2 := by
    have h := norm_sum_le (Finset.univ : Finset (Fin n)) (fun j => θ.A i j*x j)
    simp only [norm_mul] at h
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ i, ‖∑ j, θ.A i j * x j‖^2 ≤ _
  exact (Finset.sum_le_sum fun i _ => row i).trans (by rw [←Finset.sum_mul]; gcongr)

private theorem small_from_seed {n : ℕ} (σ : State (Occupation (Fin n))) (m : G n → ℝ) (S : Mat n)
    (hg : IsGaussianState σ m S) (h : traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal (1/10000))
    (θ : Pspace n) (hX : quadMatrix θ = 1-(S+(1/2:ℝ) • 1)⁻¹)
    (hb : coords θ.b = (Real.sqrt 2)⁻¹ • ((S+(1/2:ℝ) • 1)⁻¹ *ᵥ m)) : ‖θ‖ ≤ 1/8 := by
  let C := S+(1/2:ℝ) • (1 : Mat n)
  obtain ⟨hc,hf,hm⟩ := measured_bounds σ m S hg (1/10000) (by norm_num) (by norm_num) h
  change frobNorm (1-C⁻¹) ≤ _ at hf
  change quadMatrix θ = 1-C⁻¹ at hX
  have hops : opNorm (1-C⁻¹) ≤ 1/50 := (BargmannChart.op_le_frob _).trans (by linarith only [hf])
  have hop1 : opNorm (1:Mat n) ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(WithLp.toLp 2 ((1 : Mat n) *ᵥ x.ofLp) : EuclideanSpace ℝ (G n))‖ ≤ _
    simp
  have hop : opNorm C⁻¹ ≤ 2 := by
    have hid : C⁻¹ = 1-(1-C⁻¹) := by abel
    have calc1 := norm_sub_le (1 : Mat n) (1-C⁻¹)
    change opNorm (1-(1-C⁻¹)) ≤ opNorm (1:Mat n) + opNorm (1-C⁻¹) at calc1
    rw [←hid] at calc1
    linarith
  let y : EuclideanSpace ℝ (G n) := WithLp.toLp 2 m
  have hv := C⁻¹.l2_opNorm_mulVec y
  change ‖(WithLp.toLp 2 (C⁻¹ *ᵥ m) : EuclideanSpace ℝ (G n))‖ ≤ opNorm C⁻¹ * ‖y‖ at hv
  have hbcalc : ‖(WithLp.toLp 2 (coords θ.b) : EuclideanSpace ℝ (G n))‖ ≤ 1/25 := by
    rw [hb]
    change ‖(Real.sqrt 2)⁻¹ • (WithLp.toLp 2 (C⁻¹ *ᵥ m) : EuclideanSpace ℝ (G n))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have sr : 1 ≤ Real.sqrt 2 := by norm_num
    have bi : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ sr
    calc _ ≤ 1 * (2*‖y‖) := by gcongr; exact hv.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
         _ ≤ _ := by change 1*(2*‖(WithLp.toLp 2 m : EuclideanSpace ℝ (G n))‖) ≤ _; linarith only [hm]
  have hsumb : (∑ i, ‖θ.b i‖^2) ≤ (1/25:ℝ)^2 := by
    have b2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/25)).mpr hbcalc
    rw [EuclideanSpace.real_norm_sq_eq] at b2
    simp_rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [coords,Fintype.sum_sum_type,pow_two,Finset.sum_add_distrib] using b2
  have hfθ : frobNorm (quadMatrix θ) ≤ 1/50 := by rw [hX]; linarith only [hf]
  have a2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1/50)).mpr hfθ
  change frobNorm (quadMatrix θ)^2 ≤ (1/50:ℝ)^2 at a2
  rw [BargmannChart.quad_frob] at a2
  have par := parameter_norm_sq θ
  nlinarith only [par,a2,hsumb,sq_nonneg (‖θ‖-1/8)]

end
end BargmannIdentification

namespace BargmannIdentification
open AgnGaussTomo BosonicLearn BosonicResources BargmannChart Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance GaussianAt)
open scoped Matrix ENNReal MatrixOrder
noncomputable section
private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun i := if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨j,k⟩; fin_cases k <;> rfl

private lemma grouped_gaussian {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hp : GaussianAt π.coefficients m V) :
    IsGaussianState π (m ∘ groupIdx) ((1 / 2 : ℝ) • grouped V) := by
  let e := groupEquiv n
  change GaussianAt π.coefficients (fun i => m (e (e.symm i)))
    (fun i j => 2 * ((1/2 : ℝ) * V (e (e.symm i)) (e (e.symm j))))
  simpa only [Equiv.apply_symm_apply, ← mul_assoc, one_div, mul_inv_cancel₀ (two_ne_zero' ℝ),
    one_mul] using hp

/-- Every sufficiently near-vacuum pure Gaussian is represented by the normalized
Bargmann vector in its physical parameter domain. -/
private theorem near_vacuum_inverse :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (n : ℕ) (σ : State (Occupation (Fin n))),
      σ ∈ OptGaussTomo.bosePure n → traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal ξ →
      ∃ θ : Pspace n, opNorm θ.A < 1 ∧ σ.coefficients = rankOne (psi θ) := by
  refine ⟨1/10000,by norm_num,?_⟩
  intro n σ hs near
  obtain ⟨⟨d,V,hv⟩,pure⟩ := hs
  let m := d ∘ groupIdx
  let S := (1/2:ℝ) • grouped V
  let C := S+(1/2:ℝ) • (1 : Mat n)
  let X := 1-C⁻¹
  let b := (√2)⁻¹ • (C⁻¹ *ᵥ m)
  have hg : IsGaussianState σ m S := grouped_gaussian σ d V hv
  obtain ⟨hc,hX,hΩ⟩ := inverse_cayley_pure_gaussian σ m S hg pure
  obtain ⟨θ,eqX,eqb⟩ := inverse_bargmann_parameters X b hX hΩ
  change quadMatrix θ = X at eqX
  change coords θ.b = b at eqb
  have hθ := small_from_seed σ m S hg near θ eqX eqb
  refine ⟨θ,(complex_op θ).trans_lt (by linarith),?_⟩
  obtain ⟨ρ,hρ,gr,_⟩ := realization_with_moments θ hθ
  change IsGaussianState ρ (√2 • ((1-quadMatrix θ)⁻¹ *ᵥ coords θ.b)) ((1-quadMatrix θ)⁻¹-(1/2:ℝ) • 1) at gr
  have det : IsUnit C.det := isUnit_iff_ne_zero.mpr hc.det_pos.ne'
  have Cback : (1-quadMatrix θ)⁻¹ = C := by
    rw [eqX,show 1-X = C⁻¹ by dsimp [X]; abel,Matrix.nonsing_inv_nonsing_inv _ det]
  rw [Cback, eqb] at gr
  have mback : √2 • (C *ᵥ b) = m := by
    dsimp only [b]
    rw [Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne',
      one_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv C det,Matrix.one_mulVec]
  rw [mback,show C-(1/2:ℝ) • 1=S from add_sub_cancel_right _ _] at gr
  exact (state_ext_characteristic σ ρ (fun i => (hg.2 i).trans (gr.2 i).symm)).trans hρ
end
end BargmannIdentification

open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open AgnGaussTomo BosonicLearn
open scoped ENNReal
theorem solution :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (n : ℕ) (σ : State (Occupation (Fin n))),
      σ ∈ OptGaussTomo.bosePure n → traceDist σ.coefficients (vacuum n) ≤ ENNReal.ofReal ξ →
      ∃ θ : Pspace n, opNorm θ.A < 1 ∧ σ.coefficients = rankOne (psi θ) := BargmannIdentification.near_vacuum_inverse
