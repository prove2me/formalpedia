-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_raw_covariance_budget
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:10:41.177034+00:00
-- url     : https://prove2.me/submissions/5e4ae6d3-6ea2-403f-83bd-112ade493a76

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_8d.hex_71.Def_DerivativeChainContinuation_Covariance
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_a5.hex_6b.Thm_DerivativeChainContinuation_covariance_moment_formula
import Theorems.hex_b0.hex_d8.Thm_DerivativeChainContinuation_derivative_covariance_rescaling
import Theorems.hex_03.hex_2b.Thm_DerivativeChainContinuation_schoenbergDeficit_product_nonneg
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_ce.hex_03.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_moments
import Theorems.hex_8f.hex_5a.Thm_DerivativeChainPrefixLaws_conditional_centered_moment
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
import Theorems.hex_99.hex_3e.Thm_DerivativeChainPrefixLaws_uniform_tower_conditional_area
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Matrix Polynomial
open scoped BigOperators

theorem roots_fin_product {n : ℕ} (a : Fin n → ℂ) :
    (∏ i, (X-C (a i))).roots = Finset.univ.val.map a := by
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map a)

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Matrix Polynomial
open scoped BigOperators

theorem product_rootVariance {n : ℕ} (a : Fin n → ℂ) :
    rootVariance (∏ i, (X-C (a i))) = secondMoment a := by
  simp only [rootVariance, roots_fin_product, natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_univ, Fintype.card_fin, Multiset.map_map, secondMoment]
  rfl

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Matrix Polynomial
open scoped BigOperators

theorem product_rootCovariance {n : ℕ} (a : Fin n → ℂ) :
    rootCovariance (∏ i, (X-C (a i))) = covariance a := by
  have hh : rootHolomorphicMoment (∏ i, (X-C (a i))) = holomorphicMoment a := by
    simp only [rootHolomorphicMoment, roots_fin_product, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin, Multiset.map_map, holomorphicMoment,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    change (∑ i, (a i)^2)/(n : ℂ) = (n : ℂ)⁻¹*(∑ i, (a i)^2)
    ring
  rw [covariance_moment_formula, rootCovariance, product_rootVariance, hh]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial
open scoped BigOperators

theorem complex_root_product_shift (n : ℕ) (a : Fin n → ℂ) (z : ℂ) :
    (∏ i,(X-C (a i-z)))=(∏ i,(X-C (a i))).comp (X+C z) := by
  simp only [Polynomial.prod_comp,sub_comp,X_comp,C_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub]
  ring

theorem monicDerivative_translate (p : Polynomial ℂ) (z : ℂ) :
    monicDerivative (p.comp (X+C z))=(monicDerivative p).comp (X+C z) := by
  simp [monicDerivative,Polynomial.natDegree_comp,derivative_comp,Polynomial.mul_comp]
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_row_centroid (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    complexCentroid (r h)=r 0 0 := by
  induction h with
  | zero => simp [complexCentroid]
  | succ h ih =>
    rw [uniform_step_centroid r h (hstep h (by omega)),ih (by omega)]

theorem uniform_step_monicDerivative (r : ComplexRootRows) (k : ℕ)
    (hstep : UniformPolynomialStep r k) :
    monicDerivative (complexRowProduct r (k+1))=complexRowProduct r k := by
  have hd : (complexRowProduct r (k+1)).natDegree=k+2 := by simp [complexRowProduct]
  have hn : (k+2:ℂ) ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  rw [monicDerivative,hd,hstep.1]
  push_cast
  rw [← mul_assoc,← C_mul,inv_mul_cancel₀ hn,map_one,one_mul]

theorem uniform_step_shifted_monicDerivative (r : ComplexRootRows) (k : ℕ)
    (hstep : UniformPolynomialStep r k) (u : ℂ) :
    monicDerivative (∏ i : Fin (k+2), (X-C (r (k+1) i-u)))=
      ∏ j : Fin (k+1), (X-C (r k j-u)) := by
  rw [complex_root_product_shift,monicDerivative_translate]
  change (monicDerivative (complexRowProduct r (k+1))).comp (X+C u)=_
  rw [uniform_step_monicDerivative r k hstep]
  exact (complex_root_product_shift (k+1) (r k) u).symm

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_row_sum (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    (∑ j : Fin (h+1), r h j)=(h+1:ℂ)*r 0 0 := by
  have hc := uniform_row_centroid r n hstep h hh
  have hn : (h+1:ℂ) ≠ 0 := by exact_mod_cast (show h+1 ≠ 0 by omega)
  have hs := (div_eq_iff hn).mp hc
  simpa only [mul_comm] using hs

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section

theorem centeredMomentMatrix_mixture {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (K : ι → κ → ℝ) (y : κ → ℂ) (u : ℂ) :
    centeredMomentMatrix (fun j => ∑ i,w i*K i j) y u=
      ∑ i,w i • centeredMomentMatrix (K i) y u := by
  simp only [centeredMomentMatrix,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem total_covariance_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (K : ι → κ → ℝ) (x : ι → ℂ) (y : κ → ℂ) (u : ℂ)
    (hKs : ∀ i,∑ j,K i j=1) (hKm : ∀ i,∑ j,(K i j:ℂ)*y j=x i) :
    centeredMomentMatrix (fun j => ∑ i,w i*K i j) y u=
      centeredMomentMatrix w x u+(∑ i,w i • conditionalCovariance K x y i) := by
  rw [centeredMomentMatrix_mixture]
  calc
    _ = ∑ i,w i • (vecMulVec (planarVector (x i-u)) (planarVector (x i-u))+
        centeredMomentMatrix (K i) y (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [conditional_centered_moment (K i) y (x i) u (hKs i) (hKm i)]
    _ = _ := by simp only [smul_add,Finset.sum_add_distrib,centeredMomentMatrix,conditionalCovariance]

theorem uniform_covariance_disintegration (k : ℕ)
    (K : Fin (k+1) → Fin (k+2) → ℝ) (x : Fin (k+1) → ℂ) (y : Fin (k+2) → ℂ)
    (hKs : ∀ i,∑ j,K i j=1) (hKm : ∀ i,∑ j,(K i j:ℂ)*y j=x i)
    (hKcol : ∀ j,(∑ i,(k+1:ℝ)⁻¹*K i j)=(k+2:ℝ)⁻¹) (u : ℂ) :
    (∑ i,(k+1:ℝ)⁻¹ • conditionalCovariance K x y i)=
      centeredMomentMatrix (fun _ : Fin (k+2) => (k+2:ℝ)⁻¹) y u-
        centeredMomentMatrix (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹) x u := by
  have H := total_covariance_identity (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹) K x y u hKs hKm
  have hf : (fun j => ∑ i,(k+1:ℝ)⁻¹*K i j)=(fun _ : Fin (k+2) => (k+2:ℝ)⁻¹) := by
    funext j
    exact hKcol j
  rw [hf] at H
  rw [H]
  abel

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_centeredMomentMatrix_eq_covariance {N : ℕ} (a : Fin N → ℂ) (u : ℂ) :
    centeredMomentMatrix (fun _ => (N:ℝ)⁻¹) a u=covariance (fun i => a i-u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centeredMomentMatrix,covariance,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      planarVector,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,pow_two,mul_assoc,mul_left_comm,mul_comm]

theorem uniform_centeredMomentMatrix_eq_rootCovariance {N : ℕ} (a : Fin N → ℂ) (u : ℂ) :
    centeredMomentMatrix (fun _ => (N:ℝ)⁻¹) a u=
      rootCovariance (∏ i, (X-C (a i-u))) := by
  rw [product_rootCovariance,uniform_centeredMomentMatrix_eq_covariance]

theorem uniform_covariance_rescaling (r : ComplexRootRows) (N n : ℕ)
    (hstep : ∀ k<N,UniformPolynomialStep r k) (hn : n+2 ≤ N) :
    ((n+2:ℝ)⁻¹ • centeredMomentMatrix (fun _ : Fin (n+3) => (n+3:ℝ)⁻¹) (r (n+2)) (r 0 0))-
      ((n+1:ℝ)⁻¹ • centeredMomentMatrix (fun _ : Fin (n+2) => (n+2:ℝ)⁻¹) (r (n+1)) (r 0 0))=
      (schoenbergDeficit (∏ i : Fin (n+3), (X-C (r (n+2) i-r 0 0)))/
        (2*(n+2)*(n+1):ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let p : Polynomial ℂ := ∏ i : Fin (n+3), (X-C (r (n+2) i-r 0 0))
  have hp : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.natDegree=n+3 := by
    simpa only [p,Finset.card_univ,Fintype.card_fin] using
      natDegree_finsetProd_X_sub_C_eq_card Finset.univ (fun i : Fin (n+3) => r (n+2) i-r 0 0)
  have hc : p.roots.sum=0 := by
    simp only [p,roots_fin_product]
    change (∑ i : Fin (n+3),(r (n+2) i-r 0 0))=0
    rw [Finset.sum_sub_distrib,uniform_row_sum r N hstep (n+2) hn]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have H := derivative_covariance_rescaling p hp n hd hc
  rw [uniform_step_shifted_monicDerivative r (n+1) (hstep _ (by omega)) (r 0 0)] at H
  have hpCov := uniform_centeredMomentMatrix_eq_rootCovariance (r (n+2)) (r 0 0)
  have hqCov := uniform_centeredMomentMatrix_eq_rootCovariance (r (n+1)) (r 0 0)
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc] at hpCov hqCov
  rw [hpCov,hqCov]
  exact H

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_shifted_roots_sum (r : ComplexRootRows) (N k : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hk : k ≤ N) :
    (∑ i : Fin (k+1),(r k i-r 0 0))=0 := by
  rw [Finset.sum_sub_distrib,uniform_row_sum r N hstep k hk]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem uniform_rescaled_covariance_step (r : ComplexRootRows) (N n : ℕ)
    (hstep : ∀ k<N,UniformPolynomialStep r k) (hn : n+2 ≤ N) :
    ∃ δ : ℝ,0 ≤ δ ∧
      (n+2:ℝ)⁻¹ • uniformRowCovariance r (n+2)-
        (n+1:ℝ)⁻¹ • uniformRowCovariance r (n+1)=δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hδ := schoenbergDeficit_product_nonneg (n := n+3) (by omega)
    (fun i : Fin (n+3) => r (n+2) i-r 0 0) (uniform_shifted_roots_sum r N (n+2) hstep hn)
  refine ⟨schoenbergDeficit (∏ i : Fin (n+3),(X-C (r (n+2) i-r 0 0)))/(2*(n+2)*(n+1):ℝ),
    div_nonneg hδ (by positivity),?_⟩
  have H := uniform_covariance_rescaling r N n hstep hn
  norm_num only [uniformRowCovariance,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_succ,add_assoc] at H ⊢
  exact H

theorem rescaled_isotropic_sequence (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (hs : ∀ j,j+2 ≤ n → ∃ δ : ℝ,0 ≤ δ ∧
      (j+2:ℝ)⁻¹ • M (j+2)-(j+1:ℝ)⁻¹ • M (j+1)=δ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℝ,0 ≤ t ∧ (k:ℝ)⁻¹ • M k=M 1+t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨0,le_rfl,by simp⟩
    | succ j =>
      obtain ⟨t,ht,hprev⟩ := ih (by omega) (by omega)
      obtain ⟨δ,hδ,hnext⟩ := hs j (by omega)
      refine ⟨t+δ,add_nonneg ht hδ,?_⟩
      norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_succ,add_assoc] at hnext hprev ⊢
      rw [sub_eq_iff_eq_add] at hnext
      rw [hnext,hprev,add_smul]
      abel

theorem uniform_covariance_affine_ray (r : ComplexRootRows) (N k : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hk : 1 ≤ k) (hkn : k ≤ N) :
    ∃ s : ℝ,0 ≤ s ∧ uniformRowCovariance r k=
      (k:ℝ) • uniformRowCovariance r 1+s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨t,ht,hres⟩ := rescaled_isotropic_sequence (uniformRowCovariance r) N
    (fun j hj => uniform_rescaled_covariance_step r N j hstep hj) k hk hkn
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (k:ℝ) • A) hres
  simp only [smul_smul,mul_inv_cancel₀ hkR,one_smul,smul_add] at H
  exact ⟨(k:ℝ)*t,mul_nonneg (Nat.cast_nonneg _) ht,H⟩

theorem uniform_quadratic_covariance_rank_one (r : ComplexRootRows) (N : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hn : 1 ≤ N) :
    uniformRowCovariance r 1=vecMulVec (planarVector (r 1 0-r 0 0)) (planarVector (r 1 0-r 0 0)) := by
  have Hsum := uniform_row_sum r N hstep 1 hn
  norm_num only [Nat.cast_one] at Hsum
  have hs : (∑ j : Fin 2,r 1 j)=2*r 0 0 := Hsum
  rw [Fin.sum_univ_two] at hs
  have hneg : r 1 1-r 0 0=-(r 1 0-r 0 0) := by linear_combination hs
  have hvec : planarVector (r 1 1-r 0 0)=-planarVector (r 1 0-r 0 0) := by
    rw [hneg]
    ext i
    fin_cases i <;> simp [planarVector]
  unfold uniformRowCovariance centeredMomentMatrix
  rw [Fin.sum_univ_two,hvec]
  ext i j
  norm_num [Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.neg_apply]
  ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem planar_rank_one_frame (d : ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,U.transpose*U=1 ∧ U*U.transpose=1 ∧
      U.transpose*vecMulVec (planarVector d) (planarVector d)*U=diagonal ![‖d‖^2,0] := by
  by_cases hd : d=0
  · subst d
    refine ⟨1,by simp,by simp,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planarVector,Matrix.vecMulVec_apply,Matrix.diagonal_apply]
  let ρ := ‖d‖
  have hρ : ρ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hnorm : ρ^2=d.re^2+d.im^2 := by
    dsimp [ρ]
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![d.re/ρ,-d.im/ρ;d.im/ρ,d.re/ρ]
  have hL : U.transpose*U=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hρ] <;> nlinarith [hnorm]
  have hR : U*U.transpose=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hρ] <;> nlinarith [hnorm]
  have hv : U.transpose*ᵥplanarVector d=![ρ,0] := by
    ext i
    fin_cases i <;> simp [U,Matrix.mulVec,Fin.sum_univ_two,planarVector] <;>
      field_simp [hρ] <;> nlinarith [hnorm]
  have hright : (planarVector d) ᵥ* U=U.transpose*ᵥplanarVector d := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose U.transpose (planarVector d)
  refine ⟨U,hL,hR,?_⟩
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hright,hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply,Matrix.diagonal_apply,ρ,pow_two]

theorem uniform_common_covariance_frame (r : ComplexRootRows) (N : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hn : 1 ≤ N) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,U.transpose*U=1 ∧ U*U.transpose=1 ∧
      ∀ k,1 ≤ k → k ≤ N → ∃ s : ℝ,0 ≤ s ∧
        U.transpose*uniformRowCovariance r k*U=
          diagonal ![(k:ℝ)*‖r 1 0-r 0 0‖^2+s,s] := by
  obtain ⟨U,hL,hR,hframe⟩ := planar_rank_one_frame (r 1 0-r 0 0)
  refine ⟨U,hL,hR,?_⟩
  intro k hk hkn
  obtain ⟨s,hs,hrow⟩ := uniform_covariance_affine_ray r N k hstep hk hkn
  refine ⟨s,hs,?_⟩
  rw [hrow,uniform_quadratic_covariance_rank_one r N hstep hn]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hframe,Matrix.mul_one,hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply]


theorem uniform_row_covariance_zero (r : ComplexRootRows) : uniformRowCovariance r 0=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uniformRowCovariance,centeredMomentMatrix,planarVector]

theorem actual_source_common_covariance_frame (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (U : Matrix (Fin 2) (Fin 2) ℝ),
      r n=a ∧ (∀ j<n,UniformPolynomialStep r j) ∧ r 0 0=complexCentroid a ∧
      U.transpose*U=1 ∧ U*U.transpose=1 ∧
      ∀ k≤n,∃ s : ℝ,0 ≤ s ∧
        U.transpose*uniformRowCovariance r k*U=
          diagonal ![(k:ℝ)*‖r 1 0-r 0 0‖^2+s,s] := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  have hcent : r 0 0=complexCentroid a := by
    have H := uniform_row_centroid r n hstep n le_rfl
    rw [htop] at H
    exact H.symm
  by_cases hn : n=0
  · subst n
    refine ⟨r,1,htop,hstep,hcent,by simp,by simp,?_⟩
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    exact ⟨0,le_rfl,by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uniform_row_covariance_zero,Matrix.diagonal_apply]⟩
  obtain ⟨U,hL,hR,hframe⟩ := uniform_common_covariance_frame r n hstep (by omega)
  refine ⟨r,U,htop,hstep,hcent,hL,hR,?_⟩
  intro k hk
  by_cases hk0 : k=0
  · subst k
    exact ⟨0,le_rfl,by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uniform_row_covariance_zero,Matrix.diagonal_apply]⟩
  exact hframe k (by omega) hk

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem centeredMomentMatrix_trace {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    centeredMomentMatrix w z u 0 0+centeredMomentMatrix w z u 1 1=
      ∑ i,w i*‖z i-u‖^2 := by
  simp only [centeredMomentMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  change (∑ i,w i*((z i-u).re*(z i-u).re))+(∑ i,w i*((z i-u).im*(z i-u).im))=_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem orthogonal_conjugate_trace (U A : Matrix (Fin 2) (Fin 2) ℝ) (hR : U*U.transpose=1) :
    (U.transpose*A*U).trace=A.trace := by
  rw [Matrix.trace_mul_cycle,hR,one_mul]

theorem orthogonal_conjugate_det (U A : Matrix (Fin 2) (Fin 2) ℝ) (hL : U.transpose*U=1) :
    (U.transpose*A*U).det=A.det := by
  have hd : U.det*U.det=1 := by
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using congrArg Matrix.det hL
  simp only [Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = (U.det*U.det)*A.det := by ring
    _ = _ := by rw [hd,one_mul]

theorem centered_minor_value_of_frame {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (ℓ s : ℝ) (hℓ : 0 ≤ ℓ) (hL : U.transpose*U=1) (hR : U*U.transpose=1)
    (hframe : U.transpose*centeredMomentMatrix w z u*U=diagonal ![ℓ+s,s]) :
    ((∑ i,w i*‖z i-u‖^2)-‖∑ i,(w i:ℂ)*(z i-u)^2‖)/2=s := by
  have ht := congrArg Matrix.trace hframe
  rw [orthogonal_conjugate_trace U _ hR] at ht
  simp only [Matrix.trace,Fin.sum_univ_two] at ht
  change centeredMomentMatrix w z u 0 0+centeredMomentMatrix w z u 1 1=(ℓ+s)+s at ht
  rw [centeredMomentMatrix_trace] at ht
  norm_num at ht
  have hd := congrArg Matrix.det hframe
  rw [orthogonal_conjugate_det U _ hL,centeredMomentMatrix_det_moments] at hd
  norm_num [Matrix.det_fin_two] at hd
  have htr : (∑ i,w i*‖z i-u‖^2)=ℓ+2*s := by linarith
  rw [htr] at hd
  have hnorm : ‖∑ i,(w i:ℂ)*(z i-u)^2‖=ℓ :=
    (sq_eq_sq₀ (norm_nonneg _) hℓ).mp (by nlinarith [hd])
  rw [htr,hnorm]
  ring

theorem conjugated_centered_moment_entry {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (U : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2) :
    (U.transpose*centeredMomentMatrix w z u*U) q q=
      ∑ i,w i*(∑ p : Fin 2,U p q*planarVector (z i-u) p)^2 := by
  simp only [centeredMomentMatrix,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hr : (planarVector (z i-u)) ᵥ* U=U.transpose*ᵥplanarVector (z i-u) := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose U.transpose (planarVector (z i-u))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hr]
  simp only [Matrix.vecMulVec_apply,Matrix.mulVec,Matrix.transpose_apply,dotProduct,pow_two]

theorem uniform_conditional_direction_step (r : ComplexRootRows) (k : ℕ)
    (K : Fin (k+1) → Fin (k+2) → ℝ)
    (hKs : ∀ i,∑ j,K i j=1) (hKm : ∀ i,∑ j,(K i j:ℂ)*r (k+1) j=r k i)
    (hKcol : ∀ j,(∑ i,(k+1:ℝ)⁻¹*K i j)=(k+2:ℝ)⁻¹)
    (U : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2) :
    (∑ i,(k+1:ℝ)⁻¹*(∑ j,K i j*(∑ p : Fin 2,U p q*planarVector (r (k+1) j-r k i) p)^2))=
      (U.transpose*uniformRowCovariance r (k+1)*U) q q-
        (U.transpose*uniformRowCovariance r k*U) q q := by
  have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (U.transpose*A*U) q q)
    (uniform_covariance_disintegration k K (r k) (r (k+1)) hKs hKm hKcol (r 0 0))
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,
    conditionalCovariance,conjugated_centered_moment_entry] at H
  have hc : (((k+1:ℕ):ℝ)+1)=(k+2:ℝ) := by push_cast; ring
  simpa only [uniformRowCovariance,hc,conjugated_centered_moment_entry,Finset.mul_sum] using H

theorem uniform_transverse_step_nonneg (r : ComplexRootRows) (k : ℕ)
    (hstep : UniformPolynomialStep r k) (U : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2) :
    (U.transpose*uniformRowCovariance r k*U) q q ≤
      (U.transpose*uniformRowCovariance r (k+1)*U) q q := by
  obtain ⟨hder,K,hK,hKs,hKm,hcol⟩ := hstep
  have H := uniform_conditional_direction_step r k K hKs hKm hcol U q
  have hnonneg : 0 ≤ ∑ i,(k+1:ℝ)⁻¹*(∑ j,K i j*
      (∑ p : Fin 2,U p q*planarVector (r (k+1) j-r k i) p)^2) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hK i j) (sq_nonneg _))
  rw [H] at hnonneg
  exact sub_nonneg.mp hnonneg

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_source_transverse_budget (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (U : Matrix (Fin 2) (Fin 2) ℝ)
      (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ),
      r n=a ∧ (∀ j<n,UniformPolynomialStep r j) ∧ r 0 0=complexCentroid a ∧
      U.transpose*U=1 ∧ U*U.transpose=1 ∧
      (∀ k≤n,∃ s : ℝ,0 ≤ s ∧ U.transpose*uniformRowCovariance r k*U=
        diagonal ![(k:ℝ)*‖r 1 0-r 0 0‖^2+s,s]) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ k<n,(U.transpose*uniformRowCovariance r k*U) 1 1 ≤
        (U.transpose*uniformRowCovariance r (k+1)*U) 1 1) ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*(∑ j,K k i j*
        (∑ p : Fin 2,U p 1*planarVector (r (k+1) j-r k i) p)^2))=
        ((∑ j : Fin (n+1),(n+1:ℝ)⁻¹*‖a j-complexCentroid a‖^2)-
          ‖∑ j : Fin (n+1),(((n+1:ℝ)⁻¹:ℝ):ℂ)*(a j-complexCentroid a)^2‖)/2 ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*
        matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  obtain ⟨r,U,htop,hstep,hcent,hL,hR,hframe⟩ := actual_source_common_covariance_frame n a
  obtain ⟨K,hK,harea⟩ := uniform_tower_conditional_area r n hstep
  let T : ℕ → ℝ := fun k => (U.transpose*uniformRowCovariance r k*U) 1 1
  have hT0 : T 0=0 := by simp [T,uniform_row_covariance_zero]
  obtain ⟨s,hs,hdiag⟩ := hframe n le_rfl
  have hTs : T n=s := by
    have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hdiag
    norm_num at H
    exact H
  have hbeta := centered_minor_value_of_frame (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹)
    (r n) (r 0 0) U ((n:ℝ)*‖r 1 0-r 0 0‖^2) s (by positivity) hL hR hdiag
  have hsum : (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*(∑ j,K k i j*
      (∑ p : Fin 2,U p 1*planarVector (r (k+1) j-r k i) p)^2))=T n := by
    calc
      _ = ∑ k ∈ Finset.range n,(T (k+1)-T k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact uniform_conditional_direction_step r k (K k) (hK k (Finset.mem_range.mp hk)).2.1
          (hK k (Finset.mem_range.mp hk)).2.2.1 (hK k (Finset.mem_range.mp hk)).2.2.2 U 1
      _ = T n := by rw [Finset.sum_range_sub,hT0,sub_zero]
  refine ⟨r,U,K,htop,hstep,hcent,hL,hR,hframe,hK,?_,?_,?_⟩
  · intro k hk
    exact uniform_transverse_step_nonneg r k (hstep k hk) U 1
  · rw [hsum,hTs]
    symm
    simpa only [htop,hcent] using hbeta
  · simpa only [htop,hcent] using harea

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem covariance_holomorphic_re {n : ℕ} (a : Fin n → ℂ) :
    (holomorphicMoment a).re=covariance a 0 0-covariance a 1 1 := by
  rw [covariance_moment_formula]
  norm_num
  ring

theorem covariance_holomorphic_im {n : ℕ} (a : Fin n → ℂ) :
    (holomorphicMoment a).im=2*covariance a 0 1 := by
  rw [covariance_moment_formula]
  norm_num
  ring

theorem uniform_row_covariance_eq_covariance (r : ComplexRootRows) (k : ℕ) :
    uniformRowCovariance r k=covariance (fun i => r k i-r 0 0) := by
  unfold uniformRowCovariance
  have H := uniform_centeredMomentMatrix_eq_covariance (r k) (r 0 0)
  norm_num only [Nat.cast_add,Nat.cast_one] at H
  exact H

theorem uniform_holomorphic_re (r : ComplexRootRows) (k : ℕ) :
    (holomorphicMoment (fun i => r k i-r 0 0)).re=
      uniformRowCovariance r k 0 0-uniformRowCovariance r k 1 1 := by
  simpa only [uniform_row_covariance_eq_covariance] using covariance_holomorphic_re (fun i => r k i-r 0 0)

theorem uniform_holomorphic_im (r : ComplexRootRows) (k : ℕ) :
    (holomorphicMoment (fun i => r k i-r 0 0)).im=2*uniformRowCovariance r k 0 1 := by
  simpa only [uniform_row_covariance_eq_covariance] using covariance_holomorphic_im (fun i => r k i-r 0 0)

theorem uniform_holomorphic_profile (r : ComplexRootRows) (N k : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hk : k ≤ N) :
    holomorphicMoment (fun i => r k i-r 0 0)=
      (k:ℂ)*holomorphicMoment (fun i => r 1 i-r 0 0) := by
  by_cases hk0 : k=0
  · subst k
    simp [holomorphicMoment]
  obtain ⟨s,hs,hrow⟩ := uniform_covariance_affine_ray r N k hstep (by omega) hk
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hrow
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hrow
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hrow
  norm_num [Matrix.smul_apply,Matrix.add_apply] at h00 h11 h01
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    rw [uniform_holomorphic_re,uniform_holomorphic_re]
    linear_combination h00-h11
  · simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    rw [uniform_holomorphic_im,uniform_holomorphic_im]
    linear_combination 2*h01

theorem uniform_quadratic_holomorphic (r : ComplexRootRows) (N : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hN : 1 ≤ N) :
    holomorphicMoment (fun i => r 1 i-r 0 0)=(r 1 0-r 0 0)^2 := by
  have Hsum := uniform_shifted_roots_sum r N 1 hstep hN
  have hs : (∑ i : Fin 2,(r 1 i-r 0 0))=0 := Hsum
  rw [Fin.sum_univ_two] at hs
  have hneg : r 1 1-r 0 0=-(r 1 0-r 0 0) := by linear_combination hs
  unfold holomorphicMoment
  rw [Fin.sum_univ_two]
  dsimp only
  rw [hneg]
  norm_num
  ring

theorem uniform_holomorphic_norm_profile (r : ComplexRootRows) (N k : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hk : k ≤ N) :
    ‖holomorphicMoment (fun i => r k i-r 0 0)‖=(k:ℝ)*‖r 1 0-r 0 0‖^2 := by
  rw [uniform_holomorphic_profile r N k hstep hk]
  by_cases hk0 : k=0
  · subst k; simp
  rw [uniform_quadratic_holomorphic r N hstep (by omega)]
  simp [norm_mul,norm_pow]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_source_raw_covariance_budget (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (U : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (b : ℕ → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧ r 0 0=complexCentroid a ∧
      U.transpose*U=1 ∧ U*U.transpose=1 ∧ c=‖r 1 0-r 0 0‖^2 ∧ 0 ≤ c ∧
      (0<n → c=‖holomorphicMoment (fun i => a i-complexCentroid a)‖/(n:ℝ)) ∧
      (∀ k≤n,∃ s : ℝ,0 ≤ s ∧ U.transpose*uniformRowCovariance r k*U=
        diagonal ![(k:ℝ)*c+s,s]) ∧
      (∀ k<n,0 ≤ b k ∧ U.transpose*(uniformRowCovariance r (k+1)-uniformRowCovariance r k)*U=
        diagonal ![c+b k,b k]) ∧
      (∑ k ∈ Finset.range n,b k)=
        ((∑ j : Fin (n+1),(n+1:ℝ)⁻¹*‖a j-complexCentroid a‖^2)-
          ‖∑ j : Fin (n+1),(((n+1:ℝ)⁻¹:ℝ):ℂ)*(a j-complexCentroid a)^2‖)/2 := by
  obtain ⟨r,U,K,htop,hstep,hcent,hL,hR,hframe,hK,hmono,hbudget,harea⟩ := actual_source_transverse_budget n a
  let c := ‖r 1 0-r 0 0‖^2
  let b : ℕ → ℝ := fun k => (U.transpose*uniformRowCovariance r (k+1)*U) 1 1-
    (U.transpose*uniformRowCovariance r k*U) 1 1
  refine ⟨r,U,c,b,htop,hstep,hcent,hL,hR,rfl,by positivity,?_,hframe,?_,?_⟩
  · intro hn
    have hnorm := uniform_holomorphic_norm_profile r n n hstep le_rfl
    have H : ‖holomorphicMoment (fun i => a i-complexCentroid a)‖=(n:ℝ)*c := by
      simpa only [htop,hcent,c] using hnorm
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    rw [H]
    field_simp [hnR]
  · intro k hk
    refine ⟨sub_nonneg.mpr (hmono k hk),?_⟩
    obtain ⟨sp,hsp0,hsp⟩ := hframe (k+1) (by omega)
    obtain ⟨sc,hsc0,hsc⟩ := hframe k (by omega)
    have hb : b k=sp-sc := by
      dsimp [b]
      rw [hsp,hsc]
      norm_num
    rw [Matrix.mul_sub,Matrix.sub_mul,hsp,hsc,hb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sub_apply,Matrix.diagonal_apply,Nat.cast_add,Nat.cast_one,c] <;> ring
  · calc
      _ = ∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*(∑ j,K k i j*
          (∑ p : Fin 2,U p 1*planarVector (r (k+1) j-r k i) p)^2) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (uniform_conditional_direction_step r k (K k) (hK k (Finset.mem_range.mp hk)).2.1
          (hK k (Finset.mem_range.mp hk)).2.2.1 (hK k (Finset.mem_range.mp hk)).2.2.2 U 1).symm
      _ = _ := hbudget

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (U : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (b : ℕ → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧ r 0 0=complexCentroid a ∧
      U.transpose*U=1 ∧ U*U.transpose=1 ∧ c=‖r 1 0-r 0 0‖^2 ∧ 0 ≤ c ∧
      (0<n → c=‖holomorphicMoment (fun i => a i-complexCentroid a)‖/(n:ℝ)) ∧
      (∀ k≤n,∃ s : ℝ,0 ≤ s ∧ U.transpose*uniformRowCovariance r k*U=
        diagonal ![(k:ℝ)*c+s,s]) ∧
      (∀ k<n,0 ≤ b k ∧ U.transpose*(uniformRowCovariance r (k+1)-uniformRowCovariance r k)*U=
        diagonal ![c+b k,b k]) ∧
      (∑ k ∈ Finset.range n,b k)=
        ((∑ j : Fin (n+1),(n+1:ℝ)⁻¹*‖a j-complexCentroid a‖^2)-
          ‖∑ j : Fin (n+1),(((n+1:ℝ)⁻¹:ℝ):ℂ)*(a j-complexCentroid a)^2‖)/2 := by
  exact DerivativeChainPrefixLaws.actual_source_raw_covariance_budget n a
