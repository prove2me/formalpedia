-- Prove2me | solution 1 for DerivativeChainPrefixLaws.centered_schoenberg_zero_iff_line
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:39:26.156983+00:00
-- url     : https://prove2.me/submissions/2128c1eb-26e0-4c80-a78b-a804faf7ae76

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_8d.hex_71.Def_DerivativeChainContinuation_Covariance
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
import Definitions.hex_4c.hex_da.Def_DerivativeChainContinuation_RealTransportGeneral
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_91.hex_01.Thm_DerivativeChainContinuation_compression_determinant_bound
import Theorems.hex_a5.hex_6b.Thm_DerivativeChainContinuation_covariance_moment_formula
import Theorems.hex_b0.hex_d8.Thm_DerivativeChainContinuation_derivative_covariance_rescaling
import Theorems.hex_03.hex_2b.Thm_DerivativeChainContinuation_schoenbergDeficit_product_nonneg
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_ce.hex_03.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_moments
import Theorems.hex_aa.hex_e1.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_pair_sum
import Theorems.hex_8f.hex_5a.Thm_DerivativeChainPrefixLaws_conditional_centered_moment
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open scoped BigOperators

theorem secondMoment_nonneg {n : ℕ} (a : Fin n → ℂ) : 0 ≤ secondMoment a := by
  unfold secondMoment
  exact div_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem covariance_det {n : ℕ} (a : Fin n → ℂ) :
    (covariance a).det = (secondMoment a ^ 2 - Complex.normSq (holomorphicMoment a))/4 := by
  rw [covariance_moment_formula, Matrix.det_fin_two]
  simp [Complex.normSq_apply]
  ring

theorem holomorphicMoment_norm_le {n : ℕ} (a : Fin n → ℂ) :
    ‖holomorphicMoment a‖ ≤ secondMoment a := by
  unfold holomorphicMoment secondMoment
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (n : ℝ)⁻¹ * ‖∑ i, (a i)^2‖ ≤ (n : ℝ)⁻¹ * ∑ i, ‖(a i)^2‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (∑ i, Complex.normSq (a i)) / n := by
      simp only [norm_pow, Complex.normSq_eq_norm_sq]
      ring

theorem covariance_det_nonneg {n : ℕ} (a : Fin n → ℂ) : 0 ≤ (covariance a).det := by
  rw [covariance_det, Complex.normSq_eq_norm_sq]
  have h := holomorphicMoment_norm_le a
  have hV := secondMoment_nonneg a
  have hH := norm_nonneg (holomorphicMoment a)
  nlinarith

end DerivativeChainContinuation

end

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
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem complexCentroid_affine {n : ℕ} (a : Fin (n+1) → ℝ) (o c : ℂ) :
    complexCentroid (fun i => o+c*(a i : ℂ))=o+c*(realCentroid a : ℂ) := by
  have hn : (n+1 : ℂ)≠0 := by exact_mod_cast (show n+1≠0 by omega)
  simp [complexCentroid,realCentroid,Finset.sum_add_distrib,←Finset.mul_sum]
  field_simp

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
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section

theorem centeredMomentMatrix_complex_moments {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    centeredMomentMatrix w z u =
      !![((∑ i,w i*‖z i-u‖^2)+(∑ i,(w i:ℂ)*(z i-u)^2).re)/2,
          (∑ i,(w i:ℂ)*(z i-u)^2).im/2;
         (∑ i,(w i:ℂ)*(z i-u)^2).im/2,
          ((∑ i,w i*‖z i-u‖^2)-(∑ i,(w i:ℂ)*(z i-u)^2).re)/2] := by
  let A := ∑ i,w i*(z i-u).re^2
  let B := ∑ i,w i*(z i-u).re*(z i-u).im
  let C := ∑ i,w i*(z i-u).im^2
  have hV : (∑ i,w i*‖z i-u‖^2)=A+C := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have hR : (∑ i,(w i:ℂ)*(z i-u)^2).re=A-C := by
    simp only [Complex.re_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    ring
  have hI : (∑ i,(w i:ℂ)*(z i-u)^2).im=2*B := by
    simp only [Complex.im_sum,B,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,zero_add]
    ring
  have hM : centeredMomentMatrix w z u=!![A,B;B,C] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centeredMomentMatrix,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
        planarVector,A,B,C,pow_two,mul_assoc,mul_comm]
  rw [hM,hV,hR,hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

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

theorem orthogonal_conjugate_det (U A : Matrix (Fin 2) (Fin 2) ℝ) (hL : U.transpose*U=1) :
    (U.transpose*A*U).det=A.det := by
  have hd : U.det*U.det=1 := by
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using congrArg Matrix.det hL
  simp only [Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = (U.det*U.det)*A.det := by ring
    _ = _ := by rw [hd,one_mul]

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
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section


theorem finite_holomorphic_moment_norm_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    ‖∑ i,(w i:ℂ)*(z i-u)^2‖ ≤ ∑ i,w i*‖z i-u‖^2 := by
  calc
    _ ≤ ∑ i,‖(w i:ℂ)*(z i-u)^2‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]

theorem momentTransverseVariance_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    0 ≤ momentTransverseVariance w z u :=
  div_nonneg (sub_nonneg.mpr (finite_holomorphic_moment_norm_le w z u hw)) (by norm_num)

theorem momentTransverseVariance_le_area {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    momentTransverseVariance w z u ≤ matrixArea (centeredMomentMatrix w z u) := by
  have H := finite_holomorphic_moment_norm_le w z u hw
  have hp := mul_nonneg (norm_nonneg (∑ i,(w i:ℂ)*(z i-u)^2)) (sub_nonneg.mpr H)
  unfold momentTransverseVariance matrixArea
  rw [centeredMomentMatrix_det_moments]
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem finite_covariance_principal_frame {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hw : ∀ i,0 ≤ w i) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,U.transpose*U=1 ∧ U*U.transpose=1 ∧
      U.transpose*centeredMomentMatrix w z u*U=
        diagonal ![‖∑ i,(w i:ℂ)*(z i-u)^2‖+momentTransverseVariance w z u,momentTransverseVariance w z u] ∧
      0 ≤ momentTransverseVariance w z u ∧
      momentTransverseVariance w z u ≤ matrixArea (centeredMomentMatrix w z u) ∧
      ∀ v : Fin 2 → ℝ,v ⬝ᵥ v=1 →
        momentTransverseVariance w z u ≤ v ⬝ᵥ (centeredMomentMatrix w z u*ᵥv) := by
  let H : ℂ := ∑ i,(w i:ℂ)*(z i-u)^2
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq H zero_lt_two
  have hnorm : ‖d‖^2=‖H‖ := by rw [← norm_pow,hd]
  have hcoord : d.re^2+d.im^2=‖H‖ := by
    have HH := hnorm
    rw [Complex.sq_norm,Complex.normSq_apply] at HH
    nlinarith
  have hre := congrArg Complex.re hd
  have him := congrArg Complex.im hd
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at hre him
  simp only [H,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hre him
  dsimp only [H] at hcoord
  have hM : centeredMomentMatrix w z u=vecMulVec (planarVector d) (planarVector d)+
      momentTransverseVariance w z u • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [centeredMomentMatrix_complex_moments]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,planarVector,momentTransverseVariance] <;>
      nlinarith [hre,him,hcoord]
  obtain ⟨U,hL,hR,hframe⟩ := planar_rank_one_frame d
  refine ⟨U,hL,hR,?_,momentTransverseVariance_nonneg w z u hw,
    momentTransverseVariance_le_area w z u hw,?_⟩
  · rw [hM]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hframe,Matrix.mul_one,hL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply,H,← hnorm]
  · intro v hv
    have hpos : (centeredMomentMatrix w z u-momentTransverseVariance w z u •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
      rw [hM,add_sub_cancel_right]
      simpa using Matrix.posSemidef_vecMulVec_self_star (planarVector d)
    have HH := hpos.dotProduct_mulVec_nonneg v
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,hv,mul_one] at HH
    exact sub_nonneg.mp HH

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

theorem positive_weight_zero_determinant_line {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) (hW : ∀ i,0 < w i)
    (hdet : (centeredMomentMatrix w z u).det=0) :
    ∃ c : ℂ,c ≠ 0 ∧ ∃ x : ι → ℝ,∀ i,z i=u+c*(x i:ℂ) := by
  obtain ⟨U,hL,hR,hframe,hβ,hbound,hmin⟩ := finite_covariance_principal_frame w z u (fun i => (hW i).le)
  have harea : matrixArea (centeredMomentMatrix w z u)=0 := by
    rw [matrixArea,hdet,Real.sqrt_zero]
  have hzero : momentTransverseVariance w z u=0 := by rw [harea] at hbound; exact le_antisymm hbound hβ
  have hsum : (∑ i,w i*(U 0 1*(z i-u).re+U 1 1*(z i-u).im)^2)=0 := by
    have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hframe
    rw [conjugated_centered_moment_entry] at H
    simpa [hzero,Fin.sum_univ_two,planarVector] using H
  have hproj (i : ι) : U 0 1*(z i-u).re+U 1 1*(z i-u).im=0 := by
    have H : w i*(U 0 1*(z i-u).re+U 1 1*(z i-u).im)^2 ≤
        ∑ j,w j*(U 0 1*(z j-u).re+U 1 1*(z j-u).im)^2 := Finset.single_le_sum (s := (Finset.univ : Finset (ι)))
      (fun j _ => mul_nonneg (hW j).le (sq_nonneg (U 0 1*(z j-u).re+U 1 1*(z j-u).im))) (Finset.mem_univ i)
    rw [hsum] at H
    have hwpos : 0 < w i := hW i
    have hsquare : (U 0 1*(z i-u).re+U 1 1*(z i-u).im)^2 ≤ 0 :=
      (mul_le_mul_iff_of_pos_left hwpos).mp (by simpa only [mul_zero] using H)
    nlinarith [sq_nonneg (U 0 1*(z i-u).re+U 1 1*(z i-u).im)]
  simp only [Complex.sub_re,Complex.sub_im] at hproj
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hR
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hR
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hR
  have hcol := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hL
  norm_num [Matrix.mul_apply,Fin.sum_univ_two] at h00 h11 h01 hcol
  let c : ℂ := ⟨U 0 0,U 1 0⟩
  have hc : c ≠ 0 := by
    intro H
    have hr : U 0 0=0 := by simpa [c] using congrArg Complex.re H
    have hi : U 1 0=0 := by simpa [c] using congrArg Complex.im H
    rw [hr,hi] at hcol
    norm_num at hcol
  let x : ι → ℝ := fun i => U 0 0*(z i-u).re+U 1 0*(z i-u).im
  refine ⟨c,hc,x,?_⟩
  intro i
  have he : z i-u=c*(x i:ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      change (z i-u).re=U 0 0*x i
      dsimp [x]
      linear_combination -((z i).re-u.re)*h00-((z i).im-u.im)*h01+U 0 1*(hproj i)
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
      change (z i-u).im=U 1 0*x i
      dsimp [x]
      linear_combination -((z i).re-u.re)*h01-((z i).im-u.im)*h11+U 1 1*(hproj i)
  linear_combination he


theorem zero_determinant_source_covariance_collinear (n : ℕ) (a : Fin (n+1) → ℂ)
    (hdet : (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0) :
    OnComplexLine a := by
  obtain ⟨c,hc,x,hx⟩ := positive_weight_zero_determinant_line
    (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a) (fun _ => by positivity) hdet
  exact ⟨complexCentroid a,c,hc,x,hx⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem collinear_centered_covariance_det_zero (n : ℕ) (a : Fin (n+1) → ℂ)
    (hline : OnComplexLine a) :
    (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0 := by
  obtain ⟨o,c,hc,x,hx⟩ := hline
  have ha : a=(fun i => o+c*(x i:ℂ)) := funext hx
  have hu : complexCentroid a=o+c*(realCentroid x:ℂ) := by rw [ha,complexCentroid_affine]
  have he (i : Fin (n+1)) : a i-complexCentroid a=c*((x i-realCentroid x:ℝ):ℂ) := by
    rw [hx,hu,Complex.ofReal_sub]
    ring
  rw [centeredMomentMatrix_det_pair_sum]
  have hz (i j : Fin (n+1)) :
      (a i-complexCentroid a).re*(a j-complexCentroid a).im-
        (a i-complexCentroid a).im*(a j-complexCentroid a).re=0 := by
    rw [he,he]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,add_zero]
    ring
  simp only [hz,zero_pow (by norm_num : 2 ≠ 0),mul_zero,Finset.sum_const_zero,zero_div]

theorem uniform_zero_covariance_deficit (r : ComplexRootRows) (N k : ℕ)
    (hstep : ∀ j<N,UniformPolynomialStep r j) (hk : k+1 ≤ N)
    (hdet : (uniformRowCovariance r (k+1)).det=0) :
    schoenbergDeficit (∏ i : Fin (k+2),(X-C (r (k+1) i-r 0 0)))=0 := by
  cases k with
  | zero =>
    have hd : (∏ i : Fin 2,(X-C (r 1 i-r 0 0))).natDegree=2 := by
      simpa only [Finset.card_univ,Fintype.card_fin] using natDegree_finsetProd_X_sub_C_eq_card Finset.univ (fun i : Fin 2 => r 1 i-r 0 0)
    rw [schoenbergDeficit,hd,uniform_step_shifted_monicDerivative r 0 (hstep 0 (by omega)) (r 0 0)]
    simp [rootVariance]
  | succ k =>
    obtain ⟨U,hL,hR,hframe⟩ := uniform_common_covariance_frame r N hstep (by omega)
    obtain ⟨s,hs,hparent⟩ := hframe (k+2) (by omega) (by omega)
    obtain ⟨t,ht,hchild⟩ := hframe (k+1) (by omega) (by omega)
    have hd := congrArg Matrix.det hparent
    rw [orthogonal_conjugate_det U _ hL,hdet] at hd
    norm_num [Matrix.det_fin_two] at hd
    have hs0 : s=0 := by
      rcases hd with hd | hd
      · nlinarith [mul_nonneg (show (0:ℝ) ≤ k+2 by positivity) (sq_nonneg ‖r 1 0-r 0 0‖)]
      · exact hd
    have hm := uniform_transverse_step_nonneg r (k+1) (hstep (k+1) (by omega)) U 1
    rw [hparent,hchild] at hm
    norm_num [hs0] at hm
    have ht0 : t=0 := le_antisymm hm ht
    have H := uniform_covariance_rescaling r N k hstep (by omega)
    have H' : (k+2:ℝ)⁻¹ • uniformRowCovariance r (k+2)-(k+1:ℝ)⁻¹ • uniformRowCovariance r (k+1)=
        (schoenbergDeficit (∏ i : Fin (k+3),(X-C (r (k+2) i-r 0 0)))/(2*(k+2)*(k+1):ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      norm_num only [uniformRowCovariance,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc] at H ⊢
      exact H
    have HE := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (U.transpose*A*U) 1 1) H' 
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hparent,hchild,Matrix.mul_one,hL] at HE
    norm_num [Matrix.smul_apply,Matrix.sub_apply,hs0,ht0] at HE
    have hden : (2*(k+2)*(k+1):ℝ) ≠ 0 := by positivity
    simpa [Nat.add_assoc] using (div_eq_zero_iff.mp HE.symm).resolve_right hden

theorem centered_schoenberg_zero_iff_line (n : ℕ) (a : Fin (n+1) → ℂ) :
    schoenbergDeficit (∏ i,(X-C (a i-complexCentroid a)))=0 ↔ OnComplexLine a := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  have hc : r 0 0=complexCentroid a := (by simpa only [htop] using (uniform_row_centroid r n hstep n le_rfl).symm)
  by_cases hn : n=0
  · subst n
    have hsingle : ∀ i : Fin 1,a i=complexCentroid a := by intro i; fin_cases i; simp [complexCentroid]
    have hp : (∏ i : Fin 1,(X-C (a i-complexCentroid a)))=X := by simp [hsingle]
    have hline : OnComplexLine a := ⟨complexCentroid a,1,one_ne_zero,(fun _ => 0),by intro i; simpa using hsingle i⟩
    rw [hp]
    constructor
    · intro _; exact hline
    · intro _; norm_num [schoenbergDeficit]
  constructor
  · intro hz
    have hmean := uniform_shifted_roots_sum r n n hstep le_rfl
    rw [htop,hc] at hmean
    let R : ℝ := ∑ i,‖a i-complexCentroid a‖
    have hbound (i : Fin (n+1)) : ‖a i-complexCentroid a‖ ≤ R :=
      Finset.single_le_sum (fun j _ => norm_nonneg (a j-complexCentroid a)) (Finset.mem_univ i)
    have H := compression_determinant_bound (n := n+1) (by omega)
      (fun i => a i-complexCentroid a) hmean R hbound
    rw [hz,mul_zero] at H
    have hzero := le_antisymm H (covariance_det_nonneg (fun i => a i-complexCentroid a))
    apply zero_determinant_source_covariance_collinear n a
    have Hcov := congrArg Matrix.det (uniform_centeredMomentMatrix_eq_covariance a (complexCentroid a))
    exact (by simpa only [Nat.cast_add,Nat.cast_one] using Hcov.trans hzero)
  · intro hline
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hd : (uniformRowCovariance r (k+1)).det=0 := by
      simpa only [uniformRowCovariance,htop,hc] using collinear_centered_covariance_det_zero (k+1) a hline
    simpa only [htop,hc] using uniform_zero_covariance_deficit r (k+1) k hstep le_rfl hd

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) :
    schoenbergDeficit (∏ i,(X-C (a i-complexCentroid a)))=0 ↔ OnComplexLine a := by
  exact DerivativeChainPrefixLaws.centered_schoenberg_zero_iff_line n a
