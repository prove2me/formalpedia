-- Prove2me | solution 1 for DerivativeChainDenseCoefficientLeakage.jetRadius_variance_cap
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:44:50.609252+00:00
-- url     : https://prove2.me/submissions/a2f5b9a4-574a-4f96-bf12-dcfe3a28aa72

import Mathlib
import Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
import Definitions.hex_92.hex_06.Def_DerivativeChainContinuation_AppellCoefficients
import Definitions.hex_b7.hex_8b.Def_DerivativeChainContinuation_AppellRows
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_8d.hex_71.Def_DerivativeChainContinuation_Covariance
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_41.hex_e6.Thm_DerivativeChainContinuation_complex_tower_factor
import Theorems.hex_f4.hex_c3.Thm_DerivativeChainPrefixLaws_source_uniform_variance_controlled_tower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate
namespace DerivativeChainRepeatedTwoPoint
end DerivativeChainRepeatedTwoPoint

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem root_holomorphic_norm_le_variance (p : Polynomial ℂ) :
    ‖rootHolomorphicMoment p‖ ≤ rootVariance p := by
  unfold rootHolomorphicMoment rootVariance
  rw [norm_div]
  have hn : ‖(p.natDegree : ℂ)‖ = (p.natDegree : ℝ) := by simp
  rw [hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := norm_multiset_sum_le (p.roots.map fun z => z^2)
  simpa [Multiset.map_map, Function.comp_def, norm_pow, Complex.normSq_eq_norm_sq] using h

theorem rootVariance_nonneg (p : Polynomial ℂ) : 0 ≤ rootVariance p := by
  exact le_trans (norm_nonneg _) (root_holomorphic_norm_le_variance p)

end DerivativeChainContinuation

end

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section
attribute [local instance] Classical.propDecidable

theorem rootSum_coe (P : ℂ[X]) (f : ℂ → ℝ) : rootSum P f = ∑ i : P.roots, f (i:ℂ) := by
  symm
  change ((Finset.univ : Finset P.roots).val.map (fun i : P.roots => f (i:ℂ))).sum = _
  rw [Multiset.map_univ]
  rfl

theorem root_card (P : ℂ[X]) : Fintype.card P.roots = P.natDegree := by
  rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]

end
end DerivativeChainDivisorAnchor

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
namespace DerivativeChainDenseCoefficientLeakage
noncomputable section

def polynomialRadius (p : ℂ[X]) : ℝ := ‖p.coeff 0‖^((p.natDegree:ℝ)⁻¹)

theorem monic_root_norm_product (p : ℂ[X]) (hp : p.Monic) :
    (∏ i : p.roots,‖(i:ℂ)‖)=‖p.coeff 0‖ := by
  have hprod : (∏ i : p.roots,(i:ℂ))=p.roots.prod :=
    (Multiset.prod_eq_prod_coe p.roots).symm
  have h := congrArg norm ((IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
  rw [← norm_prod,hprod]
  exact h.symm

theorem rootVariance_root_slots (p : ℂ[X]) :
    rootVariance p=(∑ i : p.roots,‖(i:ℂ)‖^2)/(p.natDegree:ℝ) := by
  unfold rootVariance
  change rootSum p Complex.normSq/(p.natDegree:ℝ)=_
  rw [rootSum_coe]
  simp only [Complex.normSq_eq_norm_sq]

theorem polynomialRadius_sq_le_rootVariance (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree) :
    (polynomialRadius p)^2 ≤ rootVariance p := by
  have hcard : (0:ℝ)<Fintype.card p.roots := by rw [root_card]; exact_mod_cast hd
  have H := Real.geom_mean_le_arith_mean (Finset.univ : Finset p.roots)
    (fun _ => (1:ℝ)) (fun i => ‖(i:ℂ)‖^2)
    (fun i _ => by norm_num) (by simpa using hcard) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,root_card,
    nsmul_eq_mul,mul_one,one_mul] at H
  rw [Finset.prod_pow,monic_root_norm_product p hp,← rootVariance_root_slots p] at H
  calc
    (polynomialRadius p)^2=(‖p.coeff 0‖^2)^((p.natDegree:ℝ)⁻¹) := by
      unfold polynomialRadius
      rw [← Real.rpow_mul_natCast (norm_nonneg _) ((p.natDegree:ℝ)⁻¹) 2,
        ← Real.rpow_natCast_mul (norm_nonneg _) 2 ((p.natDegree:ℝ)⁻¹)]
      congr 1
      ring
    _ ≤ _ := H

end
end DerivativeChainDenseCoefficientLeakage

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial
open scoped BigOperators

theorem appellRow_coeff (m k : ℕ) (c : ℕ → ℂ) :
    (appellRow m c).coeff k = if k ≤ m then (m.choose k:ℂ)*c (m-k) else 0 := by
  classical
  simp only [appellRow,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  simp [Finset.sum_ite_eq',Nat.lt_succ_iff]

theorem appellRow_coeff_eq (m k : ℕ) (c : ℕ → ℂ) :
    (appellRow m c).coeff k = (m.choose k:ℂ)*c (m-k) := by
  rw [appellRow_coeff]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

theorem appellRow_natDegree_le (m : ℕ) (c : ℕ → ℂ) : (appellRow m c).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [appellRow_coeff,if_neg (by omega)]

theorem appellRow_monic (m : ℕ) (c : ℕ → ℂ) (hc : c 0=1) : (appellRow m c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one m (appellRow_natDegree_le m c)
  simp [appellRow_coeff_eq,hc]

theorem appellRow_natDegree (m : ℕ) (c : ℕ → ℂ) (hc : c 0=1) :
    (appellRow m c).natDegree=m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (appellRow_natDegree_le m c)
  simp [appellRow_coeff_eq,hc]

theorem appellRow_derivative (m : ℕ) (c : ℕ → ℂ) :
    (appellRow (m+1) c).derivative = C (m+1:ℂ)*appellRow m c := by
  ext k
  rw [coeff_derivative,coeff_C_mul,appellRow_coeff_eq,appellRow_coeff_eq]
  have hch : (m+1:ℂ)*(m.choose k:ℂ) = ((m+1).choose (k+1):ℂ)*(k+1:ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  rw [show m+1-(k+1)=m-k by omega]
  push_cast
  linear_combination -c (m-k)*hch

theorem appellRow_iterate_derivative (m k : ℕ) (c : ℕ → ℂ) :
    derivative^[k] (appellRow (m+k) c) = C ((m+k).descFactorial k:ℂ)*appellRow m c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m+Nat.succ k=(m+k)+1 by omega,Function.iterate_succ_apply,
      appellRow_derivative,iterate_derivative_C_mul,ih,← mul_assoc,← C_mul]
    rw [Nat.succ_descFactorial_succ]
    push_cast
    rfl

end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem centeredSource_roots (p : Polynomial ℂ) :
    (centeredSource p).roots = p.roots.map (fun z => z-rootCentroid p) := by
  simpa [centeredSource] using
    (roots_comp_C_mul_X_add_C p 1 (rootCentroid p) isUnit_one)

theorem centeredSource_natDegree (p : Polynomial ℂ) :
    (centeredSource p).natDegree = p.natDegree := by
  rw [centeredSource, natDegree_comp, natDegree_X_add_C, mul_one]

theorem centeredSource_monic (p : Polynomial ℂ) (hp : p.Monic) :
    (centeredSource p).Monic := hp.comp_X_add_C _

theorem centeredSource_centered (p : Polynomial ℂ) (hn : p.natDegree ≠ 0) :
    (centeredSource p).roots.sum = 0 := by
  rw [centeredSource_roots]
  have hc := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hnC : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn
  simp [Multiset.sum_map_sub, hc, rootCentroid, nsmul_eq_mul]
  field_simp [hnC]
  ring

end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem appellCoefficients_zero (p : Polynomial ℂ) (hp : p.Monic) :
    appellCoefficients p 0=1 := by
  simpa [appellCoefficients] using hp.leadingCoeff

theorem appellRow_coefficients (p : Polynomial ℂ) :
    appellRow p.natDegree (appellCoefficients p)=p := by
  ext k
  rw [appellRow_coeff_eq]
  by_cases hk : k ≤ p.natDegree
  · have hn : (p.natDegree.choose k:ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
    unfold appellCoefficients
    rw [Nat.sub_sub_self hk,Nat.choose_symm hk]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
noncomputable section

theorem jetRadius_nonneg (p : ℂ[X]) (m : ℕ) : 0 ≤ jetRadius p m := Real.rpow_nonneg (norm_nonneg _) _

theorem appell_polynomialRadius (p : ℂ[X]) (hp : p.Monic) (m : ℕ) :
    polynomialRadius (appellRow m (appellCoefficients (centeredSource p)))=jetRadius p m := by
  have hc0 := appellCoefficients_zero _ (centeredSource_monic p hp)
  rw [polynomialRadius,appellRow_natDegree m _ hc0,appellRow_coeff_eq]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,jetRadius]

end
end DerivativeChainDenseCoefficientLeakage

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
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem actual_complex_source_natDegree {n : ℕ} (a : Fin (n+1) → ℂ) :
    (fromRoots a).natDegree=n+1 := by
  simp only [fromRoots]
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
  simp

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

theorem monic_source_slots (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ (n : ℕ) (a : Fin (n+1) → ℂ),n+1=p.natDegree ∧ fromRoots a=p := by
  classical
  let n := p.natDegree-1
  have hlen : n+1=Fintype.card p.roots := by
    rw [Multiset.card_coe,← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    dsimp [n]
    omega
  let e : Fin (n+1) ≃ p.roots := Fintype.equivOfCardEq (by simpa using hlen)
  let a : Fin (n+1) → ℂ := fun i => (e i:ℂ)
  refine ⟨n,a,by dsimp [n]; omega,?_⟩
  have he : (∏ i : Fin (n+1), (X-C (a i)))=∏ j : p.roots,(X-C (j:ℂ)) :=
    Equiv.prod_comp e (fun j : p.roots => X-C (j:ℂ))
  have hs : (∏ j : p.roots,(X-C (j:ℂ)))=(p.roots.map (fun z => X-C z)).prod := by
    exact congrArg Multiset.prod (Multiset.map_univ p.roots (fun z : ℂ => (X-C z : ℂ[X])))
  change (∏ i,(X-C (a i)))=p
  rw [he,hs]
  exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic hp).symm

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainDenseCoefficientLeakage
noncomputable section

theorem fromRoots_root_multiset {N : ℕ} (a : Fin (N+1) → ℂ) :
    (fromRoots a).roots=(Finset.univ : Finset (Fin (N+1))).val.map a := by
  exact roots_fin_product a

theorem fromRoots_root_sum {N : ℕ} (a : Fin (N+1) → ℂ) : (fromRoots a).roots.sum=∑ i,a i := by
  rw [fromRoots_root_multiset]
  rfl

theorem rootVariance_fromRoots {N : ℕ} (a : Fin (N+1) → ℂ) :
    rootVariance (fromRoots a)=∑ i,(N+1:ℝ)⁻¹*‖a i‖^2 := by
  change rootVariance (∏ i,(X-C (a i)))=_
  rw [product_rootVariance]
  unfold secondMoment
  simp only [Complex.normSq_eq_norm_sq]
  rw [← Finset.mul_sum]
  push_cast
  ring

theorem appell_row_roots_from_tower (p : ℂ[X]) (hp : p.Monic) (N : ℕ)
    (hn : p.natDegree=N+1) (a : Fin (N+1) → ℂ) (ha : fromRoots a=centeredSource p)
    (r : ComplexRootRows) (htop : r N=a) (hstep : ∀ j<N,UniformPolynomialStep r j)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ N+1) :
    (appellRow m (appellCoefficients (centeredSource p))).roots=
      (complexRowProduct r (m-1)).roots := by
  let c := appellCoefficients (centeredSource p)
  have hsrc : complexRowProduct r N=centeredSource p := by
    change fromRoots (r N)=_
    rw [htop]
    exact ha
  obtain ⟨b,hb,hB⟩ := complex_tower_factor r N hstep (m-1) (by omega)
  rw [hsrc,show N-(m-1)=(N+1)-m by omega] at hB
  have hA := appellRow_iterate_derivative m ((N+1)-m) c
  rw [show m+((N+1)-m)=N+1 by omega] at hA
  have hrec : appellRow (N+1) c=centeredSource p := by
    simpa only [centeredSource_natDegree,hn,c] using appellRow_coefficients (centeredSource p)
  rw [hrec] at hA
  have hF := congrArg Polynomial.roots (hA.symm.trans hB)
  have hd : (((N+1).descFactorial ((N+1)-m)):ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega : (N+1)-m ≤ N+1)))
  rw [roots_C_mul _ hd,roots_C_mul _ hb] at hF
  exact hF

theorem jetRadius_sq_variance_cap (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (jetRadius p m)^2 ≤ (((m-1:ℕ):ℝ)/((n-1:ℕ):ℝ))*rootVariance (centeredSource p) := by
  obtain ⟨N,a,hdegree,ha⟩ := DerivativeChainRepeatedTwoPoint.monic_source_slots (centeredSource p)
    (centeredSource_monic p hp) (by rwa [centeredSource_natDegree,hn])
  have hpN : p.natDegree=N+1 := by simpa only [centeredSource_natDegree] using hdegree.symm
  have hnN : n=N+1 := hn.symm.trans hpN
  subst n
  have hsum : (∑ i,a i)=0 := by
    rw [← fromRoots_root_sum,ha]
    exact centeredSource_centered p (by rw [hpN]; omega)
  have hca : complexCentroid a=0 := by simp [complexCentroid,hsum]
  obtain ⟨r,htop,hstep,hcenter,hprofile⟩ := source_uniform_variance_controlled_tower N a
  have H := hprofile (m-1) (by omega)
  simp only [hca,sub_zero] at H
  have hrow : rootVariance (complexRowProduct r (m-1))=
      ∑ i : Fin (m-1+1),((m-1:ℕ)+1:ℝ)⁻¹*‖r (m-1) i‖^2 := rootVariance_fromRoots (r (m-1))
  have hsource : (∑ i,(N+1:ℝ)⁻¹*‖a i‖^2)=rootVariance (centeredSource p) := by
    have h := rootVariance_fromRoots a
    rw [ha] at h
    exact h.symm
  rw [← hrow,hsource] at H
  have hroots := appell_row_roots_from_tower p hp N hpN a ha r htop hstep m hm (by omega)
  have hc0 := appellCoefficients_zero _ (centeredSource_monic p hp)
  have hqdeg : (complexRowProduct r (m-1)).natDegree=m := by
    change (fromRoots (r (m-1))).natDegree=m
    rw [actual_complex_source_natDegree]
    omega
  have hvar : rootVariance (appellRow m (appellCoefficients (centeredSource p)))=
      rootVariance (complexRowProduct r (m-1)) := by
    unfold rootVariance
    rw [hroots,appellRow_natDegree m _ hc0,hqdeg]
  have hgm := polynomialRadius_sq_le_rootVariance (appellRow m (appellCoefficients (centeredSource p)))
    (appellRow_monic m _ hc0) (by rw [appellRow_natDegree m _ hc0]; exact hm)
  rw [appell_polynomialRadius p hp m,hvar] at hgm
  simpa only [hpN,Nat.add_sub_cancel] using hgm.trans H

theorem sourceSigma_nonneg (p : ℂ[X]) : 0 ≤ sourceSigma p := Real.sqrt_nonneg _

theorem jetRadius_variance_cap (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    jetRadius p m ≤ sourceSigma p*Real.sqrt (((m-1:ℕ):ℝ)/((n-1:ℕ):ℝ)) := by
  apply (sq_le_sq₀ (jetRadius_nonneg p m) (mul_nonneg (sourceSigma_nonneg p) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,sourceSigma,Real.sq_sqrt (rootVariance_nonneg _),
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  simpa only [mul_comm] using jetRadius_sq_variance_cap p hp n hn hpos m hm hmn

end
end DerivativeChainDenseCoefficientLeakage

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
open DerivativeChainDenseCoefficientLeakage

theorem solution (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    jetRadius p m ≤ sourceSigma p*Real.sqrt (((m-1:ℕ):ℝ)/((n-1:ℕ):ℝ)) := by
  exact DerivativeChainDenseCoefficientLeakage.jetRadius_variance_cap p hp n hn hpos m hm hmn
