-- Prove2me | solution 1 for DerivativeChainDenseCoefficientLeakage.actual_coefficient_root_tuple
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:30:53.18249+00:00
-- url     : https://prove2.me/submissions/533babb9-cfaf-41d4-8466-dfcaef0bfc3a

import Mathlib
import Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
import Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
import Definitions.hex_92.hex_06.Def_DerivativeChainContinuation_AppellCoefficients
import Definitions.hex_b7.hex_8b.Def_DerivativeChainContinuation_AppellRows
import Definitions.hex_40.hex_ee.Def_DerivativeChainContinuation_AppellTranslation
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section
attribute [local instance] Classical.propDecidable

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

theorem polynomialRadius_nonneg (p : ℂ[X]) : 0 ≤ polynomialRadius p :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem monic_root_norm_product (p : ℂ[X]) (hp : p.Monic) :
    (∏ i : p.roots,‖(i:ℂ)‖)=‖p.coeff 0‖ := by
  have hprod : (∏ i : p.roots,(i:ℂ))=p.roots.prod :=
    (Multiset.prod_eq_prod_coe p.roots).symm
  have h := congrArg norm ((IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
  rw [← norm_prod,hprod]
  exact h.symm

theorem exists_root_le_polynomialRadius (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree) :
    ∃ z : ℂ,p.eval z=0 ∧ ‖z‖ ≤ polynomialRadius p := by
  classical
  letI : Nonempty p.roots := Fintype.card_pos_iff.mp (by rw [root_card]; exact hd)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image Finset.univ (fun i : p.roots => ‖(i:ℂ)‖) Finset.univ_nonempty
  have hprod : ‖(j:ℂ)‖^p.natDegree ≤ ‖p.coeff 0‖ := by
    calc
      _ = ∏ _ : p.roots,‖(j:ℂ)‖ := by simp only [Finset.prod_const,Finset.card_univ,root_card]
      _ ≤ ∏ i : p.roots,‖(i:ℂ)‖ :=
        Finset.prod_le_prod (fun i _ => norm_nonneg (j:ℂ)) (fun i hi => hmin i hi)
      _ = _ := monic_root_norm_product p hp
  have hr : (polynomialRadius p)^p.natDegree=‖p.coeff 0‖ :=
    Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.ne_of_gt hd)
  have hle : ‖(j:ℂ)‖ ≤ polynomialRadius p := by
    apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd) (polynomialRadius_nonneg p)
    rw [hr]
    exact hprod
  exact ⟨j,(mem_roots hp.ne_zero).mp (Multiset.coe_mem (x:=j)),hle⟩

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

theorem translatedAppell_centeredSource (p : Polynomial ℂ) :
    (appellRow p.natDegree (appellCoefficients (centeredSource p))).comp (X-C (rootCentroid p))=p := by
  rw [← centeredSource_natDegree p,appellRow_coefficients,centeredSource,comp_assoc]
  have he : (X+C (rootCentroid p)).comp (X-C (rootCentroid p)) = (X:Polynomial ℂ) := by simp
  rw [he,comp_X]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem appellCoefficients_one (p : Polynomial ℂ) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : p.roots.sum=0) : appellCoefficients p 1=0 := by
  have ht := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp
  rw [hc,neg_zero,nextCoeff_of_natDegree_pos hn] at ht
  simp only [appellCoefficients,ht,zero_div]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial
open scoped BigOperators

theorem iterate_derivative_translate {R : Type*} [CommRing R] (p : Polynomial R) (u : R) (k : ℕ) :
    (derivative^[k] (p.comp (X+C u)))=(derivative^[k] p).comp (X+C u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,derivative_comp]
    simp

end DerivativeChainContinuation

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem translatedAppell_eval (m : ℕ) (c : ℕ → ℂ) (u z : ℂ) :
    (translatedAppell m c u).eval z=(appellRow m c).eval (z-u) := by
  simp [translatedAppell]

theorem translatedAppell_actual_root (n m : ℕ) (hm : m ≤ n) (c : ℕ → ℂ)
    (u z : ℂ) (hz : (translatedAppell m c u).eval z=0) :
    (derivative^[n-m] (translatedAppell n c u)).eval z=0 := by
  have hd := appellRow_iterate_derivative m (n-m) c
  rw [show m+(n-m)=n by omega] at hd
  have ht := iterate_derivative_translate (appellRow n c) (-u) (n-m)
  simp only [map_neg,← sub_eq_add_neg] at ht
  rw [translatedAppell,ht,hd,mul_comp,C_comp,eval_mul,eval_C]
  exact mul_eq_zero_of_right _ hz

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

theorem jetRadius_normalization (p : ℂ[X]) (m : ℕ) :
    jetRadius p m=DerivativeChainRepeatedTwoPoint.coefficientRadius (centeredSource p) m := by
  simp only [jetRadius,appellCoefficients,DerivativeChainRepeatedTwoPoint.coefficientRadius,norm_div,Complex.norm_natCast]

theorem coefficientBudget_formula (p : ℂ[X]) :
    coefficientBudget p=jetRadius p p.natDegree+2*∑ m∈Finset.Icc 2 (p.natDegree-1),jetRadius p m := by
  unfold coefficientBudget DerivativeChainRepeatedTwoPoint.coefficientMajorant
  rw [centeredSource_natDegree]
  simp_rw [← jetRadius_normalization]

theorem jetRadius_one (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree) : jetRadius p 1=0 := by
  have hc := appellCoefficients_one (centeredSource p) (centeredSource_monic p hp)
    (by rwa [centeredSource_natDegree]) (centeredSource_centered p (Nat.ne_of_gt hd))
  simp only [jetRadius,hc,norm_zero,Nat.cast_one,inv_one,Real.rpow_one]

theorem appell_polynomialRadius (p : ℂ[X]) (hp : p.Monic) (m : ℕ) :
    polynomialRadius (appellRow m (appellCoefficients (centeredSource p)))=jetRadius p m := by
  have hc0 := appellCoefficients_zero _ (centeredSource_monic p hp)
  rw [polynomialRadius,appellRow_natDegree m _ hc0,appellRow_coeff_eq]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,jetRadius]

theorem actual_row_root_near_centroid (p : ℂ[X]) (hp : p.Monic) (m : ℕ)
    (hm : 0 < m) (hmn : m ≤ p.natDegree) :
    ∃ z : ℂ,((derivative^[p.natDegree-m]) p).eval z=0 ∧
      ‖z-rootCentroid p‖ ≤ jetRadius p m := by
  let c := appellCoefficients (centeredSource p)
  let u := rootCentroid p
  have hc0 : c 0=1 := appellCoefficients_zero _ (centeredSource_monic p hp)
  have hd : (appellRow m c).natDegree=m := appellRow_natDegree m c hc0
  have hr : polynomialRadius (appellRow m c)=jetRadius p m := appell_polynomialRadius p hp m
  obtain ⟨z,hz,hbound⟩ := exists_root_le_polynomialRadius (appellRow m c)
    (appellRow_monic m c hc0) (by rwa [hd])
  have hzt : (translatedAppell m c u).eval (u+z)=0 := by
    rw [translatedAppell_eval,show u+z-u=z by ring]
    exact hz
  have H := translatedAppell_actual_root p.natDegree m hmn c u (u+z) hzt
  have hsrc : translatedAppell p.natDegree c u=p := by
    simpa only [translatedAppell,c,u] using translatedAppell_centeredSource p
  rw [hsrc] at H
  refine ⟨u+z,H,?_⟩
  change ‖u+z-u‖ ≤ jetRadius p m
  rw [show u+z-u=z by ring]
  rwa [hr] at hbound

theorem finite_centroid_path_budget {N : ℕ} (z : Fin (N+1) → ℂ) (u : ℂ)
    (r : Fin (N+1) → ℝ) (hr0 : r 0=0) (hb : ∀ i,‖z i-u‖ ≤ r i) :
    chainCost z ≤ r (Fin.last N)+2*∑ i : Fin N,r i.castSucc := by
  have he (i : Fin N) : ‖z i.succ-z i.castSucc‖ ≤ r i.succ+r i.castSucc := by
    have H := norm_sub_le_norm_sub_add_norm_sub (z i.succ) u (z i.castSucc)
    rw [norm_sub_rev u (z i.castSucc)] at H
    exact H.trans (add_le_add (hb i.succ) (hb i.castSucc))
  have hsum1 := Fin.sum_univ_succ r
  have hsum2 := Fin.sum_univ_castSucc r
  rw [hr0,zero_add] at hsum1
  change (∑ i : Fin N,‖z i.succ-z i.castSucc‖) ≤ _
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib] at H
  linarith

theorem sum_shift_jetRadius (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree) (N : ℕ) :
    (∑ i∈Finset.range N,jetRadius p (i+1))=∑ m∈Finset.Icc 2 N,jetRadius p m := by
  by_cases hN : N=0
  · subst N
    simp
  have H := Finset.sum_eq_sum_Ico_succ_bot (by omega : 1<N+1) (jetRadius p)
  rw [jetRadius_one p hp hd,zero_add] at H
  have hleft : (∑ m∈Finset.Ico 1 (N+1),jetRadius p m)=
      ∑ i∈Finset.range N,jetRadius p (i+1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,add_comm]
  rw [hleft,Finset.Ico_add_one_right_eq_Icc] at H
  exact H

theorem actual_coefficient_root_tuple (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) :
    ∃ z : Fin n → ℂ,
      (∀ i,((derivative^[n-(i.val+1)]) p).eval (z i)=0) ∧
      z ⟨0,hpos⟩=rootCentroid p ∧
      (∀ i,‖z i-rootCentroid p‖ ≤ jetRadius p (i.val+1)) ∧
      chainCost z ≤ coefficientBudget p := by
  classical
  cases n with
  | zero => omega
  | succ N =>
    have hd : 0<p.natDegree := by rw [hn]; omega
    have H (i : Fin (N+1)) : ∃ z : ℂ,((derivative^[N+1-(i.val+1)]) p).eval z=0 ∧
        ‖z-rootCentroid p‖ ≤ jetRadius p (i.val+1) := by
      simpa only [hn] using actual_row_root_near_centroid p hp (i.val+1) (by omega) (by omega)
    choose z hz hb using H
    have hstart : z 0=rootCentroid p := by
      have H := hb 0
      simp only [Fin.val_zero,zero_add,jetRadius_one p hp hd] at H
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
    let r : Fin (N+1) → ℝ := fun i => jetRadius p (i.val+1)
    have hr0 : r 0=0 := jetRadius_one p hp hd
    have hcost := finite_centroid_path_budget z (rootCentroid p) r hr0 hb
    have hsum : (∑ i : Fin N,r i.castSucc)=∑ m∈Finset.Icc 2 N,jetRadius p m := by
      change (∑ i : Fin N,jetRadius p (i.val+1))=_
      calc
        _ = ∑ i∈Finset.range N,jetRadius p (i+1) := Fin.sum_univ_eq_sum_range (fun i => jetRadius p (i+1)) N
        _ = _ := sum_shift_jetRadius p hp hd N
    have hlast : r (Fin.last N)=jetRadius p (N+1) := rfl
    rw [hlast,hsum] at hcost
    have hB : coefficientBudget p=jetRadius p (N+1)+2*∑ m∈Finset.Icc 2 N,jetRadius p m := by
      rw [coefficientBudget_formula,hn]
      simp only [Nat.add_sub_cancel]
    rw [← hB] at hcost
    exact ⟨z,hz,hstart,hb,hcost⟩

end
end DerivativeChainDenseCoefficientLeakage

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
open DerivativeChainDenseCoefficientLeakage

theorem solution (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) :
    ∃ z : Fin n → ℂ,
      (∀ i,((derivative^[n-(i.val+1)]) p).eval (z i)=0) ∧
      z ⟨0,hpos⟩=rootCentroid p ∧
      (∀ i,‖z i-rootCentroid p‖ ≤ jetRadius p (i.val+1)) ∧
      chainCost z ≤ coefficientBudget p := by
  exact DerivativeChainDenseCoefficientLeakage.actual_coefficient_root_tuple p hp n hn hpos
