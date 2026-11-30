-- Prove2me | solution 1 for HKOT23.BHH.finite_uniform_gap_amplification
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:22:48.810137+00:00
-- url     : https://prove2.me/submissions/ea6e18e3-b57a-4d52-a1e8-4bac561f32e6

import Mathlib
import Theorems.hex_a0.hex_82.Thm_HKOT23_BHH_finite_uniform_average_approximation
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem uniform_average_mul_fixed {R : Type*} [Ring R] [Algebra ℝ R]
    (K : ℕ) (hK : 0 < K) (T : Fin K → R) (P : R) (hfix : ∀ i, T i*P=P) :
    ((1/(K:ℝ)) • ∑ i, T i)*P=P := by
  have hKR : (K:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  rw [Algebra.smul_mul_assoc,Finset.sum_mul]
  simp only [hfix,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ K P,smul_smul,one_div_mul_cancel hKR,one_smul]

theorem uniform_average_fixed_mul {R : Type*} [Ring R] [Algebra ℝ R]
    (K : ℕ) (hK : 0 < K) (T : Fin K → R) (P : R) (hfix : ∀ i, P*T i=P) :
    P*((1/(K:ℝ)) • ∑ i, T i)=P := by
  have hKR : (K:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  rw [Algebra.mul_smul_comm,Finset.mul_sum]
  simp only [hfix,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ K P,smul_smul,one_div_mul_cancel hKR,one_smul]



end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- Haar projection is fixed by each positive power of a moment operator.
This is the algebra behind BHH16 Eq. (3). -/
theorem power_fixes_projection {R : Type*} [Ring R] (T P : R)
    (hTP : T*P=P) (n : ℕ) : T^(n+1)*P=P := by
  induction n with
  | zero => simpa only [zero_add,pow_one] using hTP
  | succ n ih => rw [pow_succ',mul_assoc,ih,hTP]

theorem moment_power_difference {R : Type*} [Ring R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P) (n : ℕ) :
    (T-P)^(n+1)=T^(n+1)-P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,mul_sub,sub_mul,sub_mul,hPT,hPP,power_fixes_projection T P hTP]
    rw [pow_succ]
    noncomm_ring

/-- Amplification inequality for the TPE error. Equality additionally requires
normality of the initial moment operator; the bound suffices in BHH16's use. -/
theorem moment_power_norm_bound {R : Type*} [NormedRing R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P) (n : ℕ) :
    ‖T^(n+1)-P‖ ≤ ‖T-P‖^(n+1) := by
  rw [← moment_power_difference T P hTP hPT hPP]
  exact norm_pow_le' _ (Nat.succ_pos n)

theorem moment_power_exponential_bound {R : Type*} [NormedRing R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P)
    (gap : ℝ) (hgap : ‖T-P‖ ≤ 1-gap) (n : ℕ) :
    ‖T^(n+1)-P‖ ≤ Real.exp (-((n+1:ℕ):ℝ)*gap) := by
  have he : 1-gap ≤ Real.exp (-gap) := by
    have hh := Real.add_one_le_exp (-gap)
    linarith
  calc
    _ ≤ ‖T-P‖^(n+1) := moment_power_norm_bound T P hTP hPT hPP n
    _ ≤ (Real.exp (-gap))^(n+1) :=
      pow_le_pow_left₀ (norm_nonneg _) (hgap.trans he) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Logarithmically many repetitions suffice once the initial TPE gap is
known, as used in BHH16 Eq. (3) and HKOT23's final construction step. -/
theorem moment_power_accuracy {R : Type*} [NormedRing R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P)
    (gap eps : ℝ) (hgap : ‖T-P‖ ≤ 1-gap) (heps : 0 < eps) (n : ℕ)
    (hrounds : Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*gap) : ‖T^(n+1)-P‖ ≤ eps := by
  apply (moment_power_exponential_bound T P hTP hPT hPP gap hgap n).trans
  rw [← Real.exp_log heps]
  apply Real.exp_le_exp.mpr
  rw [one_div,Real.log_inv] at hrounds
  linarith

end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I R : Type*} [Fintype I] [Nonempty I]
    [NormedRing R] [NormedAlgebra ℝ R]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (T : I → R) (hT : ∀ i, ‖T i‖ ≤ 1) (P : R)
    (hTP : ∀ i, T i*P=P) (hPT : ∀ i, P*T i=P) (hPP : P*P=P)
    (gap : ℝ) (hgap : 0 < gap) (hmodel : ‖(∑ i, w i • T i)-P‖ ≤ 1-gap)
    (K : ℕ) (hK : 0 < K) (hbudget : 4*(Fintype.card I:ℝ) ≤ (K:ℝ)*gap) :
    ∃ sample : Fin K → I,
      let F := (1/(K:ℝ)) • ∑ r : Fin K, T (sample r)
      ‖F-P‖ ≤ 1-gap/2 ∧
      ∀ eps : ℝ, 0 < eps → ∀ n : ℕ,
        Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*(gap/2) → ‖F^(n+1)-P‖ ≤ eps := by
  obtain ⟨sample,happrox⟩ := HKOT23.BHH.finite_uniform_average_approximation w hw hsum T hT K hK
  let F := (1/(K:ℝ)) • ∑ r : Fin K, T (sample r)
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have he : 2*(Fintype.card I:ℝ)/(K:ℝ) ≤ gap/2 := by
    apply (div_le_iff₀ hKR).mpr
    nlinarith
  have hbase : ‖F-P‖ ≤ 1-gap/2 := by
    have htri : ‖F-P‖ ≤ ‖F-(∑ i, w i • T i)‖+‖(∑ i,w i • T i)-P‖ := by
      calc
        _ = ‖(F-(∑ i,w i • T i))+((∑ i,w i • T i)-P)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hFP := HKOT23.BHH.uniform_average_mul_fixed K hK (fun r => T (sample r)) P (fun r => hTP (sample r))
  have hPF := HKOT23.BHH.uniform_average_fixed_mul K hK (fun r => T (sample r)) P (fun r => hPT (sample r))
  refine ⟨sample,hbase,?_⟩
  intro eps heps n hn
  exact HKOT23.BHH.moment_power_accuracy F P hFP hPF hPP (gap/2) eps hbase heps n hn
