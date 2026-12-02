-- Prove2me | solution 1 for HKOT23.BHH.martingale_scalar_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:09.775422+00:00
-- url     : https://prove2.me/submissions/7ad4658e-593d-42ce-8c31-06f1cec94a31

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I]
    (a b c : I → ℝ) (eps L : ℝ) (heps : 0 ≤ eps) (hL : 0 ≤ L)
    (hsmall : eps*Real.sqrt L ≤ 1)
    (hlocal : ∀ i,(a i)^2 ≤ (b i+eps*c i)*a i)
    (hoverlap : (∑ i,(c i)^2) ≤ L*(∑ i,(a i)^2)) :
    (1-eps*Real.sqrt L)^2*(∑ i,(a i)^2) ≤ ∑ i,(b i)^2 := by
  classical
  let A := ∑ i,(a i)^2
  let B := ∑ i,(b i)^2
  let C := ∑ i,(c i)^2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
  have hAB : (∑ i,b i*a i) ≤ Real.sqrt B*Real.sqrt A :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hAC : (∑ i,c i*a i) ≤ Real.sqrt C*Real.sqrt A :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsum : A ≤ (Real.sqrt B+eps*Real.sqrt C)*Real.sqrt A := by
    calc
      A ≤ ∑ i,(b i+eps*c i)*a i := Finset.sum_le_sum (fun i _ => hlocal i)
      _ = (∑ i,b i*a i)+eps*(∑ i,c i*a i) := by
        simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
      _ ≤ Real.sqrt B*Real.sqrt A+eps*(Real.sqrt C*Real.sqrt A) :=
        add_le_add hAB (mul_le_mul_of_nonneg_left hAC heps)
      _ = _ := by ring
  have hrootC : Real.sqrt C ≤ Real.sqrt L*Real.sqrt A := by
    calc
      _ ≤ Real.sqrt (L*A) := Real.sqrt_le_sqrt hoverlap
      _ = _ := Real.sqrt_mul hL _
  have hroot : (1-eps*Real.sqrt L)*Real.sqrt A ≤ Real.sqrt B := by
    by_cases hAz : A=0
    · simp [hAz,Real.sqrt_nonneg B]
    · have hAp : 0 < Real.sqrt A := Real.sqrt_pos.mpr (lt_of_le_of_ne hA (Ne.symm hAz))
      have hs : Real.sqrt A ≤ Real.sqrt B+eps*Real.sqrt C := by
        have hsA := Real.sq_sqrt hA
        nlinarith
      have hcA := mul_le_mul_of_nonneg_left hrootC heps
      nlinarith
  have hleft : 0 ≤ (1-eps*Real.sqrt L)*Real.sqrt A :=
    mul_nonneg (sub_nonneg.mpr hsmall) (Real.sqrt_nonneg A)
  have hsquare := pow_le_pow_left₀ hleft hroot 2
  simpa only [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,A,B] using hsquare
