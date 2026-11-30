-- Prove2me | solution 1 for APSCounting893.Main.hab_crt_quotient_approximation_and_correction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:08.680773+00:00
-- url     : https://prove2.me/submissions/e1c7c35f-6a04-4099-8272-74db5dd38eac

import Theorems.hex_86.hex_ca.Thm_APSCounting893_Main_hab_auxiliary_product_ratio_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma hab_auxiliary_fraction_identity (n X : ℕ) (A B : Fin n → ℕ)
    (hA : ∀ i,0<A i) (hB : ∀ i,2*B i=A i+1) :
    (X*(∏ i,B i) : ℕ)/(∏ i,A i : ℕ) =
      (X : ℚ)/(2 : ℚ)^n*(∏ i,(1+(A i : ℚ)⁻¹)) := by
  have hprod : (∏ i : Fin n,(A i : ℚ))*(∏ i : Fin n,(1+(A i : ℚ)⁻¹))=
      (2 : ℚ)^n*(∏ i : Fin n,(B i : ℚ)) := by
    rw [←Finset.prod_mul_distrib]
    calc
      _ = ∏ i : Fin n,((2 : ℚ)*(B i : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have ha : (A i : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (hA i))
        have hb : (2 : ℚ)*(B i : ℚ)=(A i : ℚ)+1 := by exact_mod_cast hB i
        rw [mul_add,mul_inv_cancel₀ ha,mul_one,hb]
      _ = _ := by rw [Finset.prod_mul_distrib];simp
  have hD : (∏ i : Fin n,(A i : ℚ))≠0 := Finset.prod_ne_zero_iff.mpr (fun i hi => by exact_mod_cast (Nat.ne_of_gt (hA i)))
  have hpow : (2 : ℚ)^n≠0 := by positivity
  push_cast
  apply (div_eq_iff hD).mpr
  field_simp
  have hh := congrArg (fun z : ℚ => (X : ℚ)*z) hprod
  simp only [inv_eq_one_div] at hh
  nlinarith only [hh]

lemma hab_auxiliary_fraction_approximation (n M X : ℕ) (hM : 0<M) (hX : X<M)
    (A B : Fin n → ℕ) (hA : ∀ i,2^n*M≤A i) (hB : ∀ i,2*B i=A i+1) :
    (X : ℚ)/(2 : ℚ)^n ≤ (X*(∏ i,B i) : ℕ)/(∏ i,A i : ℕ) ∧
    (X*(∏ i,B i) : ℕ)/(∏ i,A i : ℕ) < (X : ℚ)/(2 : ℚ)^n+1 := by
  have hAi : ∀ i,0<A i := fun i => (Nat.mul_pos (by positivity) hM).trans_le (hA i)
  rw [hab_auxiliary_fraction_identity n X A B hAi hB]
  obtain ⟨hlo,hhi⟩ := hab_auxiliary_product_ratio_bound n M hM A hA
  have hx : 0≤(X : ℚ)/(2 : ℚ)^n := by positivity
  have hpow : (1 : ℚ)≤2^n := one_le_pow₀ (by norm_num)
  have hMx : (X : ℚ)<M := by exact_mod_cast hX
  have hMp : 0<(M : ℚ) := by exact_mod_cast hM
  have hscaled : (X : ℚ)/(2 : ℚ)^n < M :=
    (div_le_self (by positivity) hpow).trans_lt hMx
  have herr : ((X : ℚ)/(2 : ℚ)^n)*(M : ℚ)⁻¹<1 := by
    rw [←div_eq_mul_inv]
    exact (div_lt_one hMp).mpr hscaled
  refine ⟨?_,?_⟩
  · simpa using mul_le_mul_of_nonneg_left hlo hx
  · have hh := mul_le_mul_of_nonneg_left hhi.le hx
    nlinarith

lemma hab_quotient_correction (X N c D : ℕ) (hc : 0<c) (hD : 0<D)
    (hLow : (X : ℚ)/c≤(N : ℚ)/D)
    (hHigh : (N : ℚ)/D<(X : ℚ)/c+1) :
    X/c=if X<(N/D)*c then N/D-1 else N/D := by
  have hcq : 0<(c : ℚ) := by exact_mod_cast hc
  have hDq : 0<(D : ℚ) := by exact_mod_cast hD
  have hfloorlo : ((X/c : ℕ) : ℚ)≤(X : ℚ)/c := by
    apply (le_div_iff₀ hcq).mpr
    exact_mod_cast Nat.div_mul_le_self X c
  have hfloorhi : (X : ℚ)/c<((X/c+1 : ℕ) : ℚ) := by
    apply (div_lt_iff₀ hcq).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ X hc)
  have hlo : X/c≤N/D := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    exact_mod_cast (le_div_iff₀ hDq).mp (hfloorlo.trans hLow)
  have hhi : N/D<X/c+2 := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    have hlt : (N : ℚ)/D<((X/c+2 : ℕ) : ℚ) := by push_cast at hfloorhi ⊢;linarith
    exact_mod_cast (div_lt_iff₀ hDq).mp hlt
  have hhi2 : N/D≤X/c+1 := by omega
  split_ifs with hh
  · have hlt : X/c<N/D := (Nat.div_lt_iff_lt_mul hc).mpr hh
    have heq : N/D=X/c+1 := by omega
    rw [heq]
    exact (Nat.add_sub_cancel (X/c) 1).symm
  · have hle : N/D≤X/c := (Nat.le_div_iff_mul_le hc).mpr (Nat.le_of_not_gt hh)
    omega


lemma hab_crt_quotient_approximation_and_correction_proof (n M X : ℕ) (hM : 0<M) (hX : X<M)
    (A B : Fin n → ℕ) (hA : ∀ i,2^n*M≤A i) (hB : ∀ i,2*B i=A i+1) :
    let N := X*(∏ i,B i)
    let D := ∏ i,A i
    (X : ℚ)/(2 : ℚ)^n≤(N : ℚ)/D ∧
      (N : ℚ)/D<(X : ℚ)/(2 : ℚ)^n+1 ∧
      X/2^n=if X<(N/D)*2^n then N/D-1 else N/D := by
  dsimp only
  have hh := hab_auxiliary_fraction_approximation n M X hM hX A B hA hB
  refine ⟨hh.1,hh.2,?_⟩
  have hD : 0<∏ i,A i := Finset.prod_pos (fun i hi => (Nat.mul_pos (by positivity) hM).trans_le (hA i))
  apply hab_quotient_correction X (X*(∏ i,B i)) (2^n) (∏ i,A i) (by positivity) hD
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh.1
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh.2

end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution (n M X : ℕ) (hM : 0<M) (hX : X<M)
    (A B : Fin n → ℕ) (hA : ∀ i,2^n*M≤A i) (hB : ∀ i,2*B i=A i+1) :
    let N := X*(∏ i,B i)
    let D := ∏ i,A i
    (X : ℚ)/(2 : ℚ)^n≤(N : ℚ)/D ∧
      (N : ℚ)/D<(X : ℚ)/(2 : ℚ)^n+1 ∧
      X/2^n=if X<(N/D)*2^n then N/D-1 else N/D := by
  exact hab_crt_quotient_approximation_and_correction_proof n M X hM hX A B hA hB
