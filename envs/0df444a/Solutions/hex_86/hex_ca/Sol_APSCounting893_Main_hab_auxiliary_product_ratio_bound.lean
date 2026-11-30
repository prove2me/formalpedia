-- Prove2me | solution 1 for APSCounting893.Main.hab_auxiliary_product_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:21.828129+00:00
-- url     : https://prove2.me/submissions/bafe647a-d03e-480f-bea8-21a7ca86b3db

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma product_one_add_uniform_bound {ι : Type} (s : Finset ι) (x : ι → ℚ) (eps : ℚ)
    (heps : 0≤eps) (heps1 : eps≤1) (hx : ∀ i ∈ s,0≤x i ∧ x i≤eps) :
    (∏ i ∈ s,(1+x i))≤1+((2 : ℚ)^s.card-1)*eps := by
  classical
  revert hx
  refine Finset.induction_on s ?_ ?_
  · intro hx
    simp
  · intro i t hi ih hx
    have hxi := hx i (Finset.mem_insert_self i t)
    have hxt : ∀ j ∈ t,0≤x j ∧ x j≤eps := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hprod := ih hxt
    have hpow : (1 : ℚ)≤2^t.card := one_le_pow₀ (by norm_num)
    have hup : 0≤1+((2 : ℚ)^t.card-1)*eps := add_nonneg (by norm_num) (mul_nonneg (by linarith) heps)
    have hquad : 0≤((2 : ℚ)^t.card-1)*(eps*(1-eps)) :=
      mul_nonneg (by linarith) (mul_nonneg heps (by linarith))
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    calc
      (1+x i)*(∏ j ∈ t,(1+x j)) ≤ (1+x i)*(1+((2 : ℚ)^t.card-1)*eps) :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      _ ≤ (1+eps)*(1+((2 : ℚ)^t.card-1)*eps) := mul_le_mul_of_nonneg_right (by linarith) hup
      _ ≤ _ := by nlinarith

lemma hab_large_blocks_ratio_bound (n M : ℕ) (hM : 0<M) (A : Fin n → ℕ)
    (hA : ∀ i,2^n*M≤A i) :
    1≤(∏ i : Fin n,(1+(A i : ℚ)⁻¹)) ∧
      (∏ i : Fin n,(1+(A i : ℚ)⁻¹))<1+(M : ℚ)⁻¹ := by
  let L := 2^n*M
  have hLNat : 0<L := Nat.mul_pos (by positivity) hM
  have hL : 0<(L : ℚ) := by exact_mod_cast hLNat
  have hMq : 0<(M : ℚ) := by exact_mod_cast hM
  have hL1 : (1 : ℚ)≤L := by exact_mod_cast (Nat.succ_le_of_lt hLNat)
  have hAi (i : Fin n) : 0<(A i : ℚ) := by
    have hh : 0<A i := hLNat.trans_le (hA i)
    exact_mod_cast hh
  let eps : ℚ := (L : ℚ)⁻¹
  have heps : 0≤eps := inv_nonneg.mpr hL.le
  have heps1 : eps≤1 := (inv_le_one₀ hL).mpr hL1
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),0≤(A i : ℚ)⁻¹ ∧ (A i : ℚ)⁻¹≤eps := by
    intro i hi
    refine ⟨inv_nonneg.mpr (hAi i).le,?_⟩
    apply (inv_le_inv₀ (hAi i) hL).mpr
    exact_mod_cast hA i
  have hprod := product_one_add_uniform_bound Finset.univ (fun i : Fin n => (A i : ℚ)⁻¹) eps heps heps1 hterms
  simp only [Finset.card_univ,Fintype.card_fin] at hprod
  have hpow : 0<(2 : ℚ)^n := by positivity
  have hLcast : (L : ℚ)=(2 : ℚ)^n*(M : ℚ) := by simp only [L,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hsmall : ((2 : ℚ)^n-1)*eps<(M : ℚ)⁻¹ := by
    have hh : ((2 : ℚ)^n-1)/(L : ℚ)<1/(M : ℚ) := by
      apply (div_lt_div_iff₀ hL hMq).mpr
      rw [hLcast]
      nlinarith
    simpa only [div_eq_mul_inv,one_mul] using hh
  refine ⟨?_,hprod.trans_lt (by linarith)⟩
  apply Finset.one_le_prod
  intro i hi
  have hh := inv_nonneg.mpr (hAi i).le
  linarith

end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution (n M : ℕ) (hM : 0<M) (A : Fin n → ℕ)
    (hA : ∀ i,2^n*M≤A i) :
    1≤(∏ i : Fin n,(1+(A i : ℚ)⁻¹)) ∧
      (∏ i : Fin n,(1+(A i : ℚ)⁻¹))<1+(M : ℚ)⁻¹ := by
  exact hab_large_blocks_ratio_bound n M hM A hA
