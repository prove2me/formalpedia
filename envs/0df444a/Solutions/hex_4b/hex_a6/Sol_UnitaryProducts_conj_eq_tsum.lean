-- Prove2me | solution 1 for UnitaryProducts.conj_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:17:58.399392+00:00
-- url     : https://prove2.me/submissions/22a3e37e-a77c-46ef-8ac6-e78be88c93dc

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_85.hex_d8.Thm_UnitaryProducts_adPow_apply
public import Theorems.hex_6a.hex_05.Thm_UnitaryProducts_evol_neg_eq_exp
public import Theorems.hex_d9.hex_a5.Thm_UnitaryProducts_evol_eq_exp
public import Theorems.hex_9e.hex_a2.Thm_UnitaryProducts_hasSum_exp_smul
public import Theorems.hex_37.hex_a7.Thm_UnitaryProducts_summable_norm_exp_smul

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H E : 𝕄) (τ : ℝ) :
    evol H (-τ) * E * evol H τ
      = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E) := by
  set X : 𝕄 := I • H with hXdef
  set f : ℕ → 𝕄 := fun k ↦ ((Nat.factorial k : ℂ)⁻¹ * (τ : ℂ) ^ k) • X ^ k with hf
  set g : ℕ → 𝕄 := fun l ↦ ((Nat.factorial l : ℂ)⁻¹ * (-(τ : ℂ)) ^ l) • X ^ l with hg
  have hfsum : HasSum f (exp ((τ : ℂ) • X)) := hasSum_exp_smul X _
  have hgsum : HasSum g (exp ((-(τ : ℂ)) • X)) := hasSum_exp_smul X _
  have hnf : Summable (fun k ↦ ‖f k * E‖) :=
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ norm_mul_le _ _)
      ((summable_norm_exp_smul X (τ : ℂ)).mul_right ‖E‖)
  have hng : Summable (fun l ↦ ‖g l‖) := summable_norm_exp_smul X (-(τ : ℂ))
  have hlhs : evol H (-τ) * E * evol H τ = (∑' k, f k * E) * (∑' l, g l) := by
    rw [Summable.tsum_mul_right E hfsum.summable, hfsum.tsum_eq, hgsum.tsum_eq,
      evol_neg_eq_exp, evol_eq_exp, neg_smul]
  rw [hlhs, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnf hng]
  refine tsum_congr fun n ↦ ?_
  rw [adPow_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (τ : ℂ) ^ k * (τ : ℂ) ^ (n - k) = (τ : ℂ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  simp only [hf, hg, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [Nat.cast_choose ℂ hkn, neg_pow, ← hpow]
  linear_combination (-((τ : ℂ) ^ k * (τ : ℂ) ^ (n - k) * (-1 : ℂ) ^ (n - k)
    * (Nat.factorial k : ℂ)⁻¹ * (Nat.factorial (n - k) : ℂ)⁻¹))
    * inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero n))
end UnitaryProducts
