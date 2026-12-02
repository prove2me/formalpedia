-- Prove2me | solution 1 for UnitaryProducts.adPow_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:17:01.535624+00:00
-- url     : https://prove2.me/submissions/e1eb88d4-c41b-4260-bc56-bec958158c3a

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
public import Theorems.hex_a6.hex_95.Thm_UnitaryProducts_mulL_apply
public import Theorems.hex_21.hex_60.Thm_UnitaryProducts_mulR_apply
public import Theorems.hex_09.hex_cd.Thm_UnitaryProducts_mulL_pow_apply
public import Theorems.hex_f1.hex_99.Thm_UnitaryProducts_neg_mulR_pow_apply

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H : 𝕄) (n : ℕ) (E : 𝕄) :
    ((I • adL H) ^ n) E = ∑ k ∈ Finset.range (n + 1),
      (((-1 : ℂ)) ^ (n - k) * (n.choose k : ℂ)) • ((I • H) ^ k * E * (I • H) ^ (n - k)) := by
  set X : 𝕄 := I • H with hXdef
  have hcomm : Commute (mulL X) (-(mulR X)) := Commute.neg_right
    (show Commute (mulL X) (mulR X) from ContinuousLinearMap.ext fun E ↦ by
      simp only [ContinuousLinearMap.mul_apply, mulL_apply, mulR_apply, mul_assoc])
  have hsplit : I • adL H = mulL X + -(mulR X) := ContinuousLinearMap.ext fun E ↦ by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply, adL_apply, mulL_apply, mulR_apply, sub_eq_add_neg, smul_add,
      smul_neg, smul_mul_assoc, mul_smul_comm, hXdef]
  rw [hsplit, hcomm.add_pow, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.natCast_apply,
    neg_mulR_pow_apply, mulL_pow_apply]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  simp [smul_smul, mul_assoc, mul_comm]
end UnitaryProducts
