-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.inv_int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:26:37.752227+00:00
-- url     : https://prove2.me/submissions/ebc9a604-421a-465b-b3c8-7e722e29747b

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_79.hex_6b.Thm_Formalism_L2_Th1_Top_CalcPAux_mem_Zc_iff
import Theorems.hex_1d.hex_77.Thm_Formalism_L2_Th1_Top_CalcPAux_ne_zero_of_norm
import Theorems.hex_68.hex_05.Thm_Formalism_L2_Th1_Top_CalcPAux_norm_p_lt
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CalcPAux
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.Th1.Top.CalcPAux
theorem _root_.solution {N : ℤ} (hN : ¬ (p : ℤ) ∣ N) : ((N : ℂ_[p]))⁻¹ ∈ Zc p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hN1 : ‖(N : ℂ_[p])‖ = 1 := normZ_one hN
  have hN0 : (N : ℂ_[p]) ≠ 0 := ne_zero_of_norm hN1
  rw [mem_Zc_iff, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  have hcop : IsCoprime N ((p : ℤ) ^ j) :=
    IsCoprime.pow_right ((Prime.coprime_iff_not_dvd hp).2 hN).symm
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨(u : ℂ_[p]), ⟨u, rfl⟩, ?_⟩
  have e : ((N : ℂ_[p]))⁻¹ - (u : ℂ_[p]) = (N : ℂ_[p])⁻¹ * ((v : ℂ_[p]) * ((p : ℤ) : ℂ_[p]) ^ j) := by
    have h1 : (u : ℂ_[p]) * (N : ℂ_[p]) + (v : ℂ_[p]) * ((p : ℤ) : ℂ_[p]) ^ j = 1 := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ_[p])) huv
    field_simp
    linear_combination -h1
  rw [dist_eq_norm, e, norm_mul, norm_inv, hN1, inv_one, one_mul, norm_mul, norm_pow]
  calc ‖(v : ℂ_[p])‖ * ‖((p : ℤ) : ℂ_[p])‖ ^ j ≤ 1 * ‖((p : ℤ) : ℂ_[p])‖ ^ j :=
        mul_le_mul_of_nonneg_right (normZ_le v) (pow_nonneg (norm_nonneg _) _)
    _ < ε := by rw [one_mul]; exact hj
end Formalism.L2.Th1.Top.CalcPAux
