-- Prove2me | solution 1 for GlobalTheory.sum_absNorm_rpow_fractionalIdeal_le_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:30.462309+00:00
-- url     : https://prove2.me/submissions/4e82d27c-3a3d-4eb8-be00-fcf74b390025

import Mathlib
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_16.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubidealNormPowerSeriesBound
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b4.hex_62.Thm_GlobalTheory_Eis_SphConv_summable
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_70.hex_0a.Thm_ReciprocityTheory_Cheb_sum_le_idealZetaR
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (t : ℝ), 1 < t → ∃ Z : ℝ,
    ∀ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K, I ≠ 0 →
      ∑' J : {J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K // J ≠ 0 ∧ J ≤ I},
        ENNReal.ofReal ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) ^ (-t)) ≤
      ENNReal.ofReal (Z * (FractionalIdeal.absNorm I : ℝ) ^ (-t)) := by
  intro K _ _ t ht
  refine ⟨ReciprocityTheory.Cheb.idealZetaR K t, fun I hI => ?_⟩
  classical
  have hex : ∀ J : {J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K // J ≠ 0 ∧ J ≤ I},
      ∃ b : Ideal (𝓞 K), (b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = I⁻¹ * J.1 := by
    intro J
    refine FractionalIdeal.le_one_iff_exists_coeIdeal.mp ?_
    calc I⁻¹ * J.1 ≤ I⁻¹ * I := mul_le_mul_right J.2.2 _
      _ = 1 := inv_mul_cancel₀ hI
  choose g hg using hex
  have hJ : ∀ J, J.1 = I * (g J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    intro J; rw [hg, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hinj : Function.Injective g := by
    intro J1 J2 h; apply Subtype.ext; rw [hJ J1, hJ J2, h]
  have hI0 : (0 : ℝ) ≤ (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg I
  have hN : ∀ J, ((FractionalIdeal.absNorm J.1 : ℚ) : ℝ) ^ (-t) =
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ^ (-t) * ((Ideal.absNorm (g J) : ℕ) : ℝ) ^ (-t) := by
    intro J
    rw [hJ J, map_mul, FractionalIdeal.coeIdeal_absNorm, Rat.cast_mul, Rat.cast_natCast,
      Real.mul_rpow hI0 (Nat.cast_nonneg _)]
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  have hnn : ∀ J : {J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K // J ≠ 0 ∧ J ≤ I},
      0 ≤ ((FractionalIdeal.absNorm J.1 : ℚ) : ℝ) ^ (-t) := fun J =>
    Real.rpow_nonneg (by exact_mod_cast FractionalIdeal.absNorm_nonneg _) _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => hnn J)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hN]
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hI0 _)
  rw [← Finset.sum_image (f := fun b : Ideal (𝓞 K) => ((Ideal.absNorm b : ℕ) : ℝ) ^ (-t))
    (fun x _ y _ h => hinj h)]
  exact ReciprocityTheory.Cheb.sum_le_idealZetaR K ht _
end GlobalTheory
