-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.idempotentDenominator_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:47:15.306782+00:00
-- url     : https://prove2.me/submissions/a013a83c-9c2e-4b97-89ad-6b6f5cc38e8a

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Theorems.hex_ef.hex_13.Thm_Formalism_L2_GenusGluing_Gen_one_tmul_mem
import Theorems.hex_cd.hex_88.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap
import Theorems.hex_b2.hex_44.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos
import Theorems.hex_a5.hex_25.Thm_Formalism_L2_DIV_levelafC_eq_incl
import Theorems.hex_52.hex_e1.Thm_Formalism_UG_P_csApprox_val_int
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : IdemDenom := by
  intro F E _ _ _ _ _ v u hu
  obtain ⟨d, hd0, hd⟩ := Formalism.UG.P.levelaf_denom (F := F) (E := E) u
  rw [Formalism.L2.DIV.levelafC_eq_incl] at hd
  obtain ⟨π, hπv, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hD : d * π ≠ 0 := mul_ne_zero hd0 hπ0
  obtain ⟨r, y, hy, e⟩ := Formalism.UG.P.integral_adele_approximation_holds F (d * π) hD
    ((Formalism.L2.DIV.idemAd (fun w => w = v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) (Formalism.L2.DIV.idemAd _).2
  refine ⟨r, fun hr => ?_, ?_⟩
  · have h2 : ((Formalism.L2.DIV.idemAd (fun w => w = v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) v =
        algebraMap (𝓞 F) (v.adicCompletion F) r + algebraMap (𝓞 F) (v.adicCompletion F) (d * π) * y v :=
      congrArg (fun z : Formalism.L2.Herm.Af F => z v) e
    rw [Formalism.L2.DIV.idemAd_pos (P := fun w => w = v) (v := v) rfl] at h2
    have hrv : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) r) < 1 := by
      rw [Formalism.UG.P.csApprox_val_int]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v r).2 hr
    have hDv : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) (d * π)) < 1 := by
      rw [Formalism.UG.P.csApprox_val_int]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).2 (Ideal.mul_mem_left _ d hπv)
    have hyv : Valued.v (y v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hy v)
    have h1 : Valued.v (1 : v.adicCompletion F) < 1 := by
      rw [h2]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hrv ?_)
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le hDv hyv
    rw [map_one] at h1
    exact lt_irrefl _ h1
  · have hid : eAt E v = iA F E (algebraMap (𝓞 F) E r) +
        iA F E (algebraMap (𝓞 F) E π) * (1 : E) ⊗ₜ[F] y * iA F E (algebraMap (𝓞 F) E d) := by
      show (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd (fun w => w = v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) = _
      rw [e, iA_algebraMap, iA_algebraMap, iA_algebraMap, TensorProduct.tmul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, map_mul]
      congr 2
      ring
    have hsub : iA F E (algebraMap (𝓞 F) E r) * u = eAt E v * u -
        iA F E (algebraMap (𝓞 F) E π) * (1 : E) ⊗ₜ[F] y * (iA F E (algebraMap (𝓞 F) E d) * u) := by
      rw [hid]; ring
    rw [hsub]
    exact sub_mem hu (mul_mem (mul_mem (iA_algebraMap_mem π) (one_tmul_mem y hy)) hd)
end Formalism.L2.GenusGluing.Gen
