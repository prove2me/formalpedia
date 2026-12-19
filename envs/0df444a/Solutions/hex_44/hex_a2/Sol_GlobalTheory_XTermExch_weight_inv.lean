-- Prove2me | solution 1 for GlobalTheory.XTermExch.weight_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:01:17.017898+00:00
-- url     : https://prove2.me/submissions/8d709dbc-b43b-4eb0-bb0f-58e7f5548112

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteAndIsInvInvariantOfContinuousIntegrab
import Definitions.hex_86.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarIntegralFormulaStatement
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingAltBis
import Definitions.hex_4f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerStatement
import Definitions.hex_e2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationEigenIntegral
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.XTermExch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.XTermExch
theorem _root_.solution {b a' : ℕ} (hlt : a' < b) (hev : Even (b + a')) {t : ℝ} (ht : 0 < t) :
    t ^ (((b + a' : ℕ) : ℝ) / 2) * t ^ (1 - ((b + 2 : ℕ) : ℝ)) = t⁻¹ ^ ((b + 2 - a') / 2) := by
  obtain ⟨r, hr⟩ := hev
  have hz : (((b + 2 - a') / 2 : ℕ) : ℝ) = -(((b + a' : ℕ) : ℝ) / 2 + (1 - ((b + 2 : ℕ) : ℝ))) := by
    have h2 : (b + 2 - a') / 2 = b + 1 - r := by omega
    rw [h2, Nat.cast_sub (by omega)]; push_cast
    have : (b : ℝ) + a' = r + r := by exact_mod_cast hr
    linarith
  rw [← Real.rpow_add ht, inv_pow, ← Real.rpow_natCast, hz, Real.rpow_neg ht.le, inv_inv]
end GlobalTheory.XTermExch
