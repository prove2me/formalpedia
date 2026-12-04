-- Prove2me | solution 1 for GlobalTheory.HeckeNormPow.norm_val_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:20.357909+00:00
-- url     : https://prove2.me/submissions/280f6306-0e97-4835-9ee9-aaedeaa53fef

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterAbsoluteValuePower
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Global_QuasiCharacter_norm_apply
import Theorems.hex_ba.hex_25.Thm_GroundTheory_Global_ideleModule_finiteEmbedding_of_uniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
noncomputable section
open GlobalTheory GlobalTheory.HeckeNormPow
namespace GlobalTheory.HeckeNormPow
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (χ : HChar K), ∃ s : ℝ,
    ∀ w : HeightOneSpectrum (𝓞 K), ‖((χ.val w : ℂˣ) : ℂ)‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ s := by
  intro K _ _ χ
  refine ⟨-(toQC χ).exponent, fun w => ?_⟩
  have h1 := (toQC χ).norm_apply
    (GroundTheory.Global.IdeleClassGroup.mk K (GroundTheory.Global.IdeleGroup.finiteEmbedding w (atFin w (unif w))))
  rw [GroundTheory.Global.IdeleClassGroup.ideleModule_mk,
    GroundTheory.Global.ideleModule_finiteEmbedding_of_uniformizer (unif_spec w)] at h1
  have h2 : ((χ.val w : ℂˣ) : ℂ) = (((toQC χ) (GroundTheory.Global.IdeleClassGroup.mk K
      (GroundTheory.Global.IdeleGroup.finiteEmbedding w (atFin w (unif w)))) : ℂˣ) : ℂ) := rfl
  rw [h2, h1, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
end GlobalTheory.HeckeNormPow
