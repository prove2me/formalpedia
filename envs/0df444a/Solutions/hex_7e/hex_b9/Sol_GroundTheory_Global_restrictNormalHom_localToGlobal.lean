-- Prove2me | solution 1 for GroundTheory.Global.restrictNormalHom_localToGlobal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:32:50.051311+00:00
-- url     : https://prove2.me/submissions/59f517b1-aead-4243-971b-1fbc2bd5becc

import Mathlib
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Theorems.hex_6d.hex_54.Thm_GroundTheory_Global_restrictNormalHom_decompositionMulEquiv
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom
import Theorems.hex_dd.hex_bd.Thm_GroundTheory_Global_localToGlobal_decompositionMulEquiv
import Theorems.hex_13.hex_fb.Thm_GroundTheory_Global_restrictNormalHom_mem_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
variable (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
  [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion
variable [IsGalois K F] [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (T : Gal(w.adicCompletion L/v.adicCompletion K)) :
    AlgEquiv.restrictNormalHom F (localToGlobal v w T) =
      localToGlobal v u (AlgEquiv.restrictNormalHom (u.adicCompletion F) T) := by
  obtain ⟨τ, rfl⟩ := (decompositionMulEquiv v w).surjective T
  have hτ : AlgEquiv.restrictNormalHom F (τ : Gal(L/K)) ∈
      MulAction.stabilizer Gal(F/K) u.asIdeal := by
    rw [(inferInstance : w.asIdeal.LiesOver u.asIdeal).over]
    exact restrictNormalHom_mem_stabilizer τ.2
  rw [restrictNormalHom_decompositionMulEquiv v u w τ hτ, localToGlobal_decompositionMulEquiv,
    localToGlobal_decompositionMulEquiv]
end GroundTheory.Global
