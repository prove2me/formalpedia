-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SdCoord.scale_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:32.046794+00:00
-- url     : https://prove2.me/submissions/911f9b21-8b1e-4d7a-a8a2-771eeeccb77e

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_4c.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTwistBySymmetricAutoStatement
import Definitions.hex_40.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfDualStandardMeasuresStatement
import Definitions.hex_7d.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosurePropertiesStatement
import Definitions.hex_ed.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasurePiStatement
import Definitions.hex_23.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualMeasurePiStatement
import Definitions.hex_89.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualSymmetricFormUniqueStatement
import Definitions.hex_24.hex_8f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualSymmetricFormUniqueStatement
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SdCoord
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.SdCoord
theorem _root_.solution (ψ ψ₀ : AddChar (AF F) ℂ) (a : F)
    (h : ∀ x, ψ x = ψ₀ (algebraMap F (AF F) a * x)) (s : Ainf F) :
    psiInf F ψ s = psiInf F ψ₀ (algebraMap F (Ainf F) a * s) := by
  have e : algebraMap F (AF F) a * pairA F s 0 = pairA F (algebraMap F (Ainf F) a * s) 0 :=
    Prod.ext rfl (mul_zero _)
  rw [psiInf, psiInf, h, e]
end GlobalTheory.CompanionTheory.SW.SdCoord
