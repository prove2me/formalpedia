-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Hensel.measurableSet_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:15:18.121409+00:00
-- url     : https://prove2.me/submissions/98131c05-6fe6-4d15-bf8e-572e45aa6c3c

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_2e.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalHaarQuadraticSubstitutionInvariantStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_17.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasure
import Theorems.hex_cc.hex_d2.Thm_GlobalTheory_CompanionTheory_SW_Hensel_isOpen_maxIdeal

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Hensel
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : Measure (Fv F v)}
namespace GlobalTheory.CompanionTheory.SW.Hensel
theorem _root_.solution (b : Fv F v) : MeasurableSet {t : Fv F v | Valued.v (t - b) < 1} := by
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  exact (isOpen_maxIdeal.preimage (continuous_sub_right b)).measurableSet
end GlobalTheory.CompanionTheory.SW.Hensel
