-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Dens.hs_sub_oh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:46.952143+00:00
-- url     : https://prove2.me/submissions/1e11c29f-1e5d-430c-b9ef-34cb839cc333

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_2a.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DenominatorPowerSummableStatement
import Definitions.hex_dd.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierCoefficientGrowthBoundStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_0f.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PositiveDefiniteDensityStatement
import Definitions.hex_09.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariant
import Theorems.hex_db.hex_7b.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_oh_mul
import Theorems.hex_5b.hex_98.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_oh_nat
import Theorems.hex_9e.hex_09.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_oh_mul
import Theorems.hex_f6.hex_8c.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_oh_nat
import Theorems.hex_9a.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_oh_mul
import Theorems.hex_77.hex_d8.Thm_GlobalTheory_CompanionTheory_SW_FstarPer_oh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Dens
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Dens
theorem _root_.solution {N : ℕ} {x : A F} (hx : x ∈ Hs F N) : x ∈ Oh F := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact oh_mul (oh_nat N) hu
end GlobalTheory.CompanionTheory.SW.Core.Dens
