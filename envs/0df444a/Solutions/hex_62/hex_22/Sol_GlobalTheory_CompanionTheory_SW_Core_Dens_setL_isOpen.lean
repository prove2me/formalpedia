-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Dens.setL_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:40.129524+00:00
-- url     : https://prove2.me/submissions/bc75a403-7d7f-4e09-a630-7015d2ee6e20

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_2a.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DenominatorPowerSummableStatement
import Definitions.hex_dd.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierCoefficientGrowthBoundStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_0f.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PositiveDefiniteDensityStatement
import Definitions.hex_09.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariant
import Theorems.hex_c9.hex_b3.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_setS_isOpen
import Theorems.hex_d3.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_setL_eq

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
theorem _root_.solution (ι : Type) [Fintype ι] (a : ℕ) :
    IsOpen {x : ι → A F | ∀ i, (a : A F) * x i ∈ Oh F} := by
  rw [setL_eq]
  exact isOpen_set_pi Set.finite_univ fun _ _ => setS_isOpen a
end GlobalTheory.CompanionTheory.SW.Core.Dens
