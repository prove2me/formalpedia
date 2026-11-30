-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.relIndex_MG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:41.040138+00:00
-- url     : https://prove2.me/submissions/cc16e650-575c-4f70-8f42-609a93e28679

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Theorems.hex_cc.hex_b0.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_relIndex_oG_dinv
import Theorems.hex_54.hex_f5.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_MG_eq
import Theorems.hex_de.hex_23.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_comap_ohG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups nonZeroDivisors Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable {ψ : AddChar (A F) ℂ}
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution (hψ : IsStdChar F ψ) : (ohG F).relIndex (MG ψ) = (discr F).natAbs := by
  rw [MG_eq hψ, AddSubgroup.relIndex_sup_right, ← AddSubgroup.relIndex_comap, comap_ohG]
  exact relIndex_oG_dinv
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
