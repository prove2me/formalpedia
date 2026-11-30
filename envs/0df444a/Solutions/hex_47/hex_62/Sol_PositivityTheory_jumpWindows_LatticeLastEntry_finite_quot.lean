-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LatticeLastEntry.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:06:17.305976+00:00
-- url     : https://prove2.me/submissions/ead0c01e-7f4f-42a9-97c2-74a364b18e4d

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
import Theorems.hex_af.hex_a7.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_isCompact_lat
import Theorems.hex_af.hex_d6.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_isOpen_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type} [Fintype ι]
namespace PositivityTheory.jumpWindows.LatticeLastEntry
theorem _root_.solution {γ δ : ValueGroupWithZero F} (hδ : δ ≠ 0) :
    Finite ((lat γ : AddSubgroup (ι → F)) ⧸ (lat δ : AddSubgroup (ι → F)).addSubgroupOf (lat γ)) := by
  have : CompactSpace (lat γ : AddSubgroup (ι → F)) := isCompact_iff_compactSpace.mp (isCompact_lat γ)
  apply AddSubgroup.quotient_finite_of_isOpen
  exact (isOpen_lat hδ).preimage continuous_subtype_val
end PositivityTheory.jumpWindows.LatticeLastEntry
