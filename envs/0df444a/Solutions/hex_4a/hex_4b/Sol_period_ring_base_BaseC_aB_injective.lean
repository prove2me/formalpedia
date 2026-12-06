-- Prove2me | solution 1 for period_ring_base.BaseC.aB_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:18.573909+00:00
-- url     : https://prove2.me/submissions/eff25dd0-01d2-407e-96d0-2fbf116367df

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Theorems.hex_45.hex_25.Thm_period_ring_base_BaseC_aB_ainfMap
import Theorems.hex_00.hex_d1.Thm_PositivityTheory_LocInh_aB_injective
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution : Function.Injective (aB l) := by
  intro a b h
  obtain ⟨a, rfl⟩ := PositivityTheory.LocInh.ainfMap_surjective (l := l) a
  obtain ⟨b, rfl⟩ := PositivityTheory.LocInh.ainfMap_surjective (l := l) b
  rw [aB_ainfMap, aB_ainfMap] at h
  rw [PositivityTheory.LocInh.aB_injective h]
end period_ring_base.BaseC
