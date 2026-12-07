-- Prove2me | solution 1 for P2M_period_ring_base_BaseC___aB_f4bbae51a6fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:54.367059+00:00
-- url     : https://prove2.me/submissions/8880bf9e-3016-43fd-afeb-724b46e485c2

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Theorems.hex_45.hex_25.Thm_period_ring_base_BaseC_aB_ainfMap
import Theorems.hex_05.hex_7d.Thm_PositivityTheory_LocInh_aB_frobenius
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective
import Theorems.hex_34.hex_38.Thm_PositivityTheory_LocInh_frob_ainfMap_frobenius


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
theorem _root_.solution (a : AInf ℂ_[l] l) : φ l (aB l a) = aB l (WittVector.frobenius a) := by
  obtain ⟨b, rfl⟩ := PositivityTheory.LocInh.ainfMap_surjective (l := l) a
  rw [← PositivityTheory.LocInh.frob_ainfMap_frobenius, aB_ainfMap, aB_ainfMap]
  exact (PositivityTheory.LocInh.aB_frobenius b).symm
end period_ring_base.BaseC
