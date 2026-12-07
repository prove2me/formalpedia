-- Prove2me | solution 1 for P2M_period_ring_base_base___q_64eebea551f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:00.386113+00:00
-- url     : https://prove2.me/submissions/db6600f6-f21b-4e13-af9a-9065ebbe0ae8

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
import Theorems.hex_e6.hex_95.Thm_P2M_period_ring_base_BaseA___eq_11b74ff99c89
import Theorems.hex_49.hex_e4.Thm_period_ring_base_BaseA_qB_eq
import Theorems.hex_1f.hex_a0.Thm_P2M_period_ring_base_base___inj_ed6bf1338475
import Theorems.hex_0a.hex_e7.Thm_P2M_period_ring_base_base_____d7ec90cb73a3
import Theorems.hex_cb.hex_a0.Thm_P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6
import Theorems.hex_ff.hex_7b.Thm_P2M_PositivityTheory_LocInh__D_oD_935aa6449f07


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
open BaseA
namespace period_ring_base
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∀ (g : GQ l) q, σB g (qB l q) = qB l q := by
  intro g q
  apply base_ι_inj l
  rw [base_ι_σ, ι_eq, qB_eq, PositivityTheory.LocInh.ιCD_qB, PositivityTheory.LocInh.σD_oD, AlgEquiv.commutes]
end period_ring_base
