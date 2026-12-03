-- Prove2me | solution 1 for GlobalTheory.T.zeta_mem_pow_inv_phiModule_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:33:28.099606+00:00
-- url     : https://prove2.me/submissions/3110b632-9f72-4eb8-8382-dda63bbe2250

import Mathlib
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaMemPowInvPhiModuleLattice
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleSignatures
import Definitions.hex_f9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaMemPowInvPhiModuleLatticeStatement
import Theorems.hex_5f.hex_eb.Thm_GlobalTheory_ZetaDenominator_zetaBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures.ZetaBound := by
  first | exact @GlobalTheory.ZetaDenominator.zetaBound | exact GlobalTheory.ZetaDenominator.zetaBound | (intros; apply GlobalTheory.ZetaDenominator.zetaBound <;> assumption)
end _root_.GlobalTheory.T
