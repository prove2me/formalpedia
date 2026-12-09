-- Prove2me | solution 1 for GlobalTheory.TorRef.blowBCSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:38:28.439927+00:00
-- url     : https://prove2.me/submissions/de379482-1020-4c91-a52b-2b597af85f96

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_16.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EffCartierComapOfDisjoint
import Theorems.hex_e7.hex_bb.Thm_GlobalTheory_TorRef_blowup_of_isPullback_of_flat
import Theorems.hex_0d.hex_66.Thm_GlobalTheory_TorRef_isIso_of_blowup_of_effCartier
import Theorems.hex_82.hex_4a.Thm_P2M_GlobalTheory_TorRef_isIso_restrict_of_blowup__9a83af989f50

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : BlowBCSt :=
  ⟨fun _ _ _ _ _ _ _ _ _ hB hg pb => blowup_of_isPullback_of_flat hB hg pb,
    fun _ _ _ _ hB hJ => isIso_of_blowup_of_effCartier hB hJ,
    fun _ _ _ _ U hB hU => isIso_restrict_of_blowup' hB U fun _ hx hs => Set.disjoint_left.1 hU hx hs⟩
end GlobalTheory.TorRef
