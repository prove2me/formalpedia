-- Prove2me | solution 1 for GlobalTheory.NmUnfCol.continuous_pFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:28:42.217876+00:00
-- url     : https://prove2.me/submissions/1ccb59d6-f06a-4bfc-bf48-48c2be4cebf3

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_27.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstColumnInvFiniteMemCompactOnSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.NmUnfCol
namespace GlobalTheory.NmUnfCol
theorem _root_.solution (E : Type) [Field E] [NumberField E] : Continuous (pFin E) := by
  unfold pFin; exact continuous_snd
end GlobalTheory.NmUnfCol
