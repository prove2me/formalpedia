-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.refilledStages_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:13:24.055703+00:00
-- url     : https://prove2.me/submissions/0528c1d9-70b1-42ea-9e65-d9afa028c1b3

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
namespace GlobalTheory.Mem.SRe
theorem _root_.solution (X : Stages) (Z : SNew X.toD7) : (reStages X Z).toD7 = reS X.toD7 Z := rfl
end GlobalTheory.Mem.SRe
