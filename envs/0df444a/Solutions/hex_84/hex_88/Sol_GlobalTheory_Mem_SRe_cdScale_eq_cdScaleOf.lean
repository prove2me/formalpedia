-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.cdScale_eq_cdScaleOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:09.797801+00:00
-- url     : https://prove2.me/submissions/b0815910-5592-4659-89da-ec9f6d4da14b

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_cd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CdScaleEqCdScaleOf
import Theorems.hex_13.hex_a8.Thm_Formalism_L2_SG_PairVal_cdScaleExists_of_tie
import Theorems.hex_5b.hex_64.Thm_Formalism_L2_SG_PairVal_cdScaleOf_tie
import Theorems.hex_ef.hex_a0.Thm_GlobalTheory_Mem_Vol_Scale_cdScaleIs_unique
import Theorems.hex_5e.hex_c4.Thm_GlobalTheory_Mem_Vol_cdScaleTie_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
namespace GlobalTheory.Mem.SRe
theorem _root_.solution : ∀ D : D7, cdScaleTie D → D.s.cdScale = Formalism.L2.SG.PairVal.cdScaleOf D := by
  intro D h
  exact GlobalTheory.Mem.Vol.Scale.cdScaleIs_unique D.cd ((GlobalTheory.Mem.Vol.cdScaleTie_iff D).1 h)
    (fun n ε => (Formalism.L2.SG.PairVal.cdScaleOf_tie D (Formalism.L2.SG.PairVal.cdScaleExists_of_tie D h) n ε).2)
end GlobalTheory.Mem.SRe
