-- Prove2me | solution 1 for LateralTheory.KummerTheory.CupAW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:05:49.059195+00:00
-- url     : https://prove2.me/submissions/f8801a2d-c0a5-4f7f-a4df-228519b1522f

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_c4.hex_ac.Def_Development_EtaleCohomology_TateTwists_CupflipWdPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_8f.hex_c8.Def_Development_EtaleCohomology_KummerTheory_CupAWCut
import Theorems.hex_d0.hex_10.Thm_LateralTheory_KummerTheory_AW_aw_exists
import Theorems.hex_b8.hex_35.Thm_LateralTheory_KummerTheory_AW_cup_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory
theorem _root_.solution : LateralTheory.KummerTheory.CupAW := by
  intro R _ I J K μ E n m k hk α β
  obtain ⟨γ, hγ⟩ := AW.aw_exists R μ E hk α β
  exact ⟨γ, hγ, AW.cup_mk μ α β γ hγ⟩
end LateralTheory.KummerTheory
