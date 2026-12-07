-- Prove2me | solution 1 for PositivityTheory.LocInh.aB_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:33.326259+00:00
-- url     : https://prove2.me/submissions/a065f60e-39e2-4ad9-9425-77e3e4f4d14c

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_73.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_algebraMap
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_10.hex_42.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_coeff
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_93.hex_f4.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap
import Theorems.hex_46.hex_63.Thm_P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927
import Theorems.hex_dd.hex_8f.Thm_PositivityTheory_LocInh_frob_aB_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) (a : Ainf l) :
    Per6.aB l (WittVector.map (galT g) a) = Per6.σB g (Per6.aB l a) := by
  have h : Per6.ainfMap l (WittVector.map (galT g) a) = Per6.toBot g • Per6.ainfMap l a := by
    refine WittVector.ext fun n => ?_
    rw [AInf.gal_smul_coeff]
    exact tiltMap_tiltInv l _
  rw [frob_aB_apply, frob_aB_apply, σB_cB, h, ← ACris.gal_smul_algebraMap, ACris.gal_smul_def]
end PositivityTheory.LocInh
