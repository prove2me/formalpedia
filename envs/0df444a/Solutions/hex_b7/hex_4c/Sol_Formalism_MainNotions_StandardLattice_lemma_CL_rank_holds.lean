-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.lemma_CL_rank_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:13.310329+00:00
-- url     : https://prove2.me/submissions/9a5bb3bc-23e3-4039-adee-455deab20a0b

import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
import Theorems.hex_77.hex_f8.Thm_Formalism_MainNotions_StandardLattice_eqvFn_finrank
import Theorems.hex_67.hex_ac.Thm_Formalism_MainNotions_StandardLattice_stab_transfer
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) : LevelDataRankBound D Lv := by
  let _ := D.host.cmStar
  intro u hs V _ _ _ a ψ
  have := (D.mem u).C.clsFin 0
  exact eqvFn_finrank (GF D) (KPi D Lv u) V a ψ (fun c => (Lv u).y c) (Lv u).y_bij
    (fun c γ κ e => stab_transfer _ _ _ ((Lv u).y c) (hs c) γ κ e)
end Formalism.MainNotions.StandardLattice
