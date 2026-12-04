-- Prove2me | solution 1 for Formalism.L2.SG.ResidEvFree.residEv_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:35:22.315431+00:00
-- url     : https://prove2.me/submissions/202315b3-811b-4b83-8b16-54a6157d0519

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_SG_ResidEvFree_cycSplit_holds
import Theorems.hex_60.hex_d7.Thm_Formalism_L2_SG_ResidEvFree_splitsE_g
import Theorems.hex_88.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_split_clause
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_de.hex_bb.Thm_Formalism_MainNotions_S_discriminant_eq_base_sq
import Theorems.hex_23.hex_ed.Thm_Formalism_MainNotions_S_level_norm_one_mod_conductor
import Theorems.hex_ea.hex_40.Thm_Formalism_MainNotions_S_root_discriminant_ge_two
import Theorems.hex_58.hex_70.Thm_Formalism_MainNotions_S_splitsCompl_of_ncard
import Theorems.hex_20.hex_0b.Thm_Formalism_MainNotions_UnusedSlot33_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ResidEvFree
namespace Formalism.L2.SG.ResidEvFree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : S.ResidEv Fm :=
  ⟨0, fun x _ i => ⟨S.root_discriminant_ge_two _ (UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _),
    fun u => S.splitsCompl_of_ncard _ _ ((Fm.D x i).mem u).A.T_prime
      (Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.split_clause _ cycSplit_holds _ ((Fm.D x i).mem u).A.T_prime (S.level_norm_one_mod_conductor _ u)).2,
    splitsE_g _ 0, splitsE_g _ 1, S.discriminant_eq_base_sq _ (UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _)⟩⟩
end Formalism.L2.SG.ResidEvFree
