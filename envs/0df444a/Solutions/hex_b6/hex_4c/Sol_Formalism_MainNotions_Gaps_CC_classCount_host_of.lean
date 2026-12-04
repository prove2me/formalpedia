-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.classCount_host_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:50.045887+00:00
-- url     : https://prove2.me/submissions/2220945c-7c3b-4966-99c5-15612339f6c8

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Theorems.hex_de.hex_64.Thm_Formalism_MainNotions_Gaps_CC_classCount_of
import Theorems.hex_a5.hex_b5.Thm_Formalism_MainNotions_Gaps_CC_host_sig
import Theorems.hex_e0.hex_1b.Thm_Formalism_MainNotions_Gaps_CC_host_genusSurj
import Theorems.hex_0a.hex_df.Thm_Formalism_MainNotions_Gaps_CC_Fib_fibCount
import Theorems.hex_80.hex_2c.Thm_Formalism_MainNotions_Gaps_CC_Idx_host_relIndex_Kstd_ne_zero
import Theorems.hex_0c.hex_93.Thm_Formalism_MainNotions_Gaps_CC_Idx_idxOK_host
import Theorems.hex_9a.hex_7a.Thm_Formalism_MainNotions_Gaps_CC_Stab_kFinite
import Theorems.hex_d5.hex_1a.Thm_Formalism_MainNotions_Gaps_CC_Stab_massSum
import Theorems.hex_c6.hex_19.Thm_Formalism_MainNotions_Gaps_LG_factStabTriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.StandardLattice Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.CC
theorem _root_.solution (hIn : HostGenusIn) : HostCount := by
  intro R H T pz piG hyp S
  letI := H.cmStar
  exact classCount_of (hostPar H T pz piG) R.f S Fib.fibCount (Idx.idxOK_host H T pz piG hyp)
    (Stab.kFinite (conjF H) (host_sig H) (fun φ a => emb_star H φ a) (hIn H R.k))
    (Stab.massSum (conjF H) (host_sig H) (fun φ a => emb_star H φ a) (hIn H R.k) (host_genusSurj H R.k))
    (factStabTriv H T pz piG hyp) (Idx.host_relIndex_Kstd_ne_zero H T pz piG hyp S)
end Formalism.MainNotions.Gaps.CC
