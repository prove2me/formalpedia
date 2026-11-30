-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.jnt_rank_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:38.081488+00:00
-- url     : https://prove2.me/submissions/dfa8e602-68e1-469d-bdeb-605ebe451d45

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_GlobalTheoryTheory_two_lt_level_prime
import Theorems.hex_1b.hex_27.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_duS_pos
import Theorems.hex_25.hex_6f.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_du_pos
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (Lv : LevelData D) (u : D.what₂.Word) (hN : D.NuFull)
    (hSet : product_first_zeroth_parts.HidaSetting D u) (h2 : product_first_zeroth_parts.Conclusion2 D u) (h4f : StandardLattice.Conclusion4f D Lv)
    (hg : StandardLattice.GBig D) (hs : ∀ i, StandardLattice.SplitsF D (D.host.g i)) (hsT : StandardLattice.SplitsF D (D.mem u).A.T)
    (hM : StandardLattice.Mu0Tie D u) (hDu : StandardLattice.FactDuStar D) : 0 < (D.div.Nu u).rank := by
  have hT := two_lt_level_prime D u hSet
  have h1 : (D.div.Nu u).rank = (D.mem u).A.du := hN.rank u
  rw [h1]
  exact jnt_du_pos D u h2 (jnt_duS_pos D Lv u h4f hg hs hsT hM hDu hT) hT
end Formalism.MainNotions.GlobalTheoryTheory
