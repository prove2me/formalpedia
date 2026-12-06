-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.GaPlusTh_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:46:13.79743+00:00
-- url     : https://prove2.me/submissions/6339dc7b-3461-4ace-80b1-4657861fac50

import Mathlib
import Definitions.hex_0c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossOfComp
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
import Definitions.hex_54.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GaPlusThHolds
import Theorems.hex_ae.hex_ce.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_LiftOrb_holds
import Theorems.hex_32.hex_83.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_gaPlusTh_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
open Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) : GaPlusTh M δ u u' :=
  gaPlusTh_of LiftOrb_holds M δ u u'
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
