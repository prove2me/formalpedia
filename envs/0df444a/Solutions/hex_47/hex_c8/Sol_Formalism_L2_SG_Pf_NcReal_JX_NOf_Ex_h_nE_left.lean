-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex.h_nE_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:58.338231+00:00
-- url     : https://prove2.me/submissions/62ecb0d3-e43c-4f7e-a72d-823307a0cd97

import Mathlib
import Definitions.hex_ba.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PWOfInW
import Definitions.hex_15.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HSumRight
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Ex_h_sum_left
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_7a.hex_2e.Thm_Formalism_L2_SG_CntLocal_h_sum_left
import Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_h_sum_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Matrix
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E) (xs : Fin D.R.rS → (VS D).V)
  (M : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E)
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex
theorem _root_.solution (a : Fin D.R.rS) (y : (VS D).V) :
    (VS D).hT (nE X X0 a) y = ∑ c, star (X0 c a) * (VS D).hT (X.eX c) y := by
  unfold nE
  rw [h_sum_left]
end Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex
