-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.v3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:14:56.172371+00:00
-- url     : https://prove2.me/submissions/30b603c7-d774-497f-a680-983411ddd135

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_4d.Thm_Formalism_L2_SG_Pf_Cnt_R3_XS_le_X
import Theorems.hex_a6.hex_c7.Thm_Formalism_L2_SG_Pf_Cnt_R3_indep4
import Theorems.hex_98.hex_74.Thm_Formalism_L2_SG_Pf_Cnt_R3_uus_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution {v : (VS D).V} (hX : v ∈ F'.fl.X) (hv : v ∈ UUS D F0 F') : v ∈ XS D F'.fl := by
  obtain ⟨x1, hx1, o, x2, hx2, o', h⟩ := uus_coord D F0 F' hv
  have h0 : x1 + algebraMap (𝓞 D.host.E) D.host.E o • F0.z +
      ((x2 - v) + algebraMap (𝓞 D.host.E) D.host.E o' • F'.fl.z) = 0 := by
    rw [h]; abel
  have := (indep4 hw (XS_le_X D F0 hx1) (F'.fl.X.sub_mem (XS_le_X D F'.fl hx2) hX) h0).2.2.1
  rw [sub_eq_zero] at this
  rw [← this]; exact hx2
end Formalism.L2.SG.Pf.Cnt.R3
