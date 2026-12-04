-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdConvCut2.prodConvNew_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:21:18.226792+00:00
-- url     : https://prove2.me/submissions/e87d585d-16d8-43fc-bc0b-3899545d49a7

import Mathlib
import Definitions.hex_e9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvNewTies
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PpPosTypGen
import Definitions.hex_3d.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalPositivity
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_b8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CanonicalAnalyticData
import Definitions.hex_96.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvNewHoldsGen
import Theorems.hex_ab.hex_a6.Thm_Formalism_L2_SG_Pf_ProdConvCut2_level_congr_mod_sq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_44.Thm_Formalism_L2_SG_Pf_LocalPositivity_jac_pos
import Theorems.hex_1c.hex_44.Thm_Formalism_L2_SG_Pf_LocalPositivity_localVolumeUnit_pos_and_ZZX_pos
import Theorems.hex_54.hex_35.Thm_Formalism_L2_SG_Pf_LocalPositivity_pp_pos_ord
import Theorems.hex_15.hex_a8.Thm_Formalism_L2_SG_Pf_ProdConvCut2_pp_pos_typ
import Theorems.hex_b9.hex_9e.Thm_Formalism_L2_SG_Pf_ProdConvCut2_prodConvNew_ties
import Theorems.hex_fb.hex_a6.Thm_Formalism_L2_SG_Pf_typFacts_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdConvCut2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol
namespace Formalism.L2.SG.Pf.ProdConvCut2
theorem _root_.solution {D : D7} (T : Formalism.L2.SG.SpectralTiesReal.STies D) (u u' : D.what₂.Word) :
    ProdConvNew T.X u u' T.ψ := by
  have hg : ∀ v, TypAt T.X v → 0 < gAt T.X v := fun v hv =>
    (Formalism.L2.SG.Pf.typFacts_holds T.X T.hb u u' ⟨v, hv⟩).1.pos
  have hUZ := Formalism.L2.SG.Pf.LocalPositivity.localVolumeUnit_pos_and_ZZX_pos T.X u u' T.ψ T.ψ_char T.ψ_std (level_congr_mod_sq D u u') hg
  refine prodConvNew_ties T u u' fun v => ⟨fun _ => (hUZ v).1, (hUZ v).2, fun l => ?_,
    Formalism.L2.SG.Pf.LocalPositivity.jac_pos T.X hg v⟩
  by_cases hv : TypAt T.X v
  · exact pp_pos_typ T u u' v hv l
  · exact Formalism.L2.SG.Pf.LocalPositivity.pp_pos_ord T.X u u' T.ψ T.ψ_char T.ψ_std hv l
end Formalism.L2.SG.Pf.ProdConvCut2
