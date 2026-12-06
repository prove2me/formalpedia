-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.genToData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:33:50.675282+00:00
-- url     : https://prove2.me/submissions/2be21449-471c-49a1-bfbb-9f3bb74ae6e1

import Definitions.hex_b5.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DataExOf
import Definitions.hex_e5.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DiagCommOf
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution : GenToData := by
  intro E _ _ _ n π S T K W G h0 hb hr
  exact ⟨{ ι := G.ι, H := G.H, d := G.d, Γ := G.Γ, gen := G.gen
           comm := fun x y => Prod.ext (funext fun s => G.comm x y s) (h0 _ _ G.blk _ _).1
           commStar := fun x y => Prod.ext (funext fun s => G.commStar x y s) (h0 _ _ G.blk _ _).2
           β := G.βop, βcomm := G.βcomm, m := G.m, u := G.u, ucomm := G.ucomm, v := G.v, v_ne := G.v_ne, uv := G.uv
           eigv := fun x => ⟨G.c x G.i₀, G.vblk x⟩
           a₀ := G.a₀, a₀v := ⟨G.c G.a₀ G.i₀, G.a₀ne, (G.vblk G.a₀).1⟩
           bound := hb, read := hr }⟩
end PositivityTheory.Rg.BcB.F
