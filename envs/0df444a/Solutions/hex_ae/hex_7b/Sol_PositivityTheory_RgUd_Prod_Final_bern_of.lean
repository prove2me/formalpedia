-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Final.bern_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:24.601481+00:00
-- url     : https://prove2.me/submissions/9b0be56a-cb2f-43ba-9c6e-77010d792cc6

import Definitions.hex_bb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
import Definitions.hex_9c.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_EigenInjectivity_SubInjective
import Definitions.hex_32.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_PositiveProducts_PosProdOf
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Definitions.hex_03.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_NormEqOneOfUnitarisable
import Definitions.hex_50.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralSub
import Definitions.hex_d5.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_BernOf
import Theorems.hex_6d.hex_ea.Thm_PositivityTheory_RgUd_Prod_Asm_bern_of_parts
import Theorems.hex_ed.hex_79.Thm_PositivityTheory_RgUd_Prod_CS_centralSub
import Theorems.hex_5c.hex_42.Thm_PositivityTheory_RgUd_Prod_CSel_centralSub
import Theorems.hex_0b.hex_55.Thm_PositivityTheory_RgUd_Prod_Eig_eigFilt
import Theorems.hex_b3.hex_73.Thm_PositivityTheory_RgUd_Prod_Eig_eigProd
import Theorems.hex_f0.hex_af.Thm_PositivityTheory_RgUd_Prod_LF_lfDeriv
import Theorems.hex_19.hex_ba.Thm_PositivityTheory_RgUd_Prod_Pos2_topProd_of
import Theorems.hex_97.hex_52.Thm_PositivityTheory_RgUd_Prod_Pos_posProd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Final
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Final
theorem _root_.solution (hT : DerivTop k) (hP : DerivPos k) (hL : GlobalTheory.RgGu.Leib.LeibnizOrd k) : BernAt k :=
  Asm.bern_of_parts k hT
    (Pos.posProd_of k hT hP hL (LF.lfDeriv k) (CSel.centralSub k) (Eig.eigProd k) (Eig.eigFilt k))
    (Pos2.topProd_of k hT hP hL (LF.lfDeriv k) (CSel.centralSub k) (Eig.eigProd k) (Eig.eigFilt k))
end PositivityTheory.RgUd.Prod.Final
