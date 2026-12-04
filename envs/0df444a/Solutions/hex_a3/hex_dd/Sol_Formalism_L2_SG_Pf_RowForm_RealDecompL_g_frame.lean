-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompL.g_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:12:13.262275+00:00
-- url     : https://prove2.me/submissions/da7b675a-e5cf-43e3-847f-3d4ae55c6d7a

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_36.hex_12.Thm_Formalism_L2_SG_Pf_g_value_function
import Theorems.hex_c5.hex_31.Thm_Formalism_L2_SG_TermDef_Gt_mk
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
theorem _root_.solution (t : TermOp.GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') :
    t.G = Gval (lf D (X.Fu u)) t.frame :=
  TermDef.Gt_mk (Pf.g_value_function _ _ _) ⟨t.frame, t.rep.2.2.2.2⟩
end Formalism.L2.SG.Pf.RowForm.RealDecompL
