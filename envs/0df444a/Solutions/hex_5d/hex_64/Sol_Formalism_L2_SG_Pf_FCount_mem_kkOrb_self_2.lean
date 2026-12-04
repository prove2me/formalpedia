-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FCount.mem_kkOrb_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:49:21.268572+00:00
-- url     : https://prove2.me/submissions/5d92fa76-04f0-4e5f-b52b-0fb92216c33e

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
import Theorems.hex_d4.hex_67.Thm_Formalism_L2_SG_Pf_LocOrbCut_intLow_one
import Theorems.hex_3b.hex_26.Thm_Formalism_L2_SG_Pf_LocOrbCut_intUp_one
import Theorems.hex_40.hex_b6.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_intLow_one
import Theorems.hex_30.hex_82.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_intUp_one
import Theorems.hex_25.hex_50.Thm_Formalism_L2_SG_Pf_PCount_intLow_one
import Theorems.hex_57.hex_c7.Thm_Formalism_L2_SG_Pf_PCount_intUp_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp)
namespace Formalism.L2.SG.Pf.FCount
theorem _root_.solution (p : PlF D) (Y : MatP D p) : Y ∈ kkOrb M p Y :=
  ⟨1, 1, Formalism.L2.SG.Pf.LocOrbCut.intLow_one (M p), Formalism.L2.SG.Pf.LocOrbCut.intUp_one (M p), by
    rw [Matrix.one_mul, Matrix.mul_one]⟩
end Formalism.L2.SG.Pf.FCount
