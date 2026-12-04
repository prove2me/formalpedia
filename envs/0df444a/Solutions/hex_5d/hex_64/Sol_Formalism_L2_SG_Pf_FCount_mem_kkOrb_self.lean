-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FCount.mem_kkOrb_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:00:11.593184+00:00
-- url     : https://prove2.me/submissions/718028eb-fc75-4110-b26d-8d8faebc0644

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
import Theorems.hex_d4.hex_67.Thm_Formalism_L2_SG_Pf_LocOrbCut_intLow_one
import Theorems.hex_3b.hex_26.Thm_Formalism_L2_SG_Pf_LocOrbCut_intUp_one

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
theorem solution (p : PlF D) (Y : MatP D p) : Y ∈ kkOrb M p Y := by
  exact ⟨1, 1, Formalism.L2.SG.Pf.LocOrbCut.intLow_one (M p), Formalism.L2.SG.Pf.LocOrbCut.intUp_one (M p), by
    rw [Matrix.one_mul, Matrix.mul_one]⟩
