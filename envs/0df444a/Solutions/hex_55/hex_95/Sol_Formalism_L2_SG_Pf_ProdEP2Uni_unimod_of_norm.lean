-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.unimod_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:57:34.068134+00:00
-- url     : https://prove2.me/submissions/d3ab8dff-7896-4c70-b06b-576f2c20fd79

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_00.hex_13.Thm_Formalism_L2_SG_Pf_IndexCocycleOrbits_idxCocycle
import Theorems.hex_60.hex_db.Thm_Formalism_L2_SG_Pf_ProdEP2Core_cj_le
import Theorems.hex_8b.hex_b4.Thm_Formalism_L2_SG_Pf_ProdEP2Core_idxRatio_self
import Theorems.hex_79.hex_cd.Thm_Formalism_L2_SG_Pf_ProdEP2Core_relIndex_cj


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
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution {G : Type} [Group G] (A B' : Subgroup G) (s : G) (hAB' : A ≤ B') (hB : cj s B' = B')
    (hf : A.relIndex B' ≠ 0) : IdxRatio A (cj s A) = 1 := by
  have hA'le : cj s A ≤ B' := hB ▸ cj_le hAB'
  have hA'idx : (cj s A).relIndex B' = A.relIndex B' := by rw [← relIndex_cj s A B', hB]
  have e2 := idxCocycle G A (cj s A) B' hA'le (by rw [hA'idx]; exact hf)
  have e3 := idxCocycle G A A B' hAB' hf
  rw [idxRatio_self] at e3
  rw [e2, hA'idx, ← e3]
end Formalism.L2.SG.Pf.ProdEP2Uni
