-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCountEx.intUp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:49.378796+00:00
-- url     : https://prove2.me/submissions/af592cfa-77ed-4cc7-be7e-9940d2677f2d

import Mathlib
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_0f.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MulConjApply
import Theorems.hex_54.hex_eb.Thm_Formalism_L2_SG_Pf_PCountEx_mem_of_adj
import Theorems.hex_24.hex_28.Thm_Formalism_L2_SG_Pf_PCount_isUp_inv
import Theorems.hex_93.hex_56.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_up__a51701399162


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
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCountEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {Mp : Loc.Model F E} {n : ℕ}
namespace Formalism.L2.SG.Pf.PCountEx
theorem _root_.solution {l : Matrix (Fin n) (Fin n) E} (h : TieN.IntUp Mp l) : TieN.IntUp Mp l⁻¹ := by
  have hup : IsUp l := ⟨h.1, fun a b hab => h.2.1 b a hab⟩
  have hinv := isUp_inv hup
  have hdet : l.det = 1 := det_up' hup
  refine ⟨hinv.1, fun a b hab => hinv.2 b a hab, fun a b => ?_⟩
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  exact mem_of_adj h.2.2 a b
end Formalism.L2.SG.Pf.PCountEx
