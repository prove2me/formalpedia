-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCountEx.intLow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:47.10104+00:00
-- url     : https://prove2.me/submissions/7fc066c8-4865-4d83-a54c-ead37f393980

import Mathlib
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_0f.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MulConjApply
import Theorems.hex_54.hex_eb.Thm_Formalism_L2_SG_Pf_PCountEx_mem_of_adj
import Theorems.hex_f5.hex_cb.Thm_Formalism_L2_SG_Pf_PCount_isLo_inv
import Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_lo__b36284fb18a1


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
theorem _root_.solution {l : Matrix (Fin n) (Fin n) E} (h : TieN.IntLow Mp l) : TieN.IntLow Mp l⁻¹ := by
  have hlo : IsLo l := ⟨h.1, h.2.1⟩
  have hinv := isLo_inv hlo
  have hdet : l.det = 1 := det_lo' hlo
  refine ⟨hinv.1, hinv.2, fun a b => ?_⟩
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  exact mem_of_adj h.2.2 a b
end Formalism.L2.SG.Pf.PCountEx
