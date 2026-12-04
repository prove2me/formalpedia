-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.unipotent_frame_fixer_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:20:18.494197+00:00
-- url     : https://prove2.me/submissions/d9228fa9-937a-45b9-9fe7-8157e5522cd0

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
import Theorems.hex_01.hex_59.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_mem_orth_iff
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
theorem _root_.solution {k : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hk : k ∈ unipotentFrameFixers F0) :
    (∀ x y, (VS D).hT (k x) (k y) = (VS D).hT x y) ∧
      (∀ w, (∀ x ∈ F0.X, (VS D).hT x w = 0) → k w - w ∈ F0.X) ∧ (∀ a, k (F0.e a) = F0.e a) ∧ k F0.z = F0.z := by
  obtain ⟨hiso, -, hperp, he, hz⟩ := hk
  exact ⟨hiso, fun w hw => hperp w ((mem_orth_iff _ w).2 hw), he, hz⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
