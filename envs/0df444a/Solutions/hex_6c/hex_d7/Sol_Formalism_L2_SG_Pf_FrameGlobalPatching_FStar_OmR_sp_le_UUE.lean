-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.sp_le_UUE
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:34:26.456815+00:00
-- url     : https://prove2.me/submissions/2192f664-a02c-48d5-bcd2-800653d3fe8c

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_04.hex_c6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_cs
import Theorems.hex_c5.hex_14.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_last
import Theorems.hex_6c.hex_6c.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_z__mem_UUE_8948550a98dd
import Theorems.hex_43.hex_6d.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E}
theorem solution (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F' : LFlag S r T') (hF' : IsLift Λ F') :
    Submodule.span E (Set.range F'.fl.fvec) ≤ UUE Λ F F' := by
  rw [Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  refine Fin.lastCases ?_ (fun i => ?_) b
  · rw [fvec_last]; exact z'_mem_UUE F F' hF'
  · rw [fvec_cs]
    exact PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE' S Λ hΛ F F' (Submodule.subset_span ⟨i, rfl⟩)
