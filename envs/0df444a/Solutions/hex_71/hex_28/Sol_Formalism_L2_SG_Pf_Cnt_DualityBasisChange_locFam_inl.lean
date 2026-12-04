-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.locFam_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:02:27.709431+00:00
-- url     : https://prove2.me/submissions/69ff2ce4-3d9e-46e7-9c5a-a71b0cb05381

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_66.hex_4e.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_frame_g_zero_inl
import Theorems.hex_3a.hex_08.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_none
import Theorems.hex_24.hex_63.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_some_inl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (L : LocSp D M) (p : PlF D) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (a : Fin (D.R.rS + 1)) :
    locFam L δ p F0 F' (Sum.inl a) = frFac δ p a • L.bc p (F0.fvec a) := by
  rcases h : (M p).split with _ | g
  · rw [locFam_none L p F0 F' h]
    exact frame_g_zero_inl L p F0 F' a
  · rw [locFam_some_inl L p F0 F' h]
    exact frame_g_zero_inl L p F0 F' a
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
