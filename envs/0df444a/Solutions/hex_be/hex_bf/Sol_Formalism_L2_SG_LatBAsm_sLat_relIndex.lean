-- Prove2me | solution 1 for Formalism.L2.SG.LatBAsm.sLat_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:20:00.624951+00:00
-- url     : https://prove2.me/submissions/e059405d-8a7a-4dcf-8d6d-9d74df859dfb

import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Theorems.hex_74.hex_c3.Thm_Formalism_L2_SG_LatBAsm_ddPow_eq
import Theorems.hex_c9.hex_e6.Thm_Formalism_L2_SG_LatBAsm_star_mem_ddPow
import Theorems.hex_16.hex_d1.Thm_Formalism_L2_SG_LatBAsm_qdPow_eq
import Theorems.hex_03.hex_92.Thm_Formalism_FourierDecayAlt_P_S6x1_mem_twLat
import Theorems.hex_b5.hex_d5.Thm_Formalism_FourierDecayAlt_P_S6x2_mem_twLat
import Theorems.hex_71.hex_fa.Thm_Formalism_FourierDecayAlt_P_S6x3_mem_twLat
import Theorems.hex_ed.hex_52.Thm_Formalism_FourierDecayAlt_P_S6x4_mem_twLat
import Theorems.hex_1e.hex_52.Thm_Formalism_FourierDecayAlt_P_S6x5_mem_twLat
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_33.hex_06.Thm_Formalism_FourierDecayAlt_P_twistedLatticeIndex
import Theorems.hex_88.hex_92.Thm_Formalism_FourierDecayAlt_P_unramRelative
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_51.hex_71.Thm_Formalism_MainNotions_LocalModelPeriodLattices_conjF_eq_complexConj
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_86.hex_12.Thm_Formalism_MainNotions_LocalModelPeriodLattices_unramE
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
namespace Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Places
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Places
section Self
variable {D : D7}
private theorem ddPow_ne_zero (h : ℕ) : ddPow D h ≠ 0 := by
  rw [ddPow_eq]
  exact inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr (Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI_ne_bot h))
end Self
section Norms
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
end Norms
section Const
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (w : Point D.host.E (D.R.rS + 1))
end Const
section Main
end Main
end Formalism.L2.SG.LatBAsm
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.LatBAsm
theorem _root_.solution (h : ℕ) (s : D.host.E) (hs : D.conjF s = s) (hs1 : s = 1 ∨ s = -1) :
    (Formalism.L2.SG.Pf.StabIntLat.sLat D h s hs).relIndex
      ((ddPow D h : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup) = gS D ^ D.R.f := by
  have := Formalism.MainNotions.LocalModelPeriodLattices.cmE D
  have hAc : Formalism.FourierDecayAlt.S6.ConjStable D.host.E (ddPow D h) := fun x hx => star_mem_ddPow h hx
  have hU := (Formalism.FourierDecayAlt.P.unramRelative D.host.E (Formalism.MainNotions.LocalModelPeriodLattices.unramE D)).2 (Formalism.MainNotions.S.Lat.gS D)
  have key : ∀ s' : ℕ, (∀ z : D.host.E, z + s * D.conjF z = z - (-1) ^ s' * D.conjF z) →
      (Formalism.L2.SG.Pf.StabIntLat.sLat D h s hs).relIndex
        ((ddPow D h : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup) = Formalism.MainNotions.S.Lat.gS D ^ D.R.f := by
    intro s' hz
    have h1 := (Formalism.FourierDecayAlt.P.twistedLatticeIndex D.host.E (ddPow D h) (Formalism.MainNotions.S.Lat.gS D) s' (ddPow_ne_zero h) hAc
      (Formalism.MainNotions.LocalModelPeriodLattices.gS_pos D) hU).1
    rw [Formalism.MainNotions.LocalModelPeriodLattices.deg_eq] at h1
    have e1 : Formalism.L2.SG.Pf.StabIntLat.sLat D h s hs = (Formalism.FourierDecayAlt.S6.twLat D.host.E (ddPow D h)
        (ddPow D h * FractionalIdeal.spanSingleton _ ((Formalism.MainNotions.S.Lat.gS D : ℕ) : D.host.E)) s').toAddSubgroup := by
      ext z
      rw [Submodule.mem_toAddSubgroup, Formalism.FourierDecayAlt.P.S6x1.mem_twLat, ← qdPow_eq, ← Formalism.MainNotions.LocalModelPeriodLattices.conjF_eq_complexConj, ← hz]
      rfl
    rw [e1]
    exact h1
  rcases hs1 with rfl | rfl
  · exact key 1 (fun z => by ring)
  · exact key 0 (fun z => by ring)
end Formalism.L2.SG.LatBAsm
