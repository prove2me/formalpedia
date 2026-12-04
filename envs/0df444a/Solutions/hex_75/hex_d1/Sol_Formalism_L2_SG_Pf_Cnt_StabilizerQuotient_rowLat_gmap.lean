-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.rowLat_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:14.482151+00:00
-- url     : https://prove2.me/submissions/90761b23-d4f9-4655-b112-74bfc0e0bb8b

import Mathlib
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ca.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_UnimodularOfMemGenusOrtho
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Theorems.hex_bb.hex_a7.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_G0_mapFlag
import Theorems.hex_a4.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_isLattice_gmap
import Theorems.hex_b0.hex_9f.Thm_Formalism_HermitianLattices_Ext_L3_loc_gmap
import Theorems.hex_3c.hex_0d.Thm_Formalism_L2_SG_Pf_IsFixedConv_mapL
import Theorems.hex_3e.hex_96.Thm_Formalism_L2_SG_Pf_IsLift_mapL
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_SG_Pf_XLam_mapL
import Theorems.hex_5a.hex_2a.Thm_Formalism_L2_SG_Pf_XS_mapFlag
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_03.hex_ec.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_dual_gmap_26cec8bbfb30


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
theorem _root_.solution (g : G0 F0) {Λ : Submodule (𝓞 D.host.E) (VS D).V} (h : IsRowLat D F0 Λ) :
    IsRowLat D F0 (Formalism.HermitianLatticesTheory.gmap (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ) := by
  obtain ⟨⟨hL, hG⟩, ⟨hL', hU, hLift, hFC⟩, hX⟩ := h
  have hβ := G0.isom g
  have hl := G0.lf g
  refine ⟨⟨Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets.isLattice_gmap _ hL, fun p hp => ?_⟩,
    ⟨Formalism.HermitianLattices.Ext.L3.LocalizedFibreSets.isLattice_gmap _ hL', ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨k, hk, hkL⟩ := hG p hp
    refine ⟨(g : (VS D).V ≃ₗ[D.host.E] (VS D).V) * k, (Formalism.HermitianLatticesTheory.isom _).mul_mem hβ hk, ?_⟩
    rw [gmap_mul_sat, hkL, Formalism.HermitianLattices.Ext.L3.loc_gmap]
  · unfold Formalism.HermitianLatticesTheory.IsUnimodular
    rw [Formalism.MainNotions.BridgeLemma₂.c3sub_dual_gmap _ _ hβ, hU]
  · rw [← hl]
    exact (IsLift_mapL _ hβ Λ _).2 hLift
  · rw [← hl]
    exact (IsFixedConv_mapL _ hβ _ Λ _).2 hFC
  · rw [← hl, XLam_mapL _ hβ, hX]
    conv_rhs => rw [← G0.mapFlag g]
    rw [XS_mapFlag]
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
