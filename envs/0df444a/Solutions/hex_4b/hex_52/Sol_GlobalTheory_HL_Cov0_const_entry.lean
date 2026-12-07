-- Prove2me | solution 1 for GlobalTheory.HL.Cov0.const_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:37.239488+00:00
-- url     : https://prove2.me/submissions/275e2169-71f9-4e58-a733-dd818adc3356

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_5c.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartCG
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinates
import Definitions.hex_6b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StMatSpec
import Definitions.hex_29.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatEqOfIndep
import Definitions.hex_ca.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StMatIntIff
import Definitions.hex_06.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralStabiliserNormalisedHaar
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_5e.hex_ed.Thm_Formalism_L2_SG_LatBAsm_factor_eq
import Theorems.hex_7e.hex_d5.Thm_Formalism_LogVandermondeBounds_StandardLattice_factor_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos
import Theorems.hex_3e.hex_5e.Thm_Formalism_MainNotions_rdE_pos
import Theorems.hex_b8.hex_c9.Thm_GlobalTheory_RealPlaces_absNorm_ddS
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.Cov0
namespace GlobalTheory.HL.Cov0
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (h : ℕ), ddS D ≠ 0 ∧ (D.host.ka / (X.B.g : ℝ) / Real.pi) ^ Fintype.card (InfinitePlace X.B.I.F) * ((FractionalIdeal.absNorm (ddS D ^ (-(h : ℤ))) : ℚ) : ℝ) * 2⁻¹ ^ Fintype.card (InfinitePlace X.B.I.F) * √|(discr D.host.E : ℝ)| * ((D.host.rdE : ℝ) ^ h) ^ (2 * Fintype.card (InfinitePlace X.B.I.F)) = ((X.B.g : ℝ) ^ D.R.f)⁻¹ := by
  intro D X h
  have hrd : 0 < D.host.rdE := Formalism.MainNotions.LocalModelPeriodLattices.rdE_pos D
  have hN := GlobalTheory.RealPlaces.absNorm_ddS D
  have hdd : ddS D ≠ 0 := by
    intro h0
    rw [h0, map_zero, Rat.cast_zero] at hN
    exact (pow_pos hrd _).ne' hN.symm
  refine ⟨hdd, ?_⟩
  rw [Formalism.L2.SG.LatBAsm.factor_eq X _ h, map_zpow₀, Rat.cast_zpow, hN]
  have hg : (0 : ℝ) < X.B.g := by
    rw [X.g_eq]
    exact_mod_cast Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  rw [zpow_neg, zpow_natCast, ← pow_mul]
  field_simp
end GlobalTheory.HL.Cov0
