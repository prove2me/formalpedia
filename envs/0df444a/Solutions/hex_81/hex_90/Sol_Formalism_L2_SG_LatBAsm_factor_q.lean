-- Prove2me | solution 1 for Formalism.L2.SG.LatBAsm.factor_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:25:53.388622+00:00
-- url     : https://prove2.me/submissions/3c1fdca9-88de-499d-843d-31bb3eb2eeec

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
import Theorems.hex_5e.hex_ed.Thm_Formalism_L2_SG_LatBAsm_factor_eq
import Theorems.hex_dc.hex_a1.Thm_Formalism_L2_SG_LatBAsm_absNorm_Iq
import Theorems.hex_58.hex_eb.Thm_P2M_Formalism_L2_SG_LatBAsm_relIndex__q_125f90a44562
import Theorems.hex_8f.hex_b1.Thm_Formalism_L2_SG_LatBAsm_g_eq_gS
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7e.hex_d5.Thm_Formalism_LogVandermondeBounds_StandardLattice_factor_eq
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos
import Theorems.hex_3e.hex_5e.Thm_Formalism_MainNotions_rdE_pos
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (w : Point D.host.E (D.R.rS + 1))
namespace Formalism.L2.SG.LatBAsm
theorem _root_.solution (q : Formalism.L2.SG.RealObj.FreeE w) :
    (D.host.ka / (X.B.g : ℝ) / Real.pi) ^ Fintype.card (InfinitePlace X.B.I.F) *
        (((Λq w q).relIndex ((Iq w q : Submodule (𝓞 D.host.E) D.host.E)).toAddSubgroup : ℕ) : ℝ) *
        ((FractionalIdeal.absNorm (Iq w q) : ℚ) : ℝ) *
        2⁻¹ ^ Fintype.card (InfinitePlace X.B.I.F) * √|(discr D.host.E : ℝ)| *
        ((D.host.rdE : ℝ) ^ hgt w q) ^ (2 * Fintype.card (InfinitePlace X.B.I.F)) = cfac w q := by
  have key := factor_eq X ((((Λq w q).relIndex ((Iq w q : Submodule (𝓞 D.host.E) D.host.E)).toAddSubgroup : ℕ) : ℝ) *
    ((FractionalIdeal.absNorm (Iq w q) : ℚ) : ℝ)) (hgt w q)
  rw [show ∀ a b c d e f' : ℝ, a * b * c * d * e * f' = a * (b * c) * d * e * f' from
    fun _ _ _ _ _ _ => by ring, key, relIndex_Λq, absNorm_Iq, g_eq_gS]
  have hrd : D.host.rdE ≠ 0 := (Formalism.MainNotions.LocalModelPeriodLattices.rdE_pos D).ne'
  have hg : ((Formalism.MainNotions.S.Lat.gS D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Formalism.MainNotions.LocalModelPeriodLattices.gS_pos D).ne'
  unfold cfac
  split_ifs <;> first | (exfalso; tauto) | (push_cast <;> field_simp <;> ring)
end Formalism.L2.SG.LatBAsm
