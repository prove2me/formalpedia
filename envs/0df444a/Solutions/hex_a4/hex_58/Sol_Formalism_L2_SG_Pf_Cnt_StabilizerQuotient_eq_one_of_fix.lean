-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.eq_one_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:48.914389+00:00
-- url     : https://prove2.me/submissions/86f93cc5-fe22-42f7-b018-b6598a80a94b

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
import Theorems.hex_3b.hex_c5.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_fixes_upair
import Theorems.hex_3e.hex_71.Thm_Formalism_L2_SG_Pf_Cnt_PairSpanDimension_X_le_upair
import Theorems.hex_c0.hex_c1.Thm_Formalism_L2_SG_Pf_Cnt_PairSpanDimension_inf_orth
import Theorems.hex_e6.hex_79.Thm_Formalism_L2_SG_Pf_Cnt_PairSpanDimension_isCompl
import Theorems.hex_a5.hex_ca.Thm_Formalism_L2_SG_Pf_Cnt_PairSpanDimension_mem_orthK
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth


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
theorem _root_.solution (g : G0 F0) {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    (hn : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ NLam Λ (lf D F0)) {T' : D.host.E}
    (F' : LFlag (VS D) D.R.rS T') (hG : GZ T T' (ZhatL (lf D F0) F') ≠ 0) (hF : g • F' = F') : g = 1 := by
  have hU := fixes_upair g F' hF
  have hC := PairSpanDimension.isCompl F0 F' hG
  obtain ⟨-, -, hno⟩ := hn
  have hW : ∀ w ∈ orthK (VS D).hT (UPair D F0 F'), (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) w = w := by
    intro w hw
    have h1 : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) w - w ∈ F0.X := hno w (by
      rw [Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth]
      intro x hx
      exact (PairSpanDimension.mem_orthK.1 hw) x (PairSpanDimension.X_le_upair F0 F' hx))
    have h2 : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) w - w ∈ orthK (VS D).hT (UPair D F0 F') := by
      refine sub_mem ?_ hw
      rw [PairSpanDimension.mem_orthK] at hw ⊢
      intro x hx
      rw [← hU x hx, G0.hT]
      exact hw x hx
    have h3 : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) w - w ∈
        UPair D F0 F' ⊓ orthK (VS D).hT (UPair D F0 F') := ⟨PairSpanDimension.X_le_upair F0 F' h1, h2⟩
    rw [PairSpanDimension.inf_orth F0 F' hG, Submodule.mem_bot, sub_eq_zero] at h3
    exact h3
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  have hv : v ∈ UPair D F0 F' ⊔ orthK (VS D).hT (UPair D F0 F') := by
    rw [hC.sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  show (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (a + b) = a + b
  rw [map_add, hU a ha, hW b hb]
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
