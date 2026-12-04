-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.rho_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:55.28988+00:00
-- url     : https://prove2.me/submissions/2afa0e8e-aa57-44b5-90b0-923a4e0c0bd3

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
import Theorems.hex_ab.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_G0_symm_fix_X
import Theorems.hex_a5.hex_76.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_rho_mk
import Theorems.hex_aa.hex_f1.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_mem_perp_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_04.hex_6e.Thm_PI_UnitaryGroupMassFormula_CntFormula_Xa_le_X
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (a b : Hsub (F0 := F0) Λ) :
    rho a.1 = rho b.1 ↔ a⁻¹ * b ∈ Nsub (F0 := F0) Λ := by
  set A : (VS D).V ≃ₗ[D.host.E] (VS D).V := a.1.1 with hA
  set B : (VS D).V ≃ₗ[D.host.E] (VS D).V := b.1.1 with hB
  have hn : (((a⁻¹ * b : Hsub (F0 := F0) Λ) : G0 F0) : (VS D).V ≃ₗ[D.host.E] (VS D).V) = A⁻¹ * B := rfl
  have hAX : ∀ y ∈ F0.X, A.symm y = y := fun y hy => G0.symm_fix_X a.1 hy
  have key : (∀ x ∈ perpS (VS D) F0.X, B x - A x ∈ F0.X) ↔ a⁻¹ * b ∈ Nsub (F0 := F0) Λ := by
    constructor
    · intro h
      show (((a⁻¹ * b : Hsub (F0 := F0) Λ) : G0 F0) : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ N0 F0 Λ
      rw [hn]
      refine ⟨⟨⟨(Formalism.HermitianLatticesTheory.isom _).mul_mem ((Formalism.HermitianLatticesTheory.isom _).inv_mem (G0.isom a.1)) (G0.isom b.1), ?_⟩, ?_, ?_⟩,
        fun i => ?_, ?_⟩
      · exact (a⁻¹ * b).2
      · intro j x hx
        have hxX : x ∈ F0.X := PI.UnitaryGroupMassFormula.CntFormula.Xa_le_X F0 (j + 1) hx
        have : (A⁻¹ * B) x = x := G0.fix_X (a⁻¹ * b).1 hxX
        rw [this, sub_self]
        exact Submodule.zero_mem _
      · intro x hx
        have hx' : x ∈ perpS (VS D) F0.X := mem_perp_iff.2 hx
        have h1 := h x hx'
        show A.symm (B x) - x ∈ F0.X
        have e : A.symm (B x) - x = A.symm (B x - A x) := by
          rw [map_sub, LinearEquiv.symm_apply_apply]
        rw [e, hAX _ h1]
        exact h1
      · exact G0.fix_e (a⁻¹ * b).1 i
      · exact G0.isometry_fix_flagAnisotropicVector_of_fix_frame (a⁻¹ * b).1
    · intro h x hx
      obtain ⟨⟨-, -, hno⟩, -, -⟩ := h
      rw [hn] at hno
      have h1 := hno x (mem_perp_iff.1 hx)
      have e : B x - A x = A (A.symm (B x) - x) := by
        rw [map_sub, LinearEquiv.apply_symm_apply]
      rw [e]
      have h1' : A.symm (B x) - x ∈ F0.X := h1
      rw [G0.fix_X a.1 h1']
      exact h1'
  rw [← key]
  constructor
  · intro h x hx
    have := congrFun h (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [rho_mk, rho_mk, Submodule.Quotient.eq] at this
    have h2 : A x - B x ∈ F0.X := this
    have h3 := neg_mem h2
    rwa [neg_sub] at h3
  · intro h
    funext q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [rho_mk, rho_mk, Submodule.Quotient.eq]
      have h2 := neg_mem (h x.1 x.2)
      rw [neg_sub] at h2
      exact h2
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
