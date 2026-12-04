-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.card_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:36.661435+00:00
-- url     : https://prove2.me/submissions/85cc1108-ce79-465e-a6a0-55136e3ca492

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
import Theorems.hex_6a.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_mem_Hsub_of_autF
import Theorems.hex_a5.hex_76.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_rho_mk
import Theorems.hex_77.hex_ce.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_rho_mem
import Theorems.hex_6e.hex_fd.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_rho_eq_iff
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_ef.hex_d9.Thm_Formalism_L2_SG_Pf_automorphism_induces_lattice_map
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_a6.hex_cb.Thm_automorphism_lattice_finite
import Theorems.hex_df.hex_2e.Thm_split_row_iso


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
theorem _root_.solution (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : IsRowLat D F0 Λ) :
    Finite (Hsub (F0 := F0) Λ ⧸ Nsub (F0 := F0) Λ) ∧
      Nat.card (Hsub (F0 := F0) Λ ⧸ Nsub (F0 := F0) Λ) = Nat.card (autLz D F0 Λ) := by
  let f : Hsub (F0 := F0) Λ ⧸ Nsub (F0 := F0) Λ → autLz D F0 Λ :=
    Quotient.lift (fun h => ⟨rho h.1, rho_mem h⟩) (fun a b hab =>
      Subtype.ext ((rho_eq_iff a b).2 (QuotientGroup.leftRel_apply.mp hab)))
  have hf : ∀ h : Hsub (F0 := F0) Λ, f (h : Hsub (F0 := F0) Λ ⧸ Nsub (F0 := F0) Λ) = ⟨rho h.1, rho_mem h⟩ :=
    fun _ => rfl
  have hinj : Function.Injective f := by
    intro q1 q2 e
    induction q1 using QuotientGroup.induction_on with
    | H a =>
      induction q2 using QuotientGroup.induction_on with
      | H b =>
        rw [hf, hf] at e
        exact QuotientGroup.eq.2 ((rho_eq_iff a b).1 (congrArg Subtype.val e))
  have hsurj : Function.Surjective f := by
    rintro ⟨φ, hφ⟩
    have hsplit := _root_.split_row_iso D u F0 Λ hΛ
    have hφ' := (Set.ext_iff.mp (Formalism.L2.SG.Pf.automorphism_induces_lattice_map D u F0 Λ hΛ hsplit) φ).1 hφ
    obtain ⟨β, hβ, hφβ⟩ := hφ'
    obtain ⟨h, rfl⟩ := mem_Hsub_of_autF (F0 := F0) hβ
    refine ⟨(QuotientGroup.mk h : Hsub (F0 := F0) Λ ⧸ Nsub (F0 := F0) Λ), ?_⟩
    refine Subtype.ext ?_
    show rho h.1 = φ
    funext q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [rho_mk]
      exact (hφβ x _).symm
  have hfin : (autLz D F0 Λ).Finite :=
    _root_.automorphism_lattice_finite D (D.sp.Y_sig 0) (D.mem u).A.T (D.mem u).A.T_prime.pos F0 Λ hΛ
  haveI := hfin.to_subtype
  exact ⟨Finite.of_injective f hinj, Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩⟩
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
