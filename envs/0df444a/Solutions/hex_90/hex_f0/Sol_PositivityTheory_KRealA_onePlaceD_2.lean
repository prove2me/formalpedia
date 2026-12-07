-- Prove2me | solution 2 for PositivityTheory.KRealA.onePlaceD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:59:27.69718+00:00
-- url     : https://prove2.me/submissions/54b761f3-c246-43a4-b4e6-6e1f0593d380

import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_ed.hex_99.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_Tensor
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Theorems.hex_31.hex_36.Thm_PositivityTheory_KRealA_fock_second_action_eq_derivation
import Theorems.hex_c3.hex_21.Thm_PositivityTheory_KRealA_scalarEnd_of
import Theorems.hex_68.hex_56.Thm_PositivityTheory_KRealA_rank_pol
import Theorems.hex_cc.hex_59.Thm_PositivityTheory_KRealA_thetaMk_first_action_trace
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_12.hex_36.Thm_PositivityTheory_KReal_coreLM
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockQuot ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.KRealA
namespace PositivityTheory.KRealA
theorem _root_.solution (D : RealData) (h : D.Hyp) :
    ∃ (N : GKMod D.R D.S) (p : Pol D.P D.Q D.R D.S →ₗ[ℂ] N.V) (p' : Pol D.P' D.Q' D.R D.S →ₗ[ℂ] N.V),
      IsLift ((D.κ : ℚ) / 2) 0 N p ∧ IsLift (-((D.κ : ℚ) / 2)) ((D.κ : ℚ) / 2) N p' ∧ Formalism.MainNotions.SchurIrreducible.IrrGK N ∧ ScalarEnd N := by
  obtain ⟨Pi, _, _, act, π, π', hπ, hπ', h1, h2, hn, hirr⟩ := PositivityTheory.KReal.coreLM D h
  have c1 : (((D.κ : ℚ) / 2 : ℚ) : ℂ) = (D.κ : ℂ) / 2 := by push_cast; rfl
  have c2 : ((-((D.κ : ℚ) / 2) : ℚ) : ℂ) = -((D.κ : ℂ) / 2) := by push_cast; rfl
  let p : Pol D.P D.Q D.R D.S →ₗ[ℂ] Pi := π ∘ₗ thMkC _ _ _ _ _
  let p' : Pol D.P' D.Q' D.R D.S →ₗ[ℂ] Pi := π' ∘ₗ thMkC _ _ _ _ _
  have hp : Function.Surjective p := hπ.comp (Submodule.mkQ_surjective _)
  have hp' : Function.Surjective p' := hπ'.comp (Submodule.mkQ_surjective _)
  have ha : ∀ W f, act W (p f) = p (fockAct2 _ _ _ _ W f) := fun W f => by
    rw [← fock_second_action_eq_derivation]
    exact (h1 W _).symm
  have ha' : ∀ W f, act W (p' f) = p' (fockAct2 _ _ _ _ W f) + ((D.κ : ℂ) / 2 * W.trace) • p' f := fun W f => by
    rw [← fock_second_action_eq_derivation]
    refine (h2 W _).symm.trans ?_
    have e : PositivityTheory.KReal.opV' D W (thMkC _ _ _ _ _ f) =
        thMkC _ _ _ _ _ (FockH1Action.fockAct2 _ _ _ _ W f) + ((D.κ : ℂ) / 2 * W.trace) • thMkC _ _ _ _ _ f := rfl
    rw [e, map_add, map_smul]
    rfl
  have hI : Formalism.MainNotions.SchurIrreducible.IrrGK (gkImage p hp act ha) := ⟨hn, hirr⟩
  refine ⟨gkImage p hp act ha, p, p', ⟨hp, fun X f => ?_, fun Y f => ?_⟩, ⟨hp', fun X f => ?_, fun Y f => ?_⟩, hI,
    scalarEnd_of _ hI ((LinearMap.rank_le_of_surjective p hp).trans (rank_pol _ _ _ _))⟩
  · rw [c1]
    exact (congrArg π (thetaMk_first_action_trace _ X f)).trans (map_smul π _ _)
  · rw [Rat.cast_zero, zero_mul, zero_smul, add_zero]
    exact ha Y f
  · rw [c2]
    exact (congrArg π' (thetaMk_first_action_trace _ X f)).trans (map_smul π' _ _)
  · rw [c1]
    exact ha' Y f
end PositivityTheory.KRealA
