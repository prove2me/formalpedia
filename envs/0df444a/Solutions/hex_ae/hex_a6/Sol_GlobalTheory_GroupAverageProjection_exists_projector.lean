-- Prove2me | solution 1 for GlobalTheory.GroupAverageProjection.exists_projector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:50.805782+00:00
-- url     : https://prove2.me/submissions/a0b191ab-1511-43b6-8b2c-19565584c9c0

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
import Theorems.hex_de.hex_3e.Thm_GlobalTheory_GroupAverageProjection_apply_mean
import Theorems.hex_4a.hex_c9.Thm_GlobalTheory_GroupAverageProjection_mean_apply_apply
import Theorems.hex_c2.hex_ca.Thm_GlobalTheory_GroupAverageProjection_mean_of_fixed
import Theorems.hex_bd.hex_0f.Thm_GlobalTheory_GroupAverageProjection_mean_sub_mem
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GroupAverageProjection
open GlobalTheory.PRep
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GroupAverageProjection
theorem _root_.solution (τ : Representation ℂ H V)
    (hτ : ∀ v, ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N, τ n v = v) :
    ∃ e : V →ₗ[ℂ] τ.invariants, (∀ v : τ.invariants, e v = v) ∧ (∀ k v, e (τ k v) = e v) ∧
      ∀ (N : Subgroup H) [Fintype (H ⧸ N)] (v : V), (∀ n ∈ N, τ n v = v) → (e v : V) = mean τ N v := by
  have hd : Disjoint τ.invariants (aug τ) := by
    have key : ∀ w ∈ aug τ, ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧
        ∀ M : Subgroup H, M ≤ N → M.Normal → ∀ [Fintype (H ⧸ M)], mean τ M w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, v, rfl⟩ := hw
        obtain ⟨N, h1, h2, h3⟩ := hτ v
        refine ⟨N, h1, h2, fun M hM _ _ => ?_⟩
        rw [map_sub, mean_apply_apply τ M (fun n hn => h3 n (hM hn)), sub_self]
      | zero => exact ⟨⊤, inferInstance, inferInstance, fun M _ _ _ => map_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨N, h1, h2, h3⟩ := hx
        obtain ⟨N', h1', h2', h3'⟩ := hy
        refine ⟨N ⊓ N', inferInstance, inferInstance, fun M hM hn _ => ?_⟩
        rw [map_add, h3 M (hM.trans inf_le_left) hn, h3' M (hM.trans inf_le_right) hn, add_zero]
      | smul c x _ hx =>
        obtain ⟨N, h1, h2, h3⟩ := hx
        exact ⟨N, h1, h2, fun M hM hn _ => by rw [map_smul, h3 M hM hn, smul_zero]⟩
    rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨N, h1, h2, h3⟩ := key w hw'
    letI : Fintype (H ⧸ N) := Fintype.ofFinite _
    rw [← mean_of_fixed τ N hw, h3 N le_rfl h1]
  have hc : Codisjoint τ.invariants (aug τ) := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨N, h1, h2, h3⟩ := hτ v
    letI : Fintype (H ⧸ N) := Fintype.ofFinite _
    have : v = mean τ N v - (mean τ N v - v) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (apply_mean τ N h3))
      (Submodule.mem_sup_right (mean_sub_mem τ N v))
  have hcomp : IsCompl τ.invariants (aug τ) := ⟨hd, hc⟩
  obtain ⟨e, he1, he2⟩ : ∃ e : V →ₗ[ℂ] τ.invariants, (∀ v : τ.invariants, e v = v) ∧ ∀ w ∈ aug τ, e w = 0 :=
    ⟨τ.invariants.linearProjOfIsCompl _ hcomp, fun v => Submodule.linearProjOfIsCompl_apply_left hcomp v,
      fun w hw => Submodule.linearProjOfIsCompl_apply_right hcomp ⟨w, hw⟩⟩
  refine ⟨e, he1, fun k v => ?_, fun N _ v hv => ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    exact he2 _ (Submodule.subset_span ⟨_, _, rfl⟩)
  · have h1 := he2 _ (mean_sub_mem τ N v)
    rw [map_sub, sub_eq_zero] at h1
    rw [← h1]
    exact congrArg Subtype.val (he1 ⟨_, apply_mean τ N hv⟩)
end GlobalTheory.GroupAverageProjection
