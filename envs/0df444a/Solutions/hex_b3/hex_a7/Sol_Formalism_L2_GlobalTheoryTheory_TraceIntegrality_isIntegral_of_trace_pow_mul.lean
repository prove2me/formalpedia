-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isIntegral_of_trace_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:10:52.078331+00:00
-- url     : https://prove2.me/submissions/85ad6ffe-3040-4a9b-8c4d-b5d59bc7d794

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (E : Type) [Field E] [NumberField E] (x : E)
    (h : ∀ (n : ℕ) (b : 𝓞 E), Algebra.trace ℚ E (x ^ n * (b : E)) ∈ (algebraMap ℤ ℚ).range) :
    IsIntegral ℤ x := by
  classical
  let B := Algebra.traceForm ℚ E
  let b0 := NumberField.integralBasis E
  let Dl : Submodule ℤ E := B.dualSubmodule (Submodule.span ℤ (Set.range b0))
  have hDl : Dl = Submodule.span ℤ (Set.range (B.dualBasis (traceForm_nondegenerate ℚ E) b0)) :=
    LinearMap.BilinForm.dualSubmodule_span_of_basis B _ b0
  have hDfg : Dl.FG := by
    rw [hDl]; exact Submodule.fg_span (Set.finite_range _)
  let N : Submodule ℤ E := Submodule.span ℤ (Set.range (fun p : ℕ × 𝓞 E => x ^ p.1 * (p.2 : E)))
  have hND : N ≤ Dl := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨n, b⟩, rfl⟩
    intro y hy
    rw [NumberField.mem_span_integralBasis] at hy
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨z, hz⟩ := h n (b * c)
    refine Submodule.mem_one.2 ⟨z, ?_⟩
    rw [hz]
    show _ = Algebra.trace ℚ E (x ^ n * (b : E) * (c : E))
    push_cast [mul_assoc]
    rfl
  have hNfg : N.FG := by
    have hn : IsNoetherian ℤ Dl := isNoetherian_of_fg_of_noetherian Dl hDfg
    exact isNoetherian_submodule.1 hn N hND
  have hN0 : N ≠ ⊥ := by
    intro h0
    have : x ^ 0 * ((1 : 𝓞 E) : E) ∈ N := Submodule.subset_span ⟨(0, 1), rfl⟩
    rw [h0] at this
    simp at this
  refine isIntegral_of_smul_mem_submodule (A := E) N hN0 hNfg x fun n hn => ?_
  refine Submodule.span_induction (p := fun n _ => x • n ∈ N) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨⟨k, b⟩, rfl⟩
    refine Submodule.subset_span ⟨(k + 1, b), ?_⟩
    show x ^ (k + 1) * (b : E) = x * (x ^ k * (b : E))
    ring
  · simp
  · intro a b _ _ ha hb; rw [smul_add]; exact add_mem ha hb
  · intro r a _ ha; rw [smul_comm]; exact N.smul_mem r ha
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
