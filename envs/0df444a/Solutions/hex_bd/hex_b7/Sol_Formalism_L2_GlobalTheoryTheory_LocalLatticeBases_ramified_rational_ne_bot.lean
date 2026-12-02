-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rational_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:44:25.665307+00:00
-- url     : https://prove2.me/submissions/d77bd07f-06ce-4f4d-b7f9-8899afbd4017

import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Theorems.hex_0b.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_norm_preserves_rational_form
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (h : (D.mem u).A.Mram ≠ ⊥) : (D.fm u).ramSub ≠ ⊥ := by
  classical
  choose yv hyv using fun v j => norm_preserves_rational_form D u v (((D.fm u).lat 0).b j)
  let A : Matrix ((D.mem u).A.vT × ((D.fm u).lat 0).ι) ((D.fm u).lat 0).ι D.what₂.LL :=
    fun p j => ((D.fm u).lat 0).b.repr (yv p.1 j) p.2
  have hE : ∀ x : ((D.fm u).lat 0).V, (D.fm u).emb 0 x =
      ∑ i, D.what₂.embLL (((D.fm u).lat 0).b.repr x i) • (D.fm u).emb 0 (((D.fm u).lat 0).b i) := by
    intro x
    conv_lhs => rw [← ((D.fm u).lat 0).b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.map_smulₛₗ _ _ _
  have key : ∀ (v : (D.mem u).A.vT) (c : ((D.fm u).lat 0).ι → ℂ),
      (D.mem u).A.Nm v (∑ j, c j • (D.fm u).emb 0 (((D.fm u).lat 0).b j)) =
        ∑ i, ((A.map D.what₂.embLL) *ᵥ c) (v, i) • (D.fm u).emb 0 (((D.fm u).lat 0).b i) := by
    intro v c
    rw [map_sum]
    have hj : ∀ j, (D.mem u).A.Nm v (c j • (D.fm u).emb 0 (((D.fm u).lat 0).b j)) =
        c j • ∑ i, D.what₂.embLL (((D.fm u).lat 0).b.repr (yv v j) i) • (D.fm u).emb 0 (((D.fm u).lat 0).b i) := by
      intro j; rw [map_smul, ← hyv, ← hE (yv v j)]
    rw [Finset.sum_congr rfl fun j _ => hj j]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hli := ((D.fm u).emb_basis 0).1
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hzMu : z ∈ (D.mem u).A.Mu0 := hz.1
  rw [← (D.fm u).Fi_zero, ← ((D.fm u).emb_basis 0).2] at hzMu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hzMu
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hz0; rw [← hc]; simp
  have hAc : (A.map D.what₂.embLL) *ᵥ c = 0 := by
    funext p
    obtain ⟨v, i⟩ := p
    have hv : (D.mem u).A.Nm v z = 0 := by
      have : z ∈ ⨅ v, LinearMap.ker ((D.mem u).A.Nm v) := hz.2
      rw [Submodule.mem_iInf] at this; exact this v
    rw [← hc, key] at hv
    exact (Fintype.linearIndependent_iff.1 hli) _ hv i
  have hx : ∃ x : ((D.fm u).lat 0).ι → D.what₂.LL, x ≠ 0 ∧ A *ᵥ x = 0 := by
    by_contra hne
    push Not at hne
    have hker : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx; by_contra hx0; exact hne x hx0 hx
    obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective hker
    have hBA : LinearMap.toMatrix' g * A = 1 := by
      have h1 := congrArg LinearMap.toMatrix' hg
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h1
    have hBA' : (LinearMap.toMatrix' g).map D.what₂.embLL * A.map D.what₂.embLL = 1 := by
      rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
    apply hc0
    rw [← Matrix.one_mulVec c, ← hBA', ← Matrix.mulVec_mulVec, hAc, Matrix.mulVec_zero]
  obtain ⟨x, hx0, hAx⟩ := hx
  have hX0 : ∑ j, x j • ((D.fm u).lat 0).b j ≠ 0 := by
    intro h0
    exact hx0 (funext fun j => (Fintype.linearIndependent_iff.1 ((D.fm u).lat 0).b.linearIndependent) x h0 j)
  have hEX : (D.fm u).emb 0 (∑ j, x j • ((D.fm u).lat 0).b j) =
      ∑ j, (D.what₂.embLL ∘ x) j • (D.fm u).emb 0 (((D.fm u).lat 0).b j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => LinearMap.map_smulₛₗ _ _ _
  refine Submodule.ne_bot_iff _ |>.2 ⟨_, ?_, hX0⟩
  show (D.fm u).emb 0 (∑ j, x j • ((D.fm u).lat 0).b j) ∈ (D.mem u).A.Mram
  rw [hEX]
  refine ⟨?_, ?_⟩
  · rw [← (D.fm u).Fi_zero, ← ((D.fm u).emb_basis 0).2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · show _ ∈ ⨅ v, LinearMap.ker ((D.mem u).A.Nm v)
    rw [Submodule.mem_iInf]
    intro v
    rw [LinearMap.mem_ker, key]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ((A.map D.what₂.embLL) *ᵥ (D.what₂.embLL ∘ x)) (v, i) = 0 := by
      rw [← RingHom.map_mulVec, hAx, Pi.zero_apply, map_zero]
    rw [this, zero_smul]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
