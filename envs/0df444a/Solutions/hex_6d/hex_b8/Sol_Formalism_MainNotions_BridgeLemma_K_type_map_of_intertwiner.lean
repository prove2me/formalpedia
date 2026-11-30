-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.K_type_map_of_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:53:26.562409+00:00
-- url     : https://prove2.me/submissions/b928b52a-2370-4957-a3b7-f4e47c135c47

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (ε : Fin n → Bool) (σ₁ σ₂ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (U V : H →L[ℂ] H)
    (hUV : ∀ v, U (V v) = v) (hVU : ∀ v, V (U v) = v)
    (hint : ∀ g ∈ Formalism.REAL.Kset ε, ∀ v, σ₁ g (U v) = U (σ₂ g v)) (Λ : Fin n → ℝ) (S : Submodule ℂ H)
    (hS : IsKTypeOf ε σ₂ Λ S) : IsKTypeOf ε σ₁ Λ (S.map (U : H →ₗ[ℂ] H)) := by
  obtain ⟨hfd, hst, hirr, ⟨u0, hu0S, hu0, hw0⟩, hdom⟩ := hS
  have hUVid : (U : H →ₗ[ℂ] H).comp (V : H →ₗ[ℂ] H) = LinearMap.id := LinearMap.ext fun v => hUV v
  have hback : ∀ g ∈ Formalism.REAL.Kset ε, ∀ s, σ₂ g (V s) = V (σ₁ g s) := by
    intro g hg s
    have h := hint g hg (V s)
    rw [hUV] at h
    rw [h, hVU]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · haveI := hfd
    infer_instance
  · intro g hg v hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [ContinuousLinearMap.coe_coe, hint g hg u]
    exact Submodule.mem_map_of_mem (hst g hg u hu)
  · intro S' hle hS'
    have hT : S'.map (V : H →ₗ[ℂ] H) ≤ S := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := ht
      obtain ⟨u, hu, rfl⟩ := hle hs
      simpa [hVU] using hu
    have hTst : IsKStableOn ε σ₂ (S'.map (V : H →ₗ[ℂ] H)) := by
      intro g hg t ht
      obtain ⟨s, hs, rfl⟩ := ht
      rw [ContinuousLinearMap.coe_coe, hback g hg s]
      exact Submodule.mem_map_of_mem (hS' g hg s hs)
    have hround : (S'.map (V : H →ₗ[ℂ] H)).map (U : H →ₗ[ℂ] H) = S' := by
      rw [← Submodule.map_comp, hUVid, Submodule.map_id]
    rcases hirr _ hT hTst with h | h
    · left
      rw [← hround, h, Submodule.map_bot]
    · right
      rw [← hround, h]
  · refine ⟨U u0, Submodule.mem_map_of_mem hu0S, ?_, ?_⟩
    · intro h
      apply hu0
      rw [← hVU u0, h, map_zero]
    · intro θ hθ
      rw [hint _ hθ u0, hw0 θ hθ, map_smul]
  · intro μ v hv hv0 hw
    obtain ⟨u, hu, rfl⟩ := hv
    refine hdom μ u hu ?_ ?_
    · intro h
      apply hv0
      rw [h, map_zero]
    · intro θ hθ
      have h := hw θ hθ
      rw [ContinuousLinearMap.coe_coe, hint _ hθ u] at h
      have h2 := congrArg (fun z => V z) h
      simp only [hVU, map_smul] at h2
      exact h2
end Formalism.MainNotions.BridgeLemma
