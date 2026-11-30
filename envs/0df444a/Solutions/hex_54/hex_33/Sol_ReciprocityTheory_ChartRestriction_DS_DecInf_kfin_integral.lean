-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.kfin_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:04:49.69305+00:00
-- url     : https://prove2.me/submissions/b51a7721-f49b-4857-9ad9-835e79cbf7c7

import Definitions.hex_b8.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ContinuousDSWOrbit
import Definitions.hex_9b.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FinAlgSepKG
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
import Theorems.hex_62.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_intK
import Theorems.hex_ef.hex_80.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_orbitK_continuous
import Theorems.hex_ba.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_toMK_mul_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG
import Theorems.hex_74.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_Kset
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
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (u : H) {α : C(S7.KG ε, ℂ)} (hα : Mult1.Down.KF.Fin2 α) :
    Formalism.MainNotions.S.IsKFin ε σ (∫ k, α k • σ (S7.toMK k) u ∂(S7.muK ε)) := by
  classical
  have := S7.compactSpace_KG ε
  set x := ∫ k, α k • σ (S7.toMK k) u ∂(S7.muK ε)
  obtain ⟨ι, _, a, β, hab⟩ := hα
  have hint : ∀ γ : C(S7.KG ε, ℂ), Integrable (fun k => γ k • σ (S7.toMK k) u) (S7.muK ε) := fun γ =>
    intK (γ.continuous.smul (orbitK_continuous hσ u))
  set T : Submodule ℂ H := Submodule.span ℂ (Set.range fun i => ∫ κ, β i κ • σ (S7.toMK κ) u ∂(S7.muK ε))
  have hT : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have key : ∀ k₀ : S7.KG ε, σ (S7.toMK k₀) x ∈ T := by
    intro k₀
    have e1 : σ (S7.toMK k₀) x = ∫ k, α k • σ (S7.toMK (k₀ * k)) u ∂(S7.muK ε) := by
      rw [← (σ (S7.toMK k₀)).integral_comp_comm (hint α)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [map_smul, toMK_mul_apply hσ]
    set f : S7.KG ε → H := fun κ => α (k₀⁻¹ * κ) • σ (S7.toMK κ) u
    have e2 : ∫ k, α k • σ (S7.toMK (k₀ * k)) u ∂(S7.muK ε) = ∫ κ, f κ ∂(S7.muK ε) := by
      rw [← integral_mul_left_eq_self f k₀]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [f, inv_mul_cancel_left]
    have e3 : ∫ κ, f κ ∂(S7.muK ε) =
        ∑ i, a i k₀⁻¹ • ∫ κ, β i κ • σ (S7.toMK κ) u ∂(S7.muK ε) := by
      have : f = fun κ => ∑ i, a i k₀⁻¹ • (β i κ • σ (S7.toMK κ) u) := by
        funext κ
        simp only [f, hab, Finset.sum_smul, smul_smul]
      rw [this]
      show ∫ κ, ∑ i, a i k₀⁻¹ • (β i κ • σ (S7.toMK κ) u) ∂(S7.muK ε) = _
      rw [integral_finsetSum Finset.univ (f := fun i κ => a i k₀⁻¹ • (β i κ • σ (S7.toMK κ) u))
        (fun i _ => (hint (β i)).smul (a i k₀⁻¹))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul]
    rw [e1, e2, e3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set S : Submodule ℂ H := Submodule.span ℂ (Set.range fun k : S7.KG ε => σ (S7.toMK k) x)
  have hST : S ≤ T := Submodule.span_le.2 fun v ⟨k, hk⟩ => hk ▸ key k
  refine ⟨S, Submodule.finiteDimensional_of_le hST, ?_, ?_⟩
  · have : σ (S7.toMK (1 : S7.KG ε)) x = x := by
      rw [show S7.toMK (1 : S7.KG ε) = 1 from rfl, hσ.1.1]
      rfl
    exact this ▸ Submodule.subset_span ⟨1, rfl⟩
  · intro g hg v hv
    obtain ⟨k', rfl⟩ := ffa_Kset (ε := ε) hg
    have hle : S ≤ S.comap (σ (S7.toMK k')) := Submodule.span_le.2 fun w ⟨k, hk⟩ => by
      rw [← hk]
      show σ (S7.toMK k') (σ (S7.toMK k) x) ∈ S
      rw [← toMK_mul_apply hσ]
      exact Submodule.subset_span ⟨k' * k, rfl⟩
    exact hle hv
end ReciprocityTheory.ChartRestriction.DS.DecInf
