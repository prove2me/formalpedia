-- Prove2me | solution 1 for P2M_GlobalTheory_Unf_DoubleSum_absSum__le_7a812f2ff3fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:39:37.410162+00:00
-- url     : https://prove2.me/submissions/82d2edfa-21ea-4efb-894b-cbfa1cc35308

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateDecayRealEntriesStatement
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TsumAdelicMatrixSchwartzMajorantRationalNeTopStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_64.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedFunctionalThetaEstimateStatement
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterAnnihilatorCompactBoxStatement
import Definitions.hex_f2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleSumWeightedBoundStatement
import Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaDoubleAbsoluteSumSobolevBound
import Theorems.hex_44.hex_30.Thm_GlobalTheory_Unf_DoubleSum_rearrange
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_Unf_DoubleSum_enorm_mixS_le
import Theorems.hex_1f.hex_fd.Thm_GlobalTheory_Unf_DoubleSum_mixS_add
import Theorems.hex_80.hex_f9.Thm_GlobalTheory_Unf_DoubleSum_mixS_smul
import Theorems.hex_f0.hex_e7.Thm_GlobalTheory_Unf_DoubleSum_continuous_dualPt
import Theorems.hex_a8.hex_da.Thm_GlobalTheory_Unf_DoubleSum_dualPt_fin
import Theorems.hex_1c.hex_f7.Thm_GlobalTheory_Unf_DoubleSum_enorm_mixT_le
import Theorems.hex_01.hex_28.Thm_GlobalTheory_Unf_DoubleSum_mixT_add
import Theorems.hex_3e.hex_e4.Thm_GlobalTheory_Unf_DoubleSum_mixT_smul
import Theorems.hex_ec.hex_df.Thm_GlobalTheory_Unf_DoubleSum_val_extY
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_Unf_DoubleSum_val_incX
import Theorems.hex_9b.hex_8b.Thm_GlobalTheory_Unf_DoubleSum_ext_zero_incX_finite_part_zero
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_Unf_DoubleSum_trace_nsmul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e6.hex_08.Thm_GlobalTheory_T_bounded_functional_theta_estimate
import Theorems.hex_54.hex_61.Thm_GlobalTheory_T_character_annihilator_compact_box
import Theorems.hex_58.hex_2c.Thm_GlobalTheory_T_double_sum_weighted_bound
import Theorems.hex_80.hex_2b.Thm_GlobalTheory_T_mixedCoordinate_decay_realEntries
import Theorems.hex_0a.hex_67.Thm_GlobalTheory_T_mixedCoordinates_of_thetaFunction_are_thetaFunctions
import Theorems.hex_0f.hex_c7.Thm_GlobalTheory_T_tsum_adelicMatrixSchwartzMajorant_rational_ne_top
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.DoubleSum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Unf.DoubleSum
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ θ : InfFam D, IsInfFam θ → ∀ (S T : HSp D) (ρ σ : ℕ), ∃ k : ℕ, ∀ (S₀ T₀ : HSp D) (d : HypDec S S₀ ρ) (d' : HypDec T T₀ σ) (v : VolM D T.rank ρ) (v' : VolM D σ S₀.rank), ∀ K₀ ∈ nhds (0 : WO S T), ∃ C : ℝ≥0, ∀ n : ℕ, 0 < n → ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f → (∀ u ∈ K₀, u.map (infPart D) = 0 → heisO ψ S T (n • u) f = f) → GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.absSum₂ ψ d d' v.μ v.𝓕 v'.μ v'.𝓕 f ≤ C * (n : ℝ≥0∞) ^ k * supSob ψ θ k f := by
  intro D ψ hψ θ hθ S T ρ σ
  choose N hN using GlobalTheory.T.tsum_adelicMatrixSchwartzMajorant_rational_ne_top D θ hθ
  refine ⟨N T.rank ρ + N (S.rank - 2 * ρ) σ, fun S₀ T₀ d d' v v' K₀ hK₀ => ?_⟩
  have hr : S.rank - 2 * ρ = S₀.rank := by have := d.rank_add; omega
  rw [hr]
  set k := N T.rank ρ + N S₀.rank σ with hk
  have hmv := fun f hf => (GlobalTheory.T.mixedCoordinates_of_thetaFunction_are_thetaFunctions D ψ hψ).1 S S₀ T ρ d v.μ v.𝓕 v.covol f hf
  have c1 : Continuous fun b => d.extY T (dualPt T ρ b) := continuous_dualPt.matrix_mul continuous_const
  have c2 : Continuous fun ξ => d.ext0 T (d'.incX S₀ ξ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  obtain ⟨K, hK, hbox⟩ := GlobalTheory.T.character_annihilator_compact_box D ψ hψ ρ T.rank _
    (c1.continuousAt.preimage_mem_nhds (by rwa [map_zero, map_zero]))
  obtain ⟨K', hK', hbox'⟩ := GlobalTheory.T.character_annihilator_compact_box D ψ hψ σ S₀.rank _
    (c2.continuousAt.preimage_mem_nhds (by rwa [map_zero, map_zero]))
  obtain ⟨C₁, hC₁⟩ := GlobalTheory.T.mixedCoordinate_decay_realEntries D ψ hψ θ hθ S S₀ T ρ d v k
  obtain ⟨C₂, hC₂⟩ := GlobalTheory.T.bounded_functional_theta_estimate D ψ hψ θ hθ S T σ S₀.rank d'.jX d.p0 k
  have hM := ENNReal.mul_ne_top (hN T.rank ρ K hK) (hN S₀.rank σ K' hK')
  refine ⟨(C₁ + C₂) * ENNReal.toNNReal ((∑' x : ratMx D T.rank ρ, ENNReal.ofReal (maj θ K (N T.rank ρ) x)) *
    ∑' y : ratMx D S₀.rank σ, ENNReal.ofReal (maj θ K' (N S₀.rank σ) y)), fun n hn f hf hlev => ?_⟩
  refine (GlobalTheory.T.double_sum_weighted_bound D θ _ _ _ _ K K' (N T.rank ρ) (N S₀.rank σ) n hn ((C₁ + C₂) * supSob ψ θ k f)
    (fun x y => ‖val ψ d d' v v' x y f‖ₑ) (fun x y hne => ⟨hbox _ fun b hb hfin => ?_, hbox' _ fun ξ hξ hfin => ?_⟩)
    (fun x y => ?_) (fun x y => ?_)).trans (le_of_eq ?_)
  · have h := val_extY d d' v v' hψ x y (n • b) hf
    rw [map_nsmul, map_nsmul, hlev (d.extY T (dualPt T ρ b)) hb
      (by rw [HypDec.extY_apply, Matrix.map_mul, dualPt_fin hfin, Matrix.zero_mul]),
      trace_nsmul] at h
    exact (mul_eq_right₀ (enorm_ne_zero.1 hne)).1 h.symm
  · have h := val_incX d d' v v' hψ x y (n • ξ) hf
    rw [map_nsmul, map_nsmul, hlev (d.ext0 T (d'.incX S₀ ξ)) hξ (ext_zero_incX_finite_part_zero d d' hfin),
      trace_nsmul, AddChar.map_neg_eq_inv] at h
    exact inv_eq_one.1 ((mul_eq_right₀ (enorm_ne_zero.1 hne)).1 h.symm)
  · refine (mul_le_mul_left (enorm_mixT_le d' v' hψ _ _ _) _).trans ?_
    rw [ENNReal.iSup_mul]
    exact iSup_le fun w => (hC₁ f hf x w).trans (mul_le_mul_left le_self_add _)
  · refine (hC₂ (val ψ d d' v v' x y) y (fun f g hf hg => ?_) (fun c f _ => ?_) (fun f _ => ?_)
      (fun ξ f hf => val_incX d d' v v' hψ x y ξ hf) f hf).trans (mul_le_mul_left le_add_self _)
    · rw [val, mixS_add d v hψ hf hg, mixT_add d' v' hψ (hmv f hf x) (hmv g hg x)]
      rfl
    · rw [val, mixS_smul, mixT_smul]
      rfl
    · exact (enorm_mixT_le d' v' hψ _ _ _).trans (iSup_le fun w => enorm_mixS_le d v hψ f x w)
  · exact rearrange _ _ _ _ _ hM
end GlobalTheory.Unf.DoubleSum
