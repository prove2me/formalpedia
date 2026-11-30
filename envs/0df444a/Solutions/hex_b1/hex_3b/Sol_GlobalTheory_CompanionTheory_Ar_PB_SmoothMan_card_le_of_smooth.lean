-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.card_le_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:08.039232+00:00
-- url     : https://prove2.me/submissions/04a739ba-4f3e-4835-9f23-552a2de325ce

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_79.hex_e8.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartB
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Definitions.hex_d4.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionTransitionPolynomial
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_6f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionLocalChartPolynomial
import Definitions.hex_db.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRing
import Definitions.hex_4f.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStandardSmoothLocalization
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Theorems.hex_f4.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_finrank_fibre_kaehler
import Theorems.hex_40.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_exists_span_of_fibre
import Theorems.hex_ed.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Reg_aeval_dual
import Theorems.hex_d5.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Reg_card_le_finrank_add
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Reg_exists_unique_lift
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
theorem _root_.solution (σ : Type) [Fintype σ] (Ω : Type) [Field Ω] [CharZero Ω] (u : σ → Ω)
    (V : Submodule ℂ (σ → ℂ)) (w : σ → ℂ)
    (hker : ∀ g : MvPolynomial σ ℚ, aeval u g = 0 → eval w (map (algebraMap ℚ ℂ) g) = 0)
    (hV : ∀ g : MvPolynomial σ ℚ, aeval u g = 0 →
      (fun q => eval w (pderiv q (map (algebraMap ℚ ℂ) g))) ∈ V)
    (hsm : Algebra.Smooth ℚ (Algebra.adjoin ℚ (Set.range u))) (e : ℕ)
    (he : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range u)) = e) :
    Fintype.card σ ≤ Module.finrank ℂ V + e := by
  classical
  have huS : ∀ q, u q ∈ Algebra.adjoin ℚ (Set.range u) := fun q => Algebra.subset_adjoin ⟨q, rfl⟩
  have haw : ∀ g : MvPolynomial σ ℚ, (aeval w g : ℂ) = eval w (map (algebraMap ℚ ℂ) g) := fun g => by
    rw [eval_map, aeval_def]
  have hS1 : Algebra.adjoin ℚ (Set.range u) =
      Algebra.adjoin ℚ (insert (aeval u (1 : MvPolynomial σ ℚ))⁻¹ (Set.range u)) := by
    simp only [map_one, inv_one]
    apply le_antisymm (Algebra.adjoin_mono (Set.subset_insert _ _))
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin hx
  obtain ⟨ψ, hψ, hψu⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Reg.exists_unique_lift σ Ω ℂ u w
    (fun g hg => by rw [haw]; exact hker g hg) 1 (by simp) (by simp) _ hS1 huS
  letI : Algebra (Algebra.adjoin ℚ (Set.range u)) ℂ := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ (Algebra.adjoin ℚ (Set.range u)) ℂ :=
    .of_algebraMap_eq fun r => (ψ.commutes r).symm
  have hfin := finrank_fibre_kaehler (Algebra.adjoin ℚ (Set.range u))
    (IntermediateField.adjoin ℚ (Set.range u)) ℂ e he
  obtain ⟨b, hb⟩ := exists_span_of_fibre (Algebra.adjoin ℚ (Set.range u)) σ
    (fun q => ⟨u q, huS q⟩) e hfin
  refine GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Reg.card_le_finrank_add _ _ e b fun v hv => ?_
  let t : σ → TrivSqZeroExt ℂ ℂ := fun q => TrivSqZeroExt.inl (w q) + TrivSqZeroExt.inr (v q)
  obtain ⟨Φ, hΦ, -⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Reg.exists_unique_lift σ Ω (TrivSqZeroExt ℂ ℂ) u t
    (fun g hg => by
      obtain ⟨h1, h2⟩ := GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Reg.aeval_dual σ w v g
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [h1, hker g hg]; rfl
      · rw [h2]
        have := hv _ (hV g hg)
        exact this)
    1 (by simp) (by simp) _ hS1 huS
  have hfst : (TrivSqZeroExt.fstHom ℚ ℂ ℂ).comp Φ = ψ := hψu _ fun q => by
    simp [hΦ, t]
  have := hb Φ (fun a => DFunLike.congr_fun hfst a)
  have hv' : (fun q => (Φ ⟨u q, huS q⟩).snd) = v := by
    funext q
    simp [hΦ, t]
  rwa [hv'] at this
end GlobalTheory.CompanionTheory.Ar.PB.SmoothMan
