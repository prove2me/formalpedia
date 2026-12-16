-- Prove2me | solution 1 for GlobalTheory.DRFlag.exists_isDRFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:27.939662+00:00
-- url     : https://prove2.me/submissions/740ddd3b-ef56-41bb-a1a9-40ad1cabb930

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntStepZeroStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycleStatement
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAdaptedOfIntStepStatement
import Definitions.hex_f8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedNextStepTypeStatement
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedSubstepClosureStatement
import Definitions.hex_dc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedLinearPullbackStatement
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasPullbackPreservesStepStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedClosureLocalSystemStatement
import Definitions.hex_f8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfFullIntStepStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClosureOfEmbeddingStatement
import Definitions.hex_de.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedEmbeddingStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasModelComparisonStatement
import Definitions.hex_4c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelOfAtlasStatement
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlag
import Theorems.hex_c4.hex_71.Thm_GlobalTheory_DRFlag_stage_all
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_50.hex_64.Thm_GlobalTheory_T_exists_model_of_atlas
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_T_hasDR_of_full_intStep
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tau tau_le spMap_ev ev_res ev_spMap le_preimage_inf le_preimage_map le_preimage_mono le_preimage_comp tanPull initSpan mem_initSpan)
open GlobalTheory GlobalTheory.DRFlag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.DRFlag
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ Z : Mdl Y i₀, (∀ σ, Z.ty σ ⊆ Finset.range (Dw.mult σ + 1)) → ∃ Z', IsDRFlag Z Z' := by
  intro E _ _ _ H Dw Xo p W hp hW Y i₀ Z hZ
  obtain ⟨X, π, ty, A, f, geo, hf, s₁, s₂, s₃, int, fl, mn⟩ := stage_all hp hW Z hZ _ Dw.mult (fun _ => le_rfl) rfl
  obtain ⟨Z', e, hi, hty, m₁, m₂, m₃⟩ := GlobalTheory.T.exists_model_of_atlas E H Dw Xo p W Y i₀ Z.i X π ty A Z.dvd Z.le geo
  have full : ∀ σ, Z'.ty σ = Finset.range (Dw.mult σ + 1) := fun σ => hty ▸ (s₂ σ).antisymm (s₃ σ)
  refine ⟨Z', hi, GlobalTheory.T.hasDR_of_full_intStep E H Dw Xo p W Y i₀ Z' full fun σ => m₃ σ _ (int σ),
    ⟨e.hom ≫ f, ⟨hi ▸ ⟨dvd_rfl, le_rfl, dvd_rfl⟩, hi ▸ le_rfl, hty ▸ s₁⟩, m₂ _ _ _ (atlasOf Z) f hf fl⟩,
    fun Z'' hd hg => ?_⟩
  obtain ⟨h, hh⟩ := mn Z'' hd hg
  obtain ⟨g, hc, -⟩ := hg
  exact ⟨h ≫ e.inv, ⟨hi ▸ hc.1, hi ▸ hc.2.1, fun σ => by rw [full, hd.1]⟩, m₁ Z'' h hh⟩
end GlobalTheory.DRFlag
