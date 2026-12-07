-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_exists_adelic_of_real_comps_83efa8afc09b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:16.439461+00:00
-- url     : https://prove2.me/submissions/f75ef4fd-d31b-4783-bd32-48850b87b976

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_6f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryElementPrescribedBlocks
import Theorems.hex_4c.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_adele_ext_73adc2e46d36
import Theorems.hex_3e.hex_97.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_compHom_adMat_0878ea7690e6
import Theorems.hex_45.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_one_add_of_db5d745c10af
import Theorems.hex_7a.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_one_add_of_zero_e3e6db1945cc
import Theorems.hex_65.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_matrix_ext_parts_abc9a2055a77
import Theorems.hex_49.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_compHom_mul_c560a6f2f191
import Theorems.hex_74.hex_89.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_map_finPart_mul_755023630c26
import Theorems.hex_74.hex_5c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_compHom_adMat_adj_be4abcda1c2b
import Theorems.hex_98.hex_14.Thm_Formalism_IndefR_Mi_realPtEx_holds
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_73.hex_25.Thm_GlobalTheory_UAut_TorusLevi_adele_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
theorem _root_.solution : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ → ∀ (V : HSp D) {m : ℕ}
    (X : Matrix (Fin V.rank) (Fin m) D.host.E) (u : D.what₂.Tau → Matrix (Fin m) (Fin V.rank) ℂ)
    (w : D.what₂.Tau → Matrix (Fin V.rank) (Fin m) ℂ),
    (∀ τ, 1 + X.map (tauE D τ) * u τ + w τ * (X.map (tauE D τ))ᴴ * gramAt D V τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) →
    ∃ g : GA D V, (∀ τ, infMat D.sp.cm.sig V.gram (θ τ) g = 1 + X.map (tauE D τ) * u τ + w τ * (X.map (tauE D τ))ᴴ * gramAt D V τ) ∧
      ∃ (U : Matrix (Fin m) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E))
        (W : Matrix (Fin V.rank) (Fin m) (AF D.host.F ⊗[D.host.F] D.host.E)),
        (∀ i v, (∀ τ, u τ i v = 0) → U i v = 0) ∧ (∀ v i, (∀ τ, w τ v i = 0) → W v i = 0) ∧
        (∀ i j, (∀ τ, (u τ * X.map (tauE D τ)) i j = 0) → (HMul.hMul U (GlobalTheory.SiegelSet.adMat D.host.F X) : Matrix (Fin m) (Fin m) (AF D.host.F ⊗[D.host.F] D.host.E)) i j = 0) ∧
        (matHom V g).1 = 1 + (HMul.hMul (GlobalTheory.SiegelSet.adMat D.host.F X) U : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E)) +
          (HMul.hMul W (GlobalTheory.SiegelSet.adMat D.host.F (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) X * V.gram)) : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E)) := by
  intro D θ hθ V m X u w hU
  obtain ⟨-, h2⟩ := GlobalTheory.SmoothForms.RealPts.glue θ hθ V
  obtain ⟨g, hg, hgτ⟩ := h2 _ hU
  obtain ⟨U, ⟨hUf, hUc⟩, -⟩ := Formalism.IndefR.Mi.realPtEx_holds (D := D) θ m V.rank hθ (fun τ i j => u τ i j)
  obtain ⟨W, ⟨hWf, hWc⟩, -⟩ := Formalism.IndefR.Mi.realPtEx_holds (D := D) θ V.rank m hθ (fun τ i j => w τ i j)
  have hUc' : ∀ τ, U.map (compHom θ τ) = u τ := hUc
  have hWc' : ∀ τ, W.map (compHom θ τ) = w τ := hWc
  have hUf' : U.map (finPart D) = 0 := hUf
  have hWf' : W.map (finPart D) = 0 := hWf
  have hzero : ∀ c : AF D.host.F ⊗[D.host.F] D.host.E, finPart D c = 0 → (∀ τ, compHom θ τ c = 0) → c = 0 :=
    fun c h1 h2 => adele_ext hθ (by rw [h1, map_zero]) fun τ => by rw [h2, map_zero]
  refine ⟨g, hgτ, U, W, fun i v h => ?_, fun v i h => ?_, fun i j h => ?_, ?_⟩
  · refine hzero _ (congrFun (congrFun hUf' i) v) fun τ => ?_
    rw [← h τ, ← hUc' τ]
    rfl
  · refine hzero _ (congrFun (congrFun hWf' v) i) fun τ => ?_
    rw [← h τ, ← hWc' τ]
    rfl
  · refine hzero _ ?_ fun τ => ?_
    · have e := map_finPart_mul U (adMat D.host.F X)
      rw [hUf', Matrix.zero_mul] at e
      exact congrFun (congrFun e i) j
    · have e := map_compHom_mul θ τ U (adMat D.host.F X)
      rw [hUc', compHom_adMat τ θ hθ] at e
      rw [← h τ, ← e]
      rfl
  · have hf : (matHom V g).1.map (finPart D) = 1 := by
      have hg' : finHom V g = 1 := hg
      have e : (finHom V g).1 = (matHom V g).1.map (finPart D) := rfl
      rw [← e, hg', Units.val_one]
    refine matrix_ext_parts hθ _ _ ?_ fun τ => ?_
    · exact hf.trans (map_one_add_of_zero (finPart D) _ _ _ _ hUf' hWf').symm
    · have e := map_one_add_of (compHom θ τ) (adMat D.host.F X) U W
        (adMat D.host.F (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) X * V.gram))
        (compHom_adMat τ θ hθ X) (hUc' τ) (hWc' τ) (compHom_adMat_adj τ θ hθ V X)
      refine (hgτ τ).trans (Eq.trans ?_ e.symm)
      rw [Matrix.mul_assoc (w τ)]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
