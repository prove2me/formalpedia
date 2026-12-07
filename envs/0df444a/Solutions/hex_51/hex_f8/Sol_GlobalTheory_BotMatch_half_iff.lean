-- Prove2me | solution 1 for GlobalTheory.BotMatch.half_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:54.342387+00:00
-- url     : https://prove2.me/submissions/1c34720d-9742-436b-bd0d-6bfce9dc7630

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChange
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotCoord
import Theorems.hex_8e.hex_82.Thm_GlobalTheory_BotMatch_piW_conj_atPl_one
import Theorems.hex_5f.hex_20.Thm_GlobalTheory_BotMatch_atPl_mul_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_34.hex_27.Thm_GlobalTheory_FlipMatch_RowChart_at_cA
import Theorems.hex_f6.hex_cc.Thm_GlobalTheory_FlipMatch_RowChart_piW_cA_eq
import Theorems.hex_0d.hex_b2.Thm_GlobalTheory_FlipMatch_at_atPl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
variable {D : D7} {v : Pl D.host.F} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
namespace GlobalTheory.BotMatch
theorem _root_.solution {m n : ℕ} (hsum : atPl (D := D) (splitPrime τ) 1 + cA D (atPl (splitPrime τ) 1) =
      algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV v 1)) (u : Matrix (Fin m) (Fin n) (AE D)) :
    ((At (evFin D.host.F v) u ∧ u.map (piW (τ.comp D.sp.cm.sig)) = 0) ↔ IsHalf (atPl (splitPrime τ) 1) u) ∧
    ((At (evFin D.host.F v) u ∧ u.map (piW τ) = 0) ↔ IsHalf (cA D (atPl (splitPrime τ) 1)) u) := by
  have hat := GlobalTheory.FlipMatch.at_atPl τ 1
  have hat' := GlobalTheory.FlipMatch.RowChart.at_cA hat
  have hone : At (evFin D.host.F v) u → ∀ p q, atPl (splitPrime τ) 1 * u p q + cA D (atPl (splitPrime τ) 1) * u p q = u p q :=
    fun h p q => by
      have h1 := h (1 - GlobalTheory.LatVac.liftV v 1) (by rw [map_sub, map_one, GlobalTheory.LatVac.evFin_liftV, sub_self])
      rw [sub_smul, one_smul, sub_eq_zero] at h1
      rw [← add_mul, hsum, ← Algebra.smul_def]
      exact (congrFun (congrFun h1 p) q).symm
  have hAt : ∀ b : AE D, At (evFin D.host.F v) b → IsHalf b u → At (evFin D.host.F v) u := fun b hb h c hc => by
    ext p q
    rw [Matrix.smul_apply, ← h p q, ← smul_mul_assoc, hb c hc, zero_mul, Matrix.zero_apply]
  refine ⟨⟨fun h p q => ?_, fun h => ⟨hAt _ hat h, Matrix.ext fun p q => ?_⟩⟩,
    ⟨fun h p q => ?_, fun h => ⟨hAt _ hat' h, Matrix.ext fun p q => ?_⟩⟩⟩
  · have h1 := congrArg (cA D) (atPl_mul_eq_zero τ (z := cA D (u p q))
      ((GlobalTheory.FlipMatch.RowChart.piW_cA_eq τ _).trans (congrFun (congrFun h.2 p) q)))
    rw [RingHom.map_mul, GlobalTheory.DualPairCheck.cA_cA, map_zero] at h1
    have h2 := hone h.1 p q
    rwa [h1, add_zero] at h2
  · rw [Matrix.map_apply, ← h p q, RingHom.map_mul, piW_conj_atPl_one, zero_mul, Matrix.zero_apply]
  · have h2 := hone h.1 p q
    rwa [atPl_mul_eq_zero τ (congrFun (congrFun h.2 p) q), zero_add] at h2
  · rw [Matrix.map_apply, ← h p q, RingHom.map_mul, GlobalTheory.FlipMatch.RowChart.piW_cA_eq, piW_conj_atPl_one, zero_mul,
      Matrix.zero_apply]
end GlobalTheory.BotMatch
