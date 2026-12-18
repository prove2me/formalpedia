-- Prove2me | solution 1 for GlobalTheory.ThKReV.nonZero_reV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:47:05.082123+00:00
-- url     : https://prove2.me/submissions/2a392faa-faab-4b81-b520-cb641ab39eab

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionSystemsConjArchimedeanUnitaryStatement
import Definitions.hex_19.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianCartanInvolutionSystemsConjugateArcStatement
import Definitions.hex_d4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralArchimedeanInvariantStatement
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryEquivStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsRelevantSpace
import Definitions.hex_63.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaRelevant
import Theorems.hex_2d.hex_29.Thm_GlobalTheory_ThKReV_polData_le_schA
import Theorems.hex_b2.hex_3e.Thm_GlobalTheory_ThKReV_polData_transport
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_22.hex_1d.Thm_GlobalTheory_MajTransport_pair_pol
import Theorems.hex_3b.hex_b9.Thm_GlobalTheory_MajTransport_uat_inv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a9.hex_8e.Thm_GlobalTheory_T_cartan_involution_systems_conj_archimedean_unitary
import Theorems.hex_1a.hex_37.Thm_GlobalTheory_T_skewHermitian_cartanInvolutionSystems_conjugate_archimedean
import Theorems.hex_6b.hex_9d.Thm_GlobalTheory_T_theta_integral_archimedean_invariant
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_T_weil_representation_unitary_equiv
import Theorems.hex_55.hex_91.Thm_GlobalTheory_ThK_Check_isPair_of_isTriple
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKReV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKReV
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (V : Spc F E a) (V' : Spc F E a')
    (W : Spc F E (a + a')), IsTriple B G X om om' → IsTriple B (reG G V V' W) X om om' →
    (∃ Φ ∈ PolData B (reG G V V' W).M, (reG G V V' W).M.I om Φ ≠ 0) → ∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0 := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' V V' W hT hT₂ ⟨Φ₂, hΦ₂, hne⟩
  obtain ⟨g, hg, hθg⟩ := GlobalTheory.T.cartan_involution_systems_conj_archimedean_unitary F E σ B a _ _ G.V V hT.base hT.geo.hV hT₂.geo.hV
  obtain ⟨h, hh, hθh⟩ := GlobalTheory.T.skewHermitian_cartanInvolutionSystems_conjugate_archimedean F E σ B (a + a') _ _ G.W W hT.base hT.geo.hW hT₂.geo.hW
  obtain ⟨T, hT1, hT2⟩ := GlobalTheory.T.weil_representation_unitary_equiv hKP F E σ B a (a + a') G.V G.W G.M X.β (X.β / X.α) om _ _ _ _ hT.base hT.geo.hV
    hT.geo.hW hT.geo.hM hT.weil g hg h hh
  have hpol := GlobalTheory.MajTransport.pair_pol (Y := V) (Z := W) hT.base hT.geo.hV hT.geo.hW hT.geo.hM hT.weil hg hh hT1 hT2
    hθg hθh
  have hΦ : om (g⁻¹, h⁻¹) Φ₂ ∈ PolData B G.M :=
    polData_transport hT.geo.hM (om (g⁻¹, h⁻¹)) T hT2 hpol Φ₂ hΦ₂
  have hS : Φ₂ ∈ schA F (Fin a × Fin (a + a')) := polData_le_schA B (reG G V V' W).M hT₂.geo.hM hΦ₂
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  refine ⟨om (g⁻¹, h⁻¹) Φ₂, hΦ, fun h0 => hy ?_⟩
  have e := GlobalTheory.T.theta_integral_archimedean_invariant hKP.base F E σ B a (a + a') G.V G.W G.M _ _ om _ _ _ _
    (GlobalTheory.ThK.Check.isPair_of_isTriple hT).1 g⁻¹ (GlobalTheory.MajTransport.uat_inv hg) h⁻¹ Φ₂ hS ((show UA σ G.W.J from y) * h)
  rw [mul_inv_cancel_right, h0] at e
  exact e.symm
end GlobalTheory.ThKReV
