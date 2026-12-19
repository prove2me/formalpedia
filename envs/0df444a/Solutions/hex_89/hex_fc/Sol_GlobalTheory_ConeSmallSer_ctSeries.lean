-- Prove2me | solution 1 for GlobalTheory.ConeSmallSer.ctSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:20:06.237794+00:00
-- url     : https://prove2.me/submissions/ce0e0a62-1015-4d3e-bb29-9633b7241b50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_6e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarEigenStatement
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarIntegralAltBis
import Definitions.hex_ab.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarUnfoldingStatement
import Definitions.hex_72.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralVanishing
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0d.hex_aa.Thm_GlobalTheory_ConeSmallSer_tsum_eq_three
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1a.hex_d7.Thm_GlobalTheory_T_config_b_stabilizer_haar_eigen
import Theorems.hex_3b.hex_f5.Thm_GlobalTheory_T_config_b_stabilizer_haar_integral_alt
import Theorems.hex_ae.hex_6e.Thm_GlobalTheory_T_config_b_stabilizer_haar_unfolding
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_ThK_CTAdd_isCT_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6e.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_bnd
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ConeSmallSer
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ),
    IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∃ s₁ : ℝ, ∀ T : Set (UA σ G.W.J), GlobalTheory.ConeSmallCT.IsReps T H'.x → ∀ s : ℂ, s₁ < s.re →
      GlobalTheory.ConeSmallCT.LocUnifSum (GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2)) T → ∃ T₂ T₃ T₄ : UA σ G.W.J → ℂ,
        IsCT H' (fun h => ∑' t : T, GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2) (t.1 * h)) (GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2) + T₂ + T₃ + T₄) ∧
        GlobalTheory.ConeSmallCT.HasLawC G₁.W H' X.β (-s + ((a + b + 1 : ℕ) : ℂ) / 2) T₂ ∧
        GlobalTheory.ConeSmallCT.HasLawC G₁.W H' X.α (((b + 2 : ℕ) : ℂ) / 2) T₃ ∧
        GlobalTheory.ConeSmallCT.HasLawC G₁.W H' X.β (((a + 2 : ℕ) : ℂ) / 2) T₄ :=
  by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' hC e' he' K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Φ' hΦ'
  obtain ⟨s₁, h₁⟩ := GlobalTheory.T.config_b_stabilizer_haar_eigen hKP F E σ B a b G G₁ H H' hC e' he' K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Φ' hΦ'
  obtain ⟨s₂, h₂⟩ := GlobalTheory.T.config_b_stabilizer_haar_unfolding hKP F E σ B a b G G₁ H H' hC e' he' K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Φ' hΦ'
  obtain ⟨s₃, h₃⟩ := GlobalTheory.T.config_b_stabilizer_haar_integral_alt hKP F E σ B a b G G₁ H H' hC e' he' K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Φ' hΦ'
  refine ⟨max s₁ (max s₂ s₃), ?_⟩
  intro T hTr s hs hsum
  have hs1 : s₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 : s₂ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have hs3 : s₃ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
  obtain ⟨iL, cL⟩ := h₁ T hTr s hs1 hsum
  obtain ⟨iM, T₃, T₄, cM, l₃, l₄⟩ := h₂ T hTr s hs2 hsum
  obtain ⟨iB, T₂, cB, l₂⟩ := h₃ T hTr s hs3 hsum
  refine ⟨T₂, T₃, T₄, ?_, l₂, l₃, l₄⟩
  set f := GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2) with hf
  have hsplit : (fun h => ∑' t : T, f (t.1 * h)) = GlobalTheory.ConeSmallSer.partSum f (GlobalTheory.ConeSmallSer.lineSet H'.x T) +
      GlobalTheory.ConeSmallSer.partSum f (GlobalTheory.ConeSmallSer.midSet H'.x T) + GlobalTheory.ConeSmallSer.partSum f (GlobalTheory.ConeSmallSer.bigSet H'.x T) := by
    funext h
    obtain ⟨bnd, hb, hbb⟩ := hsum {h} isCompact_singleton
    exact GlobalTheory.ConeSmallSer.tsum_eq_three H'.x T f h (Summable.of_norm_bounded hb fun t => hbb t h rfl)
  have iLM : GlobalTheory.ThK.CTAdd.CTInt H' (GlobalTheory.ConeSmallSer.partSum f (GlobalTheory.ConeSmallSer.lineSet H'.x T) +
      GlobalTheory.ConeSmallSer.partSum f (GlobalTheory.ConeSmallSer.midSet H'.x T)) :=
    (GlobalTheory.ThK.CTAdd.ctIntSub H').add_mem iL iM
  have hall := GlobalTheory.ThK.CTAdd.isCT_add H' iLM iB (GlobalTheory.ThK.CTAdd.isCT_add H' iL iM cL cM) cB
  have heq : f + T₂ + T₃ + T₄ = f + (T₃ + T₄) + T₂ := by abel
  rw [hsplit, heq]
  exact hall
end GlobalTheory.ConeSmallSer
