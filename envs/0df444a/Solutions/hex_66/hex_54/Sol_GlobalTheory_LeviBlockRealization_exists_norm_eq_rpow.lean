-- Prove2me | solution 1 for GlobalTheory.LeviBlockRealization.exists_norm_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:46:25.979861+00:00
-- url     : https://prove2.me/submissions/85a7bd07-68fb-4b7f-ba61-e9094ab1811e

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_11.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalWittBasisStatement
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCentreMemStandardParabolic
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtSlotElementStatement
import Definitions.hex_41.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LanglandsLemmaUnitaryLocalStatement
import Definitions.hex_51.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesStatement
import Definitions.hex_7d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_73.hex_33.Thm_GlobalTheory_T_cusp_form_constant_term_vanishes
import Theorems.hex_43.hex_ed.Thm_GlobalTheory_T_exists_local_witt_basis
import Theorems.hex_1e.hex_3d.Thm_GlobalTheory_T_langlands_lemma_unitary_local
import Theorems.hex_69.hex_2e.Thm_GlobalTheory_T_modulus_character_at_position_element
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
namespace GlobalTheory.LeviBlockRealization
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → GlobalTheory.Published.LanglandsLemmaUnitary →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (t : E →ₐ[F] Fv F v), ∃ B : GL (Fin n) (Fv F v),
    ∀ (K : Subgroup (GAd σ J)), IsMaxCpt σ J K → ∀ (φ : GAd σ J → ℂ), IsAut σ J K φ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (Fv F v)) V), IsSmooth π →
    ∀ (m : ℕ) (T : Fin m → V →ₗ[ℂ] (GAd σ J → ℂ)) (x : Fin m → V), (∀ j, IsIntertw σ J t B π (T j)) →
      φ = ∑ j, T j (x j) → ∀ S s, GlobalTheory.StdPar.IsCuspExp σ J Xf Yf S K φ s → (∀ k ∈ S, ∀ i ≤ k, i ∈ S) →
      ∀ i ∈ S, i.val + 1 ≤ n ∧ ∀ (hi : i.val + 1 ≤ n) (ϖ : (Fv F v)ˣ) (L : List ℂ),
        (∀ w, polyAt (jac (blockIndex hi) π (blockScalar₂ (Fv F v) n i ϖ)) L w = 0) →
        ∃ c ∈ L, ‖c‖ = nabs (Fv F v) ϖ ^ (s i).re := by
  intro F E _ _ _ _ _ σ hcm n J hJ r Xf Yf hW hLL v t
  obtain ⟨B, hB1, hB2⟩ := GlobalTheory.T.exists_local_witt_basis F E σ hcm n J hJ r Xf Yf hW v t
  refine ⟨B, fun K hK φ hφ V _ _ π hπ m T x hT hφx S s hs hS i hiS => ⟨?_, fun hi ϖ L hL => ?_⟩⟩
  · have h1 : (1 : Matrix (Fin r) (Fin r) E).rank ≤ n := by
      rw [← hW.xy]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)
    rw [Matrix.rank_one, Fintype.card_fin] at h1
    omega
  · obtain ⟨x₀, e, hx₀, hcen, habs⟩ := hB2 i hi ϖ
    obtain ⟨φc, hφc, hexp⟩ := hs
    have hrel := GlobalTheory.T.langlands_lemma_unitary_local F E σ hcm n J hJ r Xf Yf hW hLL v t B S hS i hiS hi (hB1 S hS i hiS hi) ϖ x₀ e hx₀ hcen
      K hK φ hφ V π hπ m T x hT hφx φc hφc L hL
    rw [GlobalTheory.T.modulus_character_at_position_element (Fv F v) n i hi ϖ, ← habs] at hrel
    obtain ⟨c, hc, hn⟩ := GlobalTheory.T.cusp_form_constant_term_vanishes F E σ hcm n J hJ r Xf Yf hW K S hS i hiS φc hφc.1 s hexp e (emb σ J v x₀) hcen L hrel
    exact ⟨c, hc, by rw [hn, habs]⟩
end GlobalTheory.LeviBlockRealization
