-- Prove2me | solution 1 for GlobalTheory.ThKTorusBound.decay_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:29:27.501039+00:00
-- url     : https://prove2.me/submissions/f45f32ac-db74-4a9a-811f-178bcb60fb47

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSchwartzSeminormBound
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
import Definitions.hex_1a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportDenom
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterTrivialOnSmallIdeles
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLevelConductorCompatible
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsDifferBySymplecticMatrix
import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationCompactSetBound
import Theorems.hex_9d.hex_e4.Thm_GlobalTheory_ThKTorusBound_exists_transfer
import Theorems.hex_ab.hex_c9.Thm_GlobalTheory_ThKTorusBound_ht_bdd
import Theorems.hex_15.hex_dc.Thm_GlobalTheory_ThKTorusBound_size_le
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_7a.hex_2a.Thm_Formalism_L2_Indef_Tree_size_le
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_60.hex_58.Thm_GlobalTheory_ArchDecay_om_bound_arch
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_19.hex_31.Thm_GlobalTheory_RatWeilOp_IsOp_maps
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory.ThetaDenom
open GlobalTheory GlobalTheory.ThKTorusBound
open scoped Classical
namespace GlobalTheory.ThKTorusBound
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ (M₁ : Model σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n d), M₁.IsGood B.ψ → IsEv B M M₁ 1 1 ∅ e →
    ∀ Cc : Set (UA σ X.J), IsCompact Cc → ∀ φ ∈ SB (Fin n × Fin d → Af F),
    ∀ (N : ℕ) (f : SInf F (Fin n × Fin d)), ∃ (k : ℕ) (C : ℝ), ∀ (κ : UA σ X.J) (h : UA σ W.J) (z : Fin n × Fin d → AF F), κ ∈ Cc →
      ‖e (om (κ, h) (pureA F f φ)) z‖ * (1 + ∑ j, ∑ w : InfinitePlace F, mixedEmbedding.normAtPlace w (evI F (z j))) ^ N ≤
        C * (ht h : ℝ) ^ k := by
  intro hK F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP M₁ e hM₁ hev Cc hCc φ hφ N f
  obtain ⟨om₁, e₀, c, hP₁, he₀, hint⟩ := exists_transfer hK F E σ B n d X W M χX χW om r s r' s' hP M₁ e hM₁ hev
  have hΦ₀ : pureA F f φ ∈ schA F (Fin n × Fin d) := Submodule.subset_span ⟨f, φ, hφ, rfl⟩
  obtain ⟨C, k, hC⟩ := GlobalTheory.ArchDecay.om_bound_arch F E σ B n d X W M₁ χX χW om₁ r s r' s' hP₁ _ (he₀.maps _ hΦ₀) N
  obtain ⟨H, hH0, hH⟩ := ht_bdd hCc
  obtain ⟨A, hA0, hA⟩ := size_le (F := F) (κ := Fin n × Fin d)
  refine ⟨k, ‖c‖ * A ^ N * (max C 0 * H ^ k), fun κ h z hκ => ?_⟩
  have hS0 : (0 : ℝ) ≤ 1 + ∑ j, ∑ w : InfinitePlace F, mixedEmbedding.normAtPlace w (evI F (z j)) :=
    add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => mixedEmbedding.normAtPlace_nonneg w _)
  have h1 := pow_le_pow_left₀ hS0 (hA z) N
  have h2 : C * ((ht κ : ℝ) * ht h) ^ k ≤ max C 0 * H ^ k * (ht h : ℝ) ^ k := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hH κ hκ) (NNReal.coe_nonneg _)) k) (by positivity) (le_max_right _ _)
  rw [hint _ _ hΦ₀, Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖c‖ * ‖om₁ (κ, h) (e₀ (pureA F f φ)) z‖ *
        (1 + ∑ j, ∑ w : InfinitePlace F, mixedEmbedding.normAtPlace w (evI F (z j))) ^ N
      ≤ ‖c‖ * ‖om₁ (κ, h) (e₀ (pureA F f φ)) z‖ * (A * (1 + ‖fun i => evI F (z i)‖)) ^ N :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖c‖ * A ^ N * (‖om₁ (κ, h) (e₀ (pureA F f φ)) z‖ * (1 + ‖fun i => evI F (z i)‖) ^ N) := by
        rw [mul_pow]; ring
    _ ≤ ‖c‖ * A ^ N * (max C 0 * H ^ k * (ht h : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ((hC κ h z).trans h2) (by positivity)
    _ = _ := by ring
end GlobalTheory.ThKTorusBound
