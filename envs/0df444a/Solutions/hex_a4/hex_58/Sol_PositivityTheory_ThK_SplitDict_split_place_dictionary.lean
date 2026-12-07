-- Prove2me | solution 1 for PositivityTheory.ThK.SplitDict.split_place_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:16:51.50254+00:00
-- url     : https://prove2.me/submissions/c4827127-88fc-4810-ab0d-b8963503709c

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_f6.hex_94.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_PfDict
import Theorems.hex_bb.hex_e1.Thm_PositivityTheory_ThK_SplitDict_exists_cond
import Theorems.hex_d4.hex_b5.Thm_PositivityTheory_ThK_SplitDict_chrW_conj
import Theorems.hex_49.hex_ae.Thm_PositivityTheory_ThK_SplitDict_chrW_div
import Theorems.hex_dc.hex_2d.Thm_PositivityTheory_ThK_SplitDict_dictX
import Theorems.hex_5e.hex_21.Thm_PositivityTheory_ThK_SplitDict_model_Bar
import Theorems.hex_9b.hex_3a.Thm_PositivityTheory_ThK_SplitDict_model_alt
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_a0.hex_c4.Thm_GlobalTheory_AdelicU_exists_isSplitBasis
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitDict
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
  {ψ : AddChar (AF F) ℂ}
variable {b : GL (Fin n) (Fv F v)} {c : GL (Fin d) (Fv F v)}
namespace PositivityTheory.ThK.SplitDict
theorem _root_.solution : Dict := by
  intro F E _ _ _ _ _ σ B a a' G X om om' T v τ
  have hB := T.base
  obtain ⟨b, b₀, b', c, δ, hb, hb₀, hc, hδ, hb', hP⟩ : ∃ (b : GL (Fin a) (Fv F v)) (b₀ b' : GL (Fin a') (Fv F v))
      (c : GL (Fin (a + a')) (Fv F v)) (δ : Fv F v), IsSplitBasis τ G.V.L b ∧ IsSplitBasis τ G.V'.L b₀ ∧ IsSplitBasis τ G.W.L c ∧
      (∀ x : Fv F v, (∀ y ∈ v.adicCompletionIntegers F, psiLoc B.ψ v (x * y) = 1) ↔ δ * x ∈ v.adicCompletionIntegers F) ∧
      b'.1 = δ • b₀.1 ∧ ∀ hv : v ∈ B.P, τ = B.τ ⟨v, hv⟩ → b = G.V.bas v ∧ b' = G.V'.bas v ∧ c = G.W.bas v := by
    by_cases H : ∃ hv : v ∈ B.P, τ = B.τ ⟨v, hv⟩
    · obtain ⟨hv, rfl⟩ := H
      exact ⟨_, _, _, _, 1, T.geo.hV.bas ⟨v, hv⟩, T.geo.hV'.bas ⟨v, hv⟩, T.geo.hW.bas ⟨v, hv⟩,
        fun x => by rw [one_mul]; exact hB.psiP v hv x, (one_smul _ _).symm, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · have := T.geo.hV.lat
      have := T.geo.hV'.lat
      have := T.geo.hW.lat
      obtain ⟨b, hb⟩ := exists_isSplitBasis τ G.V.L hB.cm
      obtain ⟨b₀, hb₀⟩ := exists_isSplitBasis τ G.V'.L hB.cm
      obtain ⟨c, hc⟩ := exists_isSplitBasis τ G.W.L hB.cm
      obtain ⟨δ, hδ⟩ := exists_cond hB.std v
      exact ⟨b, b₀, δ • b₀, c, δ, hb, hb₀, hc, hδ, rfl, fun hv e => absurd ⟨hv, e⟩ H⟩
  obtain ⟨ι, l1, v1, g1, h1⟩ := model_alt hB T.geo.hV T.geo.hW (T.geo.hM.vac v) T.weil hb hc (ν := chrW X.ν τ) (β := chrW X.β τ)
    (MonoidHom.ext fun x => by
      rw [chrW_div, chrW_conj hB.cm τ T.chars.resα, chrW_conj hB.cm τ T.chars.resβ, Chars.ν, chrW_div, inv_div_inv])
    (chrW_conj hB.cm τ T.chars.resβ)
  obtain ⟨ι', l2, v2, g2, h2⟩ := model_Bar hB T.geo.hV' T.geo.hW (T.geo.hM'.vac v) T.weil' hb₀ hc hδ hb'
  refine ⟨b, b', c, ι, ι', inB τ b, inB τ b', inB τ c, l1, l2, hP, v1, v2, g1, h1, g2, h2, fun x => ?_⟩
  obtain ⟨-, -, k, -⟩ := dictX F E σ _ _ B _ _ G.M om _ _ hB ⟨_, _, T.geo.hV⟩ ⟨_, _, T.geo.hW⟩ T.weil v τ
  obtain ⟨h, hh, e⟩ := k (c * x * c⁻¹)
  refine ⟨h, hh, ?_⟩
  rw [inB, show GeneralLinearGroup.map (piW τ) h.1 = c * x * c⁻¹ from Units.ext e]
  group
end PositivityTheory.ThK.SplitDict
