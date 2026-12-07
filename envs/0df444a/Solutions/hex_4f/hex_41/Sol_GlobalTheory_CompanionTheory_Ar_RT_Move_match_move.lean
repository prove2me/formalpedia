-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RT.Move.match_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:42.446127+00:00
-- url     : https://prove2.me/submissions/f923a0c1-ca79-452f-b866-bc95a876042a

import Mathlib
import Definitions.hex_4e.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_EdgesRouteSmall
import Definitions.hex_8d.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsSplitPlaceOutsideStatement
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Theorems.hex_c2.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_opF_mem
import Theorems.hex_bb.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_opL_pureA
import Theorems.hex_ac.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_soLoc_sub
import Theorems.hex_bd.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_opL_so
import Theorems.hex_d4.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_RT_Move_polMatch_move
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.CompanionTheory.Ar.RT
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Geo Chars Rep RealMaps FinMaps IsMatched IsTriple IsConst Match PolMatch OneConst Coinv ThetaIntegralsAgree IsRealMaps IsFinMaps RealQuot IsZetaAt At)
open GlobalTheory.WeilM (SB pureA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RT GlobalTheory.CompanionTheory.Ar.RT.Move
attribute [local instance] Classical.propDecidable
local notation "pureT" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace GlobalTheory.CompanionTheory.Ar.RT.Move
theorem _root_.solution (hM' : G.M'.IsGood B.ψ) {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F} (τ : E →ₐ[F] Fv F v) (hne : v ≠ B.v₁)
    (hsph : Rf.p v (G.M.vac v) = Rf.p' v (G.M'.vac v))
    (A : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] ((Fin a' × Fin (a + a') → Fv F v) → ℂ))
    (hA : ∀ φ, A φ ∈ Submodule.span ℂ (G.M'.SoLoc B.ψ τ)) (hp : ∀ φ, Rf.p' v (A φ) = Rf.p' v φ)
    {Φ : (Fin a × Fin (a + a') → AF F) → ℂ} {Ψ : (Fin a' × Fin (a + a') → AF F) → ℂ} (h : Match B G X R Rf Φ Ψ) :
    Match B G X R Rf Φ (opL v A Ψ) ∧ Match (mv B v τ) G X R Rf Φ (opL v A Ψ) := by
  have hSB : ∀ φ, A φ ∈ SB (Fin a' × Fin (a + a') → Fv F v) := fun φ => soLoc_sub G.M' B.ψ τ (hA φ)
  obtain ⟨hΨ, m, m', g, f, s, g', f', s', hc, hc', rfl, rfl, hk⟩ := h
  have hg : ∀ j, opF v A (g' j) ∈ SB _ := fun j => opF_mem v A (fun φ _ => hSB φ) (hc' j).1
  have he : ∀ u : Fin m' → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SInf F (Fin a' × Fin (a + a')),
      opL v A (∑ j, pureA F (u j) (g' j)) = ∑ j, pureA F (u j) (opF v A (g' j)) := fun u => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => opL_pureA v A _ _
  have hso := opL_so G.M' B.ψ hM' B.τ₁ τ hne A hA hΨ
  have hk' := fun k => opL_so G.M' B.ψ hM' B.τ₁ τ hne A hA (hk k).1
  have hpm := fun k => polMatch_move (G := G) (X := X) (R := R) (Rf := Rf) hM' hsph A hSB hp (hk k).2
  refine ⟨⟨hso.1, m, m', g, f, s, fun j => opF v A (g' j), f', s', hc, fun j => ⟨hg j, (hc' j).2⟩, rfl, he f', fun k => ?_⟩,
    ⟨hso.2, m, m', g, f, s, fun j => opF v A (g' j), f', s', hc, fun j => ⟨hg j, (hc' j).2⟩, rfl, he f', fun k => ?_⟩⟩
  · rw [← he]
    exact ⟨(hk' k).1, hpm k⟩
  · rw [← he]
    exact ⟨(hk' k).2, hpm k⟩
end GlobalTheory.CompanionTheory.Ar.RT.Move
