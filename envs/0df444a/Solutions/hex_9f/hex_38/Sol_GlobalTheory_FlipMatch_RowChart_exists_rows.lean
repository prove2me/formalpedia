-- Prove2me | solution 1 for GlobalTheory.FlipMatch.RowChart.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:56:02.237523+00:00
-- url     : https://prove2.me/submissions/73873c34-20a6-4814-88ff-8cb25521c758

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_0a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceIsoReadingComponentsCharacters
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChange
import Theorems.hex_68.hex_67.Thm_GlobalTheory_FlipMatch_RowChart_pairing_int
import Theorems.hex_8e.hex_a1.Thm_GlobalTheory_FlipMatch_RowChart_isSplitBasis_conj
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_59.Thm_GlobalTheory_FlipMatch_isEquiv_Fv
import Theorems.hex_22.hex_99.Thm_GlobalTheory_FlipMatch_isLocIso_complEquiv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_24.hex_2f.Thm_GlobalTheory_LFun_SplitTie_complMap_apply_emb
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
open GlobalTheory GlobalTheory.FlipMatch GlobalTheory.FlipMatch.RowChart
open GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (blk blk_mul blk_one blk_transpose blk_map)
variable {D : D7} {n : ℕ} {v : Pl D.host.F} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
namespace GlobalTheory.FlipMatch.RowChart
theorem _root_.solution {J : Matrix (Fin n) (Fin n) D.host.E} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (hJ : IsHermND D.sp.cm.sig Jᵀ) (hL : IsSelfDualAt D.sp.cm.sig Jᵀ (GlobalTheory.TripleSpaceW.conjSub Λ) v)
    {b : GL (Fin n) (Fv D.host.F v)} (hb : IsSplitBasis τ (GlobalTheory.TripleSpaceW.conjSub Λ) b)
    {β : GL (Fin n) (Kw (splitPrime τ))} (hβ : IsFrameAt (splitPrime τ) Λ β) :
    ∃ g ∈ KO (Kw (splitPrime τ)) (Fin n), g.val = -(β.valᵀ * (J.map (algebraMap D.host.E (Kw (splitPrime τ))))ᵀ *
      b.val.map (complEquiv τ (splitPrime_under τ))) := by
  have hβ' := isSplitBasis_conj τ hβ
  have hI := (isLocIso_complEquiv τ).2.2
  set ψ := complEquiv τ (splitPrime_under τ) with hψ
  have h2 : ∀ x, ψ (τ x) = algebraMap D.host.E _ x := complMap_apply_emb τ _
  have hd : (Jᵀ.map τ).det ≠ 0 := by
    have e : (Jᵀ.map τ).det = τ Jᵀ.det := (RingHom.map_det (τ : D.host.E →+* Fv D.host.F v) _).symm
    rw [e]
    exact (map_ne_zero _).2 hJ.2
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : GL (Fin n) (Fv D.host.F v),
      g₀.val = (GeneralLinearGroup.map ψ.symm.toRingHom β).valᵀ * Jᵀ.map τ * b.val :=
    ⟨(invT (GeneralLinearGroup.map ψ.symm.toRingHom β))⁻¹ * GeneralLinearGroup.mkOfDetNeZero _ hd * b, rfl⟩
  obtain ⟨k1, k2⟩ := pairing_int (isCMExt_host D) hJ hL hb hβ' hg₀
  have hint : ∀ x ∈ v.adicCompletionIntegers D.host.F, -ψ x ∈ (ValuativeRel.valuation (Kw (splitPrime τ))).integer :=
    fun x hx => neg_mem ((hI x).2 ((isEquiv_Fv v).le_one_iff_le_one.2 hx))
  refine ⟨-GeneralLinearGroup.map ψ.toRingHom g₀, (mem_KO_iff _).2 ⟨fun i j => hint _ (k1 i j), fun i j => ?_⟩, ?_⟩
  · rw [← neg_inv, ← map_inv]
    exact hint _ (k2 i j)
  · have e : (-GeneralLinearGroup.map ψ.toRingHom g₀).val = -(g₀.val.map ψ.toRingHom) := rfl
    have e1 : ((GeneralLinearGroup.map ψ.symm.toRingHom β).valᵀ).map ψ.toRingHom = β.valᵀ :=
      Matrix.ext fun i j => ψ.apply_symm_apply _
    have e2 : (Jᵀ.map τ).map ψ.toRingHom = (J.map (algebraMap D.host.E (Kw (splitPrime τ))))ᵀ :=
      Matrix.ext fun i j => h2 _
    rw [e, hg₀, Matrix.map_mul, Matrix.map_mul, e1, e2]
    rfl
end GlobalTheory.FlipMatch.RowChart
