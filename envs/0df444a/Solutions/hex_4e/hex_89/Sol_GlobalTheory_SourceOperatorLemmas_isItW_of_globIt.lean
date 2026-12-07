-- Prove2me | solution 1 for GlobalTheory.SourceOperatorLemmas.isItW_of_globIt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:57.426385+00:00
-- url     : https://prove2.me/submissions/4c5e76d3-c1f8-497b-a969-7f290815821e

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_52.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIntertwinerOfCompactGroupIntertwiner
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_d6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPairStatement
import Definitions.hex_82.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContractionIsometricDiscreteSeriesFockStatement
import Definitions.hex_3e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContraStatement
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlacesStatement
import Definitions.hex_97.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProductStatement
import Definitions.hex_d0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotLocallyFiniteQuadraticMulAddDegreeNonraisingStatement
import Definitions.hex_b6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSourceGlActionEqQuadraticAddNonRaisingStatement
import Definitions.hex_b4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaisingStatement
import Definitions.hex_8a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantOfGeneratorOneParameterGroupStatement
import Definitions.hex_c1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemMaximalCompactOfMapsFockVectorToFockStatement
import Definitions.hex_90.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLeStatement
import Definitions.hex_e0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactActionPreservesPolynomialDegree
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_SourceOperatorLemmas_span_bound
import Theorems.hex_de.hex_58.Thm_GlobalTheory_SourceOperatorLemmas_span_deriv
import Theorems.hex_88.hex_15.Thm_GlobalTheory_SourceOperatorLemmas_hasDerivAt_lieAction_source_operator
import Theorems.hex_ff.hex_fb.Thm_GlobalTheory_SourceOperatorLemmas_lie_tgt
import Theorems.hex_dc.hex_4a.Thm_GlobalTheory_SourceOperatorLemmas_equiv_alt
import Theorems.hex_14.hex_5e.Thm_GlobalTheory_SourceOperatorLemmas_inv_tgt
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_1c.hex_03.Thm_GlobalTheory_T_discreteSeries_pureInnerProducts_tensorProduct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SourceOperatorLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S S' : D.what₂.Tau → SPar} {M : DSModel V S} {M' : DSModel W S'} {θ : InfFam D}
  {ψ : AddChar (AF D.host.F) ℂ} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f : WO V W → ℂ}
  {aS aT : D.what₂.Tau → ℚ} {It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M}
  {I : PolF D W.rank V.rank →ₗ[ℂ] (⨂[ℂ] τ, M'.H τ) →ₗ[ℂ] ⨂[ℂ] τ, M.H τ}
namespace GlobalTheory.SourceOperatorLemmas
theorem _root_.solution : ∀ {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar} {M : DSModel V S} {M' : DSModel W S'}
    {θ : InfFam D}, IsInfFam θ → ∀ {ψ : AddChar (AF D.host.F) ℂ}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f : WO V W → ℂ} {aS aT : D.what₂.Tau → ℚ}
    {It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M}
    {I : PolF D W.rank V.rank →ₗ[ℂ] (⨂[ℂ] τ, M'.H τ) →ₗ[ℂ] ⨂[ℂ] τ, M.H τ},
    GlobIt M M' aS aT It I → (∀ _ : D.what₂.Tau, 0 < V.rank ∧ 0 < W.rank) →
    Function.Injective (ptOf ψ θ M M' f) → (∀ τ, CompactFock ψ θ M M' ω f τ (aS τ) (aT τ)) →
    (∀ τ, LieFock ψ θ M M' ω f τ (aS τ) (aT τ)) → IsItW θ M M' ω (ptOf ψ θ M M' f) It := by
  intro D V W S S' M M' θ hθ ψ ω f aS aT It I h hr hinj hC hL
  have T := GlobalTheory.T.discreteSeries_pureInnerProducts_tensorProduct D V S M
  refine ⟨h.ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ w
    obtain ⟨c, hc⟩ := span_bound M' _ (h.adj φ w)
    refine ⟨c, fun v => ?_⟩
    have e : inclT M' (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ fun τ => (v τ : M'.H τ) :=
      PiTensorProduct.map_tprod _ _
    rw [h.incl, e]
    exact hc _
  · intro τ g hg φ φ' e v
    rw [h.incl, h.incl]
    exact equiv_alt hθ h τ (hr τ).2 hinj (hC τ) (hL τ) g hg φ φ' e _
  · intro τ X hX φ φ' e v w
    have : φ' = srcOp M M' τ (aT τ) X φ := hinj (funext fun z => (e z).unique (hasDerivAt_lieAction_source_operator (hL τ) hX φ z))
    rw [this, h.incl, h.incl]
    exact h.src τ X hX φ _ w
  · intro τ g hg φ φ' v v' e e'
    apply T.inj
    rw [h.incl, h.incl, e']
    exact inv_tgt hθ h τ (hr τ).1 hinj (hC τ) (hL τ) g hg φ φ' e _
  · intro τ X hX φ φ' v v' e e'
    have : φ' = tgtOp M M' τ (aS τ) X φ := hinj (funext fun z => (e z).unique (lie_tgt (hL τ) hX φ z))
    apply T.inj
    rw [map_add, map_zero, h.incl, h.incl, this]
    refine T.sep _ fun w => ?_
    have d := (span_deriv (ellT M') _ _ e' _ (h.adj φ w)).unique (h.tgt τ X hX φ (inclT M' v) w)
    rw [LinearMap.comp_apply] at d
    rw [map_add, d, add_neg_cancel]
end GlobalTheory.SourceOperatorLemmas
