-- Prove2me | solution 2 for GlobalTheory.UpTie.mem_domSpan_iff_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:28.748965+00:00
-- url     : https://prove2.me/submissions/086b0a36-7701-4605-bd3f-4d284a164489

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FourierJacobiCoeffLinearBoundedSections
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndicatorMemSSAndDomSpan
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie
namespace GlobalTheory.UpTie
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (A : Set (Frame X.Ψ r → ℂ)) (h0 : 0 ∈ A) (hadd : ∀ P ∈ A, ∀ Q ∈ A, P + Q ∈ A)
    (hsmul : ∀ (a : ℂ), ∀ P ∈ A, a • P ∈ A) (hind : ∀ f ∈ A, X.dom.indicator f ∈ A) (g : Frame X.Ψ r → ℂ) :
    g ∈ domSpan X A ↔ g ∈ A ∧ ∀ x ∉ X.dom, g x = 0 := by
  constructor
  · intro hg
    unfold domSpan at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨f, hf, rfl⟩ := hg
      exact ⟨hind f hf, fun x hx => Set.indicator_of_notMem hx _⟩
    | zero => exact ⟨h0, fun _ _ => rfl⟩
    | add P Q _ _ hP hQ =>
      exact ⟨hadd _ hP.1 _ hQ.1, fun x hx => by rw [Pi.add_apply, hP.2 x hx, hQ.2 x hx, add_zero]⟩
    | smul a P _ hP =>
      exact ⟨hsmul a _ hP.1, fun x hx => by rw [Pi.smul_apply, hP.2 x hx, smul_zero]⟩
  · rintro ⟨hg, hz⟩
    refine Submodule.subset_span ⟨g, hg, ?_⟩
    funext x
    by_cases hx : x ∈ X.dom
    · exact Set.indicator_of_mem hx _
    · exact (Set.indicator_of_notMem hx _).trans (hz x hx).symm
end GlobalTheory.UpTie
