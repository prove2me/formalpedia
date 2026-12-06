-- Prove2me | solution 1 for GlobalTheory.TrOpTensor.exists_sum_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:15:15.611368+00:00
-- url     : https://prove2.me/submissions/74b89d19-9ae1-42ff-90b9-e043bf19af65

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwiseStatement
import Definitions.hex_6e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunct
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarEqRestrictedProductMeasureUnitaryFiniteAdeliStatement
import Definitions.hex_23.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteIndicatorSmulArchFunctionStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralContinuousMultilinearMapPiMeasureStatement
import Definitions.hex_e4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIndicatorProjFinSmul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.TrOpTensor
namespace GlobalTheory.TrOpTensor
theorem _root_.solution {X W : Type} [TopologicalSpace X] [T2Space X] [AddCommGroup W] [Module ℂ W]
    (F : X → W) (hF : IsLocallyConstant F) (hc : HasCompactSupport F) :
    ∃ s : Finset W, (∀ r ∈ s, IsOpen (F ⁻¹' {r}) ∧ IsCompact (closure (F ⁻¹' {r}))) ∧
      ∀ x, F x = ∑ r ∈ s, (F ⁻¹' {r}).indicator (fun _ => (1 : ℂ)) x • r := by
  classical
  have hfin : (Set.range F).Finite := by
    haveI : CompactSpace ↥(tsupport F) := isCompact_iff_compactSpace.1 hc
    have h1 : (Set.range (fun x : tsupport F => F x)).Finite :=
      (hF.comp_continuous continuous_subtype_val).range_finite
    refine (h1.union (Set.finite_singleton 0)).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ tsupport F
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)
  refine ⟨hfin.toFinset.filter (· ≠ 0), fun r hr => ?_, fun x => ?_⟩
  · have hr0 : r ≠ 0 := (Finset.mem_filter.1 hr).2
    refine ⟨hF.isOpen_fiber r, hc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => subset_tsupport F ?_) (isClosed_tsupport F))⟩
    rw [Function.mem_support, show F x = r from hx]
    exact hr0
  · by_cases h0 : F x = 0
    · rw [h0]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hx : x ∉ F ⁻¹' {r} := fun hx => (Finset.mem_filter.1 hr).2 ((show F x = r from hx).symm.trans h0)
      rw [Set.indicator_of_notMem hx, zero_smul]
    · rw [Finset.sum_eq_single (F x)]
      · rw [Set.indicator_of_mem (show x ∈ F ⁻¹' {F x} from rfl), one_smul]
      · intro r _ hne
        rw [Set.indicator_of_notMem (s := F ⁻¹' {r}) (fun hx => hne (show F x = r from hx).symm), zero_smul]
      · intro hn
        exact absurd (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨x, rfl⟩, h0⟩) hn
end GlobalTheory.TrOpTensor
