-- Prove2me | solution 1 for GlobalTheory.TwistPlacesObj.isForm_tw
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:53.974392+00:00
-- url     : https://prove2.me/submissions/2b365fe0-a633-4e8c-b3e7-c0ac485a698c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
import Definitions.hex_8a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerFurther
import Definitions.hex_a5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformScalar
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_81.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GoodLiftPhase
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd
import Theorems.hex_ca.hex_33.Thm_GlobalTheory_QPosCompare_tw_span
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TwistPlacesObj
open GlobalTheory.QPosCompare
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ σ' : K →+* ℂ} (s : Bool) (h : ∀ a, σ' a = cj s (σ a)) {j : X →ₛₗ[σ] E} (hj : IsForm j) :
    IsForm (E := Tw s E) (Tw.semi s h j) := by
  obtain ⟨⟨n, b, h1, h2⟩, h3⟩ := hj
  refine ⟨⟨n, b, (Tw.linInd (E := E) s h1 :), ?_⟩, fun x y => ?_⟩
  · have e : Set.range (Tw.semi s h j) = Tw.mk s '' Set.range j := by rw [← Set.range_comp]; rfl
    rw [e, tw_span, h2]
    rfl
  · obtain ⟨a, ha⟩ := h3 x y
    exact ⟨a, (congrArg (cj s) ha).trans (h a).symm⟩
