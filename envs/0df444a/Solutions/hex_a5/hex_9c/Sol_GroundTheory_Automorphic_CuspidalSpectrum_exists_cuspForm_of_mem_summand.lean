-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_cuspForm_of_mem_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:21:31.998683+00:00
-- url     : https://prove2.me/submissions/2bc535fa-7037-4731-991f-af16fa2b13c7

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_a8.hex_85.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cuspForm_of_isZKFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem p2mOriginalCandidate (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (_hirr : ((cuspRepT μ).restrict V hV).IsIrreducible)
    {v : CuspL2 μ} (_hvV : v ∈ V) (hv : IsZKFinite μ v) :
    ∃ φ : cuspForms K n,
      ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) = toLp μ v ∧
      ∀ (s : {r : ℝ // 0 < r}) (g : AdelicGLn.AdelicGL K n),
        (φ : AdelicGLn.AdelicGL K n → ℂ) (centralSection K n s * g) = (φ : AdelicGLn.AdelicGL K n → ℂ) g :=
  exists_cuspForm_of_isZKFinite μ v hv

private abbrev p2mClaim.{p2mu_1} : Prop := type_of% (@p2mOriginalCandidate.{p2mu_1})
theorem _root_.solution.{p2mu_1} : p2mClaim.{p2mu_1} := @p2mOriginalCandidate.{p2mu_1}

end GroundTheory.Automorphic.CuspidalSpectrum
