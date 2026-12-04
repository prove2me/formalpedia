-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.coeFn_cuspToL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:15:49.039764+00:00
-- url     : https://prove2.me/submissions/9d1db395-de06-4a4a-a245-af660bdb2bf9

import Mathlib
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.p2mImportedProof (φ : cuspForms K n) :
    ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) =ᵐ[quotientMeasure Γ₁ μ]
      cuspQuot φ.2.1.isLeftInvariant :=
  MemLp.coeFn_toLp (memLp_cuspQuot μ φ.2)
end GroundTheory.Automorphic.CuspidalSpectrum

private abbrev p2mImportedClaim.{p2mUniv0} : Prop := type_of% @p2mImportedProof.{p2mUniv0}
theorem _root_.solution.{p2mUniv0} : p2mImportedClaim.{p2mUniv0} := @p2mImportedProof.{p2mUniv0}
