-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.Bv_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:35:14.693312+00:00
-- url     : https://prove2.me/submissions/016c0656-39bf-4580-97ed-978d1cea34c8

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_24.hex_dc.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Iv_self
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
  (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    Bv P D a x hx μ v (x v) = cuspToL2 μ (Phi0 P D a x hx) :=
  congrArg (fun t : P.carrier => cuspToL2 μ (t : cuspForms K n)) (Iv_self D a x hx v)
end GroundTheory.Automorphic.GJStandardLCuspidal
