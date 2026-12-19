-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.Fc_Ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:16:47.924438+00:00
-- url     : https://prove2.me/submissions/0f29d272-41a1-46da-8a91-13dd2cbcf25c

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_b7.hex_f5.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Bv_int
import Theorems.hex_9b.hex_d9.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Bv_self
import Theorems.hex_11.hex_d1.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Fc_eq
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (y : GL (Fin n) (v.adicCompletion K)) :
    Fc P D a x hx μ (Ev v y) = inner ℂ (Bv P D a x hx μ v (x v)) (Bv P D a x hx μ v (D.finite.π v y (x v))) := by
  have h : Bv P D a x hx μ v (D.finite.π v y (x v)) =
      cuspRep μ (toOne (Ev v y)) (cuspToL2 μ (Phi0 P D a x hx)) :=
    (Bv_int P D a x hx μ v y (x v)).trans (congrArg (cuspRep μ (toOne (Ev v y))) (Bv_self P D a x hx μ v))
  exact (Fc_eq P D a x hx μ _).trans (congrArg₂ (inner ℂ) (Bv_self P D a x hx μ v).symm h.symm)
end GroundTheory.Automorphic.GJStandardLCuspidal
