-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.Bv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:42:52.596674+00:00
-- url     : https://prove2.me/submissions/1bb3b522-11fe-43ab-bd03-747a81f718fc

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_e2.hex_14.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Iv_int
import Theorems.hex_24.hex_dc.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Iv_self
import Theorems.hex_41.hex_e1.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_phi_ne
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
import Theorems.hex_01.hex_00.Thm_GroundTheory_Automorphic_CuspidalSpectrum_injOn_cuspToL2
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
theorem _root_.solution (ha : a ≠ 0) (hx0 : ∀ v, x v ≠ 0) (v : HeightOneSpectrum (𝓞 K)) (u : D.finite.W v)
    (h : Bv P D a x hx μ v u = 0) : u = 0 := by
  have hI : Iv D a x hx v u = 0 := by
    have h' : cuspToL2 μ ((Iv D a x hx v u : P.carrier) : cuspForms K n) = 0 := h
    have h0 : ((Iv D a x hx v u : P.carrier) : cuspForms K n) = 0 :=
      injOn_cuspToL2 μ (P.le_central (Iv D a x hx v u).2 : _) (fun _ _ => rfl)
        (h'.trans (map_zero (cuspToL2 μ)).symm)
    exact Subtype.ext h0
  let Y : Subrepresentation (D.finite.π v) :=
    { toSubmodule := LinearMap.ker (Iv D a x hx v)
      apply_mem_toSubmodule := fun g u hu => by
        show Iv D a x hx v (D.finite.π v g u) = 0
        rw [Iv_int, LinearMap.mem_ker.1 hu, map_zero] }
  rcases (show IsSimpleOrder (Subrepresentation (D.finite.π v)) from D.finite.isIrreducible v).eq_bot_or_eq_top Y
    with h1 | h1
  · have hm : u ∈ Y.toSubmodule := hI
    rw [h1] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  · exfalso
    have hm : x v ∈ Y.toSubmodule := by rw [h1]; trivial
    have h2 : Iv D a x hx v (x v) = 0 := hm
    rw [Iv_self] at h2
    exact phi_ne D a x hx ha hx0 h2
end GroundTheory.Automorphic.GJStandardLCuspidal
