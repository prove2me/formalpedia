-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.zetaIntegrand_testFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:37:22.450913+00:00
-- url     : https://prove2.me/submissions/0046b243-1057-40e2-ab54-ede99592b51c

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_37.hex_15.Def_GroundTheory_GlobalFields_TateThesis_EulerFactors
import Theorems.hex_f9.hex_8a.Thm_GroundTheory_Global_IdeleGroup_ofFinite_mul_ofInfinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (s : ℂ) (x : IdeleGroup K) :
    χ.testFunction x * (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ s =
      (χ.infiniteSchwartz (homeomorphMixedSpace K (toInfinite K x)) *
          (χ.toIdele (ofInfinite (toInfinite K x)) : ℂ) *
          ((∏ w, ‖((toInfinite K x : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w‖ ^ w.mult :
            ℝ) : ℂ) ^ s) *
        (χ.finiteTestFun (toFinite K x) * (χ.toIdele (ofFinite (toFinite K x)) : ℂ) *
          ((finiteModule (ofFinite (toFinite K x)) : ℝ) : ℂ) ^ s) := by
  have hchi : (χ.toIdele x : ℂ) = (χ.toIdele (ofFinite (toFinite K x)) : ℂ) *
      (χ.toIdele (ofInfinite (toInfinite K x)) : ℂ) := by
    rw [← Circle.coe_mul, ← map_mul, ofFinite_mul_ofInfinite]
  have hmod : ((ideleModule K x : ℝ) : ℂ) ^ s =
      ((∏ w, ‖((toInfinite K x : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w‖ ^ w.mult :
        ℝ) : ℂ) ^ s * ((finiteModule (ofFinite (toFinite K x)) : ℝ) : ℂ) ^ s := by
    rw [ideleModule_apply, ofReal_mul, mul_cpow_ofReal_nonneg (infiniteModule_pos x).le
      (finiteModule_pos x).le]
    rfl
  rw [hchi, hmod]
  change χ.infiniteSchwartz (homeomorphMixedSpace K (x : 𝔸[K]).1) * χ.finiteTestFun (x : 𝔸[K]).2 *
    _ * _ = _
  have e1 : (x : 𝔸[K]).1 = ((toInfinite K x : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) :=
    rfl
  have e2 : (x : 𝔸[K]).2 = ((toFinite K x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    FiniteAdeleRing (𝓞 K) K) := rfl
  rw [e1, e2]
  ring
end GroundTheory.Global.HeckeCharacter
