-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteComponent_conductorPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:36.368203+00:00
-- url     : https://prove2.me/submissions/3b6995d1-0c85-40a3-b81b-3626c505c5b8

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_83.hex_32.Thm_GroundTheory_Global_HeckeCharacter_mem_conductorPrimes
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle



set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
open Classical
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent v (χ.conductorPart b) =
      if v.asIdeal ∣ χ.conductor then finiteComponent v b else 1 := by
  rw [conductorPart, map_prod]
  split_ifs with hv
  · rw [Finset.prod_eq_single v (fun w _ hwv ↦ finiteComponent_finiteUnitsSingle_of_ne
      (Ne.symm hwv) _) (fun h ↦ absurd (χ.mem_conductorPrimes.2 hv) h),
      finiteComponent_finiteUnitsSingle]
  · refine Finset.prod_eq_one fun w hw ↦ finiteComponent_finiteUnitsSingle_of_ne ?_ _
    rintro rfl
    exact hv (χ.mem_conductorPrimes.1 hw)
end GroundTheory.Global.HeckeCharacter
