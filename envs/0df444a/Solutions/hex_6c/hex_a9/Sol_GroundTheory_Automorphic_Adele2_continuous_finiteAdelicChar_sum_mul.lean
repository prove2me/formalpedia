-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.continuous_finiteAdelicChar_sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:30.438156+00:00
-- url     : https://prove2.me/submissions/bb58f79d-2b84-4148-a1d8-d91a48b2f2a9

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_c4.hex_c2.Thm_GroundTheory_Global_continuous_finiteAdelicChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution (y : Fin 2 → 𝔸ᶠ[K]) :
    Continuous fun x : Fin 2 → 𝔸ᶠ[K] ↦ (finiteAdelicChar K (∑ i, x i * y i) : ℂ) :=
  continuous_subtype_val.comp (continuous_finiteAdelicChar.comp
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const))
end GroundTheory.Automorphic.Adele2
