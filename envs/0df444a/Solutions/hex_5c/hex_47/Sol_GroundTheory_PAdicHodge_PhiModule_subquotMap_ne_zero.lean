-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.subquotMap_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:48:46.933011+00:00
-- url     : https://prove2.me/submissions/e777babb-1181-4aee-8314-71bd9f16cfdc

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_86.hex_57.Thm_GroundTheory_PAdicHodge_PhiModule_subquotMap_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {P X Z Y : Submodule (Robba K) M} (hXY : X ≤ Y) (hPZ : P ≤ Z)
    (hXZ : ¬ X ≤ Z) : subquotMap hXY hPZ ≠ 0 := by
  intro h0
  apply hXZ
  intro x hx
  have := LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [subquotMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this
end GroundTheory.PAdicHodge.PhiModule
