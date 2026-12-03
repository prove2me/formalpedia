-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.cutStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:34:51.570245+00:00
-- url     : https://prove2.me/submissions/1420c244-a3e4-499f-8407-224d3ec980c1

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Theorems.hex_21.hex_59.Thm_Formalism_IndefR_Cx_mem_range_adjoint_of_ker_stable
import Theorems.hex_1d.hex_32.Thm_Formalism_IndefR_Cx_CxData_jR_opR
import Theorems.hex_51.hex_69.Thm_Formalism_IndefR_Cx_CxData_jL_opL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution : X.CutStable := by
  intro hR hL hkR hkL haR haL
  unfold DefSub.Stable
  refine ⟨fun t i => ?_, fun j t i => ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    show X.jR t (A.opR t i x) ∈ LinearMap.range (LinearMap.adjoint (X.Θ t))
    rw [jR_opR X hR]
    obtain ⟨i', hi'⟩ := haR t i
    exact mem_range_adjoint_of_ker_stable (X.Θ t) (X.opC t i) (X.opC t i') hi'
      (fun u hu => hkR t i' u hu) (y := X.jR t x) hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    show X.jL j t (A.opL j t i x) ∈ LinearMap.range (LinearMap.adjoint (X.θ' j t))
    rw [jL_opL X hL]
    obtain ⟨i', hi'⟩ := haL j t i
    exact mem_range_adjoint_of_ker_stable (X.θ' j t) (X.opLC j t i) (X.opLC j t i') hi'
      (fun u hu => hkL j t i' u hu) (y := X.jL j t x) hx
end Formalism.IndefR.Cx.CxData
