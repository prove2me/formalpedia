-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.partial_ker_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:05.241213+00:00
-- url     : https://prove2.me/submissions/71cb4377-264b-4faf-b54f-6f40c6cf0c5f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
attribute [local simp] PolyaBridge.ComplexInverseOperator.domainVector_coe

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K) :
    (K.toLinearMap.toPMap ⊤).toFun.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  apply hKinj
  change K (f : H) = 0 at hf
  simpa using hf
end PolyaBridge.ComplexInverseOperator
