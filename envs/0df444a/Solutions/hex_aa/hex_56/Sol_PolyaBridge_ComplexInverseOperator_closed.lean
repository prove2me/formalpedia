-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:10.047135+00:00
-- url     : https://prove2.me/submissions/a66f744a-eafc-47c7-a0c4-1e147ababa5e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_8c.hex_fc.Thm_PolyaBridge_InverseOperator_selfAdjoint
public import Theorems.hex_f3.hex_e4.Thm_PolyaBridge_ComplexInverseOperator_selfAdjoint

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
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : (operator K).IsClosed :=
  (selfAdjoint K hKinj hKsym hKdense).isClosed
end PolyaBridge.ComplexInverseOperator
