-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.associatedOperator_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:35.699864+00:00
-- url     : https://prove2.me/submissions/4c0a2119-8f67-4d9e-9718-17e803af992a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e9.hex_c1.Thm_PolyaBridge_CoerciveForm_associatedOperator_selfAdjoint

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hBsym : ∀ u v, B u v = B v u) : (associatedOperator J B hB).IsClosed :=
  (associatedOperator_selfAdjoint J hJdense B hB hBsym).isClosed
end PolyaBridge.CoerciveForm
