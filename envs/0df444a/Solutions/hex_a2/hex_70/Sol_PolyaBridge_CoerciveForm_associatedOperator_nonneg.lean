-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.associatedOperator_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:49.874158+00:00
-- url     : https://prove2.me/submissions/cc6dcdec-5e8f-4649-b676-aee43eb152c9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_17.hex_fc.Thm_PolyaBridge_InverseOperator_nonneg
public import Theorems.hex_38.hex_b5.Thm_PolyaBridge_CoerciveForm_formInverse_positive
public import Theorems.hex_77.hex_cd.Thm_PolyaBridge_CoerciveForm_formInverse_injective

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
    (hBsym : ∀ u v, B u v = B v u) (u : (associatedOperator J B hB).domain) :
    0 ≤ ⟪associatedOperator J B hB u, (u : H)⟫_ℝ :=
  InverseOperator.nonneg (formInverse J B hB) (formInverse_injective J hJdense B hB)
    (formInverse_positive J B hB hBsym) u
end PolyaBridge.CoerciveForm
