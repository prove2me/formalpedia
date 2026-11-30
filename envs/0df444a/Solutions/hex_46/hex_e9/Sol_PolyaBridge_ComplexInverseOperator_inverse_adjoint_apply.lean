-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.inverse_adjoint_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:24.655971+00:00
-- url     : https://prove2.me/submissions/b98b72ea-8b7b-4157-8c77-135687a7cb81

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_22.hex_88.Thm_PolyaBridge_InverseOperator_dense_domain
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_11.hex_4c.Thm_PolyaBridge_ComplexInverseOperator_dense_domain
attribute [local simp] PolyaBridge.ComplexInverseOperator.apply_vector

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
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K)
    (u : (operator K).adjoint.domain) : K ((operator K).adjoint u) = (u : H) := by
  apply ext_inner_right ℂ
  intro f
  calc
    ⟪K ((operator K).adjoint u), f⟫_ℂ = ⟪(operator K).adjoint u, K f⟫_ℂ := hKsym _ _
    _ = ⟪(u : H), f⟫_ℂ := by
      have h := LinearPMap.adjoint_isFormalAdjoint
        (hT := dense_domain K hKdense) u (domainVector K f)
      change ⟪(operator K).adjoint u, K f⟫_ℂ =
        ⟪(u : H), operator K (domainVector K f)⟫_ℂ at h
      rwa [apply_vector K hKinj] at h
end PolyaBridge.ComplexInverseOperator
