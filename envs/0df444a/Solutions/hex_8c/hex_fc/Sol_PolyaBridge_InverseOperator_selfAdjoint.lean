-- Prove2me | solution 1 for PolyaBridge.InverseOperator.selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:02:11.655447+00:00
-- url     : https://prove2.me/submissions/54b33f2c-ccdb-4013-8619-9d10792b04d7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_22.hex_88.Thm_PolyaBridge_InverseOperator_dense_domain
public import Theorems.hex_45.hex_cb.Thm_PolyaBridge_InverseOperator_formalAdjoint
public import Theorems.hex_c1.hex_df.Thm_PolyaBridge_InverseOperator_inverse_adjoint_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : IsSelfAdjoint (operator K) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro f hf
      rw [domain]
      exact ⟨(operator K).adjoint ⟨f, hf⟩,
        inverse_adjoint_apply K hKinj hKsym hKdense ⟨f, hf⟩⟩
    · intro u v huv
      apply hKinj
      calc
        K ((operator K).adjoint u) = (u : H) :=
          inverse_adjoint_apply K hKinj hKsym hKdense u
        _ = (v : H) := huv
        _ = K (operator K v) := (inverse_apply K hKinj v).symm
  · exact LinearPMap.IsFormalAdjoint.le_adjoint (hT := dense_domain K hKdense)
      (formalAdjoint K hKinj hKsym)
end PolyaBridge.InverseOperator
