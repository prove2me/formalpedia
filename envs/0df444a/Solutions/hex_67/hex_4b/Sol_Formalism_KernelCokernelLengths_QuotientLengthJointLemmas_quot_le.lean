-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.QuotientLengthJointLemmas.quot_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:13:01.738481+00:00
-- url     : https://prove2.me/submissions/6525c26a-8bb1-40af-be7f-c13e4b0803c7

import Definitions.hex_fd.hex_3b.Def_Formalism_JumpKernelCokernel_LemmaDJoint
import Definitions.hex_22.hex_78.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LenSplit
import Definitions.hex_0f.hex_2f.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCoker
import Definitions.hex_cf.hex_a2.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LemmaDJoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.QuotientLengthJointLemmas
namespace Formalism.KernelCokernelLengths.QuotientLengthJointLemmas
theorem _root_.solution (O : Type) [CommRing O] (R : Type) [AddCommGroup R] [Module O R]
    (π : Module.End O R) (R' R'' : Submodule O R) (B : Type) [AddCommGroup B] [Module O B]
    (πB : Module.End O B) (j : ↥R'' →ₗ[O] B)
    (hstab : R''.map π ≤ R'') (hker : LinearMap.ker j = R'.comap R''.subtype)
    (hj : ∀ (x : ↥R'') (hx : π x ∈ R''), j ⟨π x, hx⟩ = πB (j x)) :
    Module.length O (↥R'' ⧸ (R' ⊔ R''.map π).comap R''.subtype) ≤
      Module.length O (↥(LinearMap.range j) ⧸
        ((LinearMap.range j).map πB).comap (LinearMap.range j).subtype) := by
  set K := (R' ⊔ R''.map π).comap R''.subtype with hK
  set L := ((LinearMap.range j).map πB).comap (LinearMap.range j).subtype with hL
  have hkerK : LinearMap.ker j ≤ K := by
    rw [hker]; exact Submodule.comap_mono le_sup_left
  let ψ : ↥(LinearMap.range j) →ₗ[O] ↥R'' ⧸ K :=
    (Submodule.factor hkerK).comp (j.quotKerEquivRange.symm : ↥(LinearMap.range j) →ₗ[O] ↥R'' ⧸ LinearMap.ker j)
  have hψ : ∀ y : ↥R'', ψ (j.rangeRestrict y) = K.mkQ y := by
    intro y
    have e : j.quotKerEquivRange.symm (j.rangeRestrict y) = Submodule.Quotient.mk y := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk j y).symm
    show Submodule.factor hkerK (j.quotKerEquivRange.symm (j.rangeRestrict y)) = K.mkQ y
    rw [e]
    exact Submodule.factor_mk hkerK y
  have hLψ : L ≤ LinearMap.ker ψ := by
    intro m hm
    obtain ⟨b, ⟨x, rfl⟩, hbm⟩ := hm
    have hpx : π x ∈ R'' := hstab ⟨x, x.2, rfl⟩
    have hy : j.rangeRestrict ⟨π x, hpx⟩ = m := Subtype.ext ((hj x hpx).trans hbm)
    rw [LinearMap.mem_ker, ← hy, hψ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right ⟨x, x.2, rfl⟩
  have hsurj : Function.Surjective (L.liftQ ψ hLψ) := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K z
    exact ⟨L.mkQ (j.rangeRestrict y), by rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hψ]⟩
  exact Module.length_le_of_surjective _ hsurj
end Formalism.KernelCokernelLengths.QuotientLengthJointLemmas
