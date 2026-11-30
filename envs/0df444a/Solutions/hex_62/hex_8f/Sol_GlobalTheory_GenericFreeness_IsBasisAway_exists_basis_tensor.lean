-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.IsBasisAway.exists_basis_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:02:51.380433+00:00
-- url     : https://prove2.me/submissions/765d013e-76c4-4642-b72c-dc79113fa23b

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.GenericFreeness
namespace IsBasisAway
theorem _root_.solution {a : R} {s : Set M}
    (h : IsBasisAway a (⊥ : Submodule R M) ⊤ s) (R' : Type*) [CommRing R'] [Algebra R R']
    (ha : IsUnit (algebraMap R R' a)) : Nonempty (Module.Basis s R' (R' ⊗[R] M)) := by
  obtain ⟨b⟩ := h.exists_basis (.powers a) (Submonoid.mem_powers a) (Localization.Away a)
    (TensorProduct.mk R (Localization.Away a) M 1)
  letI : Algebra (Localization.Away a) R' := (IsLocalization.Away.lift a ha).toAlgebra
  haveI : IsScalarTower R (Localization.Away a) R' :=
    .of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq a ha r).symm
  exact ⟨(b.baseChange R').map (AlgebraTensorModule.cancelBaseChange R _ R' R' M)⟩
end IsBasisAway
end GlobalTheory.GenericFreeness
