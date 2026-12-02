-- Prove2me | solution 1 for MarshallHall.retractBasisElement_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:31.427158+00:00
-- url     : https://prove2.me/submissions/2933cd70-f9dd-46a1-97ff-750252874987

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Theorems.hex_f8.hex_17.Thm_MarshallHall_retractBasisElement_one
import Theorems.hex_20.hex_2d.Thm_MarshallHall_retractBasisElement_mul

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
namespace MarshallHall
theorem _root_.solution {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (z : K) :
    retractBasisElement B Y z⁻¹ = (retractBasisElement B Y z)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one).2
  rw [← retractBasisElement_mul]
  rw [inv_mul_cancel, retractBasisElement_one]
end MarshallHall
