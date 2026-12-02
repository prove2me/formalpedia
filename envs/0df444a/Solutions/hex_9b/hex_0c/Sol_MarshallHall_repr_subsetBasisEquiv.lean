-- Prove2me | solution 1 for MarshallHall.repr_subsetBasisEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:54.127448+00:00
-- url     : https://prove2.me/submissions/672be90b-9790-4861-82e1-71b131c24be5

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Theorems.hex_ac.hex_8b.Thm_MarshallHall_repr_subsetBasisHom
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall
namespace MarshallHall
theorem _root_.solution {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (h : generatedByBasis B Y) :
    FreeGroup.map (fun y : Y => (y : X)) (subsetBasisEquiv B Y h) = B.repr (h : K) := by
  have hh : subsetBasisHom B Y (subsetBasisEquiv B Y h) = h := by
    change subsetBasisHom B Y (subsetBasisRetraction B Y h) = h
    have hc := congrArg (fun f : generatedByBasis B Y →* generatedByBasis B Y => f h)
      (subsetBasisHom_comp_retraction B Y)
    simpa [MonoidHom.comp_apply] using hc
  calc
    FreeGroup.map (fun y : Y => (y : X)) (subsetBasisEquiv B Y h) =
        B.repr ((subsetBasisHom B Y (subsetBasisEquiv B Y h) : generatedByBasis B Y) : K) := by
          symm
          exact repr_subsetBasisHom B Y (subsetBasisEquiv B Y h)
    _ = B.repr (h : K) := by rw [hh]
end MarshallHall
