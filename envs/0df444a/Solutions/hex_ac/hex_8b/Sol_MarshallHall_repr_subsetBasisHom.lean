-- Prove2me | solution 1 for MarshallHall.repr_subsetBasisHom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:18.411917+00:00
-- url     : https://prove2.me/submissions/973dc90a-fcd7-4332-a8cc-eb969564dadb

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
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
    (B : FreeGroupBasis X K) (Y : Set X) (w : FreeGroup Y) :
    B.repr ((subsetBasisHom B Y w : generatedByBasis B Y) : K) =
      FreeGroup.map (fun y : Y => (y : X)) w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [subsetBasisHom]
  · intro y
    simp [subsetBasisHom, B.repr_apply_coe]
  · intro y ih
    simp [subsetBasisHom, B.repr_apply_coe, ih]
  · intro x y ihx ihy
    rw [(subsetBasisHom B Y).map_mul]
    rw [show ((subsetBasisHom B Y x * subsetBasisHom B Y y :
        generatedByBasis B Y) : K) =
        (subsetBasisHom B Y x : K) * (subsetBasisHom B Y y : K) by rfl]
    rw [B.repr.map_mul]
    calc
      _ = (FreeGroup.map (fun y : Y => (y : X)) x) *
          (FreeGroup.map (fun y : Y => (y : X)) y) := congrArg₂ (fun a b => a * b) ihx ihy
      _ = FreeGroup.map (fun y : Y => (y : X)) (x * y) :=
        (FreeGroup.map_mul (fun y : Y => (y : X)) x y).symm
end MarshallHall
