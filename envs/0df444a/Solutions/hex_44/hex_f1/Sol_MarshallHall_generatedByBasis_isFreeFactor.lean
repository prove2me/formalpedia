-- Prove2me | solution 1 for MarshallHall.generatedByBasis_isFreeFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:29.057942+00:00
-- url     : https://prove2.me/submissions/4739c8e4-2e91-4e2c-93b0-fb21b1f88a2d

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Theorems.hex_9b.hex_0c.Thm_MarshallHall_repr_subsetBasisEquiv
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
    (B : FreeGroupBasis X K) (Y : Set X) :
    IsFreeFactor (generatedByBasis B Y) := by
  classical
  refine ⟨{
    complement := FreeGroup (Yᶜ : Set X)
    equiv := basisSubsetFreeFactorEquiv B Y
    inclusion := ?_ }⟩
  intro h
  apply B.repr.injective
  simp [basisSubsetFreeFactorEquiv, B.repr_apply_coe]
  rw [FreeGroup.map.comp]
  convert repr_subsetBasisEquiv B Y h using 1
  congr 1
end MarshallHall
