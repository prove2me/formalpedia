-- Prove2me | solution 1 for PretorsionImageClosed.Statement.PretorsionTheory.IsTorsion.sInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T06:55:11.770698+00:00
-- url     : https://prove2.me/submissions/9a1ed6ac-fc11-4141-bb8e-b63e89d8aac5

module
public import Definitions.hex_07.hex_be.Def_PretorsionImageClosed_Pretorsion_FixedMiddle
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Definitions.hex_f8.hex_a4.Def_PretorsionImageClosed_Pretorsion_TorsionPairs
public import Theorems.hex_8f.hex_57.Thm_PretorsionImageClosed_Statement_PretorsionTheory_isTorsion_iff_middle
public import Theorems.hex_ac.hex_75.Thm_PretorsionImageClosed_Statement_PretorsionTheory_sInf_middle


set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open CategoryTheory Limits Subcategory ZeroObject
variable {C : Type*} [Category C] [Abelian C]
variable [HasLength C]
open PretorsionImageClosed.Statement.PretorsionTheory
namespace PretorsionImageClosed.Statement.PretorsionTheory
namespace IsTorsion
theorem _root_.solution {S : Set (PretorsionTheory C)} (hne : S.Nonempty)
    (h : ∀ P ∈ S, P.IsTorsion) : (sInf S).IsTorsion := by
  obtain ⟨P₀, hP₀⟩ := hne
  rw [isTorsion_iff_middle]
  exact sInf_middle hP₀ fun P hP => (isTorsion_iff_middle P).1 (h P hP)
end IsTorsion
end PretorsionImageClosed.Statement.PretorsionTheory
