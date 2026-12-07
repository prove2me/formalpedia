-- Prove2me | solution 2 for PretorsionImageClosed.Statement.PretorsionTheory.join_F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:38.480034+00:00
-- url     : https://prove2.me/submissions/a2c3c5ef-ee02-4e50-af12-4d9ed2f2e4b1

module
public import Definitions.hex_88.hex_9f.Def_PretorsionImageClosed_Pretorsion_Partners
public import Definitions.hex_e6.hex_f7.Def_PretorsionImageClosed_Pretorsion_Duality
public import Definitions.hex_52.hex_f8.Def_PretorsionImageClosed_Pretorsion_Lattice
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open CategoryTheory Limits Subcategory
variable {C : Type*} [Category C] [Abelian C]
variable [HasLength C]
open PretorsionImageClosed.Statement.PretorsionTheory
theorem solution (S : Set (PretorsionTheory C)) : (join S).F = (meetT (PretorsionTheory.op '' S)).unop := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
