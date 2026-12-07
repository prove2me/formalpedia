-- Prove2me | solution 2 for PretorsionImageClosed.Statement.PretorsionTheory.join_T
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:16.397973+00:00
-- url     : https://prove2.me/submissions/3c2c793b-22eb-4b91-8eb7-349a27ac3784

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
theorem solution (S : Set (PretorsionTheory C)) : (join S).T = (meet (PretorsionTheory.op '' S)).F.unop := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
