-- Prove2me | solution 1 for PretorsionImageClosed.Statement.lowerSecond_le_F
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T06:27:31.078747+00:00
-- url     : https://prove2.me/submissions/c5341dff-6e36-4200-b244-c149472da76c

module
public import Definitions.hex_97.hex_07.Def_PretorsionImageClosed_Pretorsion_Realization
public import Definitions.hex_a2.hex_04.Def_PretorsionImageClosed_Realizations_TheoremA
public import Theorems.hex_69.hex_f7.Thm_PretorsionImageClosed_Statement_middle_le_F
public import Theorems.hex_8f.hex_34.Thm_PretorsionImageClosed_Statement_T_le_upperFirst
public import Theorems.hex_22.hex_84.Thm_PretorsionImageClosed_Statement_IsPretorsionTheory_isSubobjectClosed
public import Theorems.hex_d7.hex_45.Thm_PretorsionImageClosed_Statement_IsPretorsionTheory_prop_iff_prop_trace


set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits ZeroObject
open PretorsionImageClosed.Statement
open Subcategory
variable {C : Type*} [Category C] [Abelian C] [HasLength C]
variable (Z : Subcategory C) (hZ : Z.IsImageClosed)
variable {Z hZ}
variable (hZ : Z.IsImageClosed) (P : PretorsionTheory C) (hP : P.middle = Z.prop)
include hP
namespace PretorsionImageClosed.Statement
theorem _root_.solution : (lowerSecond Z hZ).prop ≤ P.F.prop := by
  intro Y hY
  have hF : P.F.IsSubobjectClosed := P.isPretorsionTheory.isSubobjectClosed
  rw [P.isPretorsionTheory.prop_iff_prop_trace]
  have hle : P.T.trace Y ≤ (upperFirst Z hZ).trace Y :=
    le_trace (upperFirst_isQuotientClosed Z hZ) (T_le_upperFirst hZ P hP _ (P.T.prop_trace Y))
  exact ⟨P.T.prop_trace Y,
    hF (Subobject.ofLE _ _ hle) inferInstance (middle_le_F P hP _ hY)⟩
end PretorsionImageClosed.Statement
