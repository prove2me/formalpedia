-- Prove2me | solution 1 for UnitaryProducts.scalarEntryMap_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:00.288424+00:00
-- url     : https://prove2.me/submissions/1ae17192-b7ae-46e1-8c6a-7c0611eb7a45

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_e0.hex_75.Def_UnitaryProducts_Approximation_TruncationLevels

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Finset Matrix
namespace UnitaryProducts
theorem _root_.solution (f : ℝ → ℝ) (hodd : ∀ x, f (-x) = -f x)
    {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (scalarEntryMap f A).IsHermitian := by
  ext i j
  change star (⟨f (A j i).re, f (A j i).im⟩ : ℂ) = ⟨f (A i j).re, f (A i j).im⟩
  rw [← hA.apply i j]
  exact Complex.ext rfl (hodd _).symm
end UnitaryProducts
