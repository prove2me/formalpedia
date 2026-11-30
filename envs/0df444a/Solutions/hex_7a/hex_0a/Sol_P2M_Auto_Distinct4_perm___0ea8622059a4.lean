-- Prove2me | solution 1 for P2M_Auto_Distinct4_perm___0ea8622059a4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:58:35.053534+00:00
-- url     : https://prove2.me/submissions/041919da-9dc9-4927-8234-6fb87be8df2e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
namespace Distinct4
theorem _root_.solution {N : ℕ} {i j k l : Fin N} (h : Distinct4 i j k l) :
    Distinct4 j i k l := ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
end Distinct4
end Auto
