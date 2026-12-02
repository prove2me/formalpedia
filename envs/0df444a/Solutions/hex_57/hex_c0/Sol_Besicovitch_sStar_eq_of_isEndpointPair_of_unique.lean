-- Prove2me | solution 1 for Besicovitch.sStar_eq_of_isEndpointPair_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:52.206526+00:00
-- url     : https://prove2.me/submissions/dc729f9b-6db5-4737-946c-ade836e99642

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_e6.hex_e2.Thm_Besicovitch_cStar_eq_of_isEndpointPair_of_unique

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B)
    (h_unique : ∀ ⦃c' B' : ℝ⦄, IsEndpointPair c' B' → c' = c) : sStar = c / 2 := by
  rw [sStar, cStar_eq_of_isEndpointPair_of_unique h h_unique]
end Besicovitch
