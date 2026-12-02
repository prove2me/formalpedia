-- Prove2me | solution 1 for SquareMaximality.Boundary.componentwiseHullInputs_of_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:35:26.159005+00:00
-- url     : https://prove2.me/submissions/bb68a99a-7f8a-4e28-820d-d6839b20e9d3

import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {κ : ℝ} (h : CanonicalHullInputs κ) : ComponentwiseHullInputs κ := by
  intro A r s hconn hHull hr hs
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨S, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rcases h (by omega) (by omega) hconn hHull with ⟨d⟩
  exact ⟨d.toHullFactorData⟩
end SquareMaximality.Boundary
