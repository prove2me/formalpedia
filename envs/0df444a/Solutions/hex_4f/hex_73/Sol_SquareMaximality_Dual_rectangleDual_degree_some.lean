-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_degree_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:59.347243+00:00
-- url     : https://prove2.me/submissions/213517ba-72b6-4a04-b9a5-bdbb55e7e394

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_3d.hex_13.Thm_SquareMaximality_Dual_degree_eq_natCard_incidentLabel
import Theorems.hex_33.hex_aa.Thm_SquareMaximality_Dual_rectangleDual_not_isLoop


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
namespace SquareMaximality.Dual
theorem _root_.solution {R S : ℕ}
    (f : BoundedFace (R + 1) (S + 1)) :
    (rectangleDual (R + 1) (S + 1)).degree (some f) = 4 := by
  have hR : 2 ≤ R + 1 := by have := f.1.2; omega
  have hS : 2 ≤ S + 1 := by have := f.2.2; omega
  rw [degree_eq_natCard_incidentLabel _
    (rectangleDual_not_isLoop hR hS) (some f)]
  calc
    Nat.card (IncidentLabel (rectangleDual (R + 1) (S + 1)) (some f)) =
        Nat.card FaceSide :=
      Nat.card_congr (faceSideEquivIncidentLabel f).symm
    _ = 4 := natCard_faceSide
end SquareMaximality.Dual
