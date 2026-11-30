-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellSet_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:36:23.032032+00:00
-- url     : https://prove2.me/submissions/7c1cbc77-ec99-455c-bd46-861aab8e1c04

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
import Theorems.hex_a4.hex_89.Thm_NRR_PowerDiagram_cell_relabel

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (σ : Equiv.Perm (Fin n))
    (t : Fin n → Plane) (u : Fin n → ℝ) (i : Fin n) :
    PowerDiagram.bodyCellSet K (fun j => t (σ.symm j)) (fun j => u (σ.symm j)) i
      = PowerDiagram.bodyCellSet K t u (σ.symm i) := by
  exact congr_arg₂ _ rfl ( PowerDiagram.cell_relabel σ t u i )
end PowerDiagram
end NRR
