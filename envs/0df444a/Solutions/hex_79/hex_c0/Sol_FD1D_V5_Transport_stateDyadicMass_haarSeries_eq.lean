-- Prove2me | solution 1 for FD1D.V5.Transport.stateDyadicMass_haarSeries_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:38:11.731544+00:00
-- url     : https://prove2.me/submissions/9fc0ed50-cbd7-48b9-846a-6a9aac362259

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_c7.hex_8b.Thm_FD1D_V5_Transport_stateDyadicMass_nodeCoefficient
import Theorems.hex_f7.hex_5d.Thm_FD1D_DyadicMass_haarSeries_eq_haarCombination
import Theorems.hex_3c.hex_c1.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_nodeCoefficient


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stateDyadicMass a x).haarSeries z =
      haarCombination (haarNodeLeft (L := L))
        (haarNodeWidth (L := L))
        (stateHaarCoefficient a x) z := by
  rw [(stateDyadicMass a x).haarSeries_eq_haarCombination hz.1 hz.2]
  apply congrFun
  congr 1
  funext i
  exact stateDyadicMass_nodeCoefficient a x i
end FD1D.V5.Transport
