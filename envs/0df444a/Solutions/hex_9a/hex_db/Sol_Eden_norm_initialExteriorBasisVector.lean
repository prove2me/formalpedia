-- Prove2me | solution 1 for Eden.norm_initialExteriorBasisVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:33:26.242327+00:00
-- url     : https://prove2.me/submissions/ae7a3d2f-7972-4f47-a811-ab26661323f6

import Definitions.hex_59.hex_1e.Def_Eden_ExteriorLimits
import Definitions.hex_63.hex_92.Def_Eden_SelectedSums
import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Mathlib.Topology.Order.LiminfLimsup
import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
import Theorems.hex_38.hex_5f.Thm_Eden_norm_exterior_map_isometry


set_option autoImplicit true
noncomputable section
open Filter Set
open scoped Topology
open Eden
namespace Eden
theorem _root_.solution (k : ℕ) (p : PhaseSpace) (s : ExteriorIndex k) :
    ‖initialExteriorBasisVector k p s‖ = 1 := by
  rw [initialExteriorBasisVector, norm_exterior_map_isometry]
  exact (exteriorBasis k).orthonormal.norm_eq_one s
end Eden
