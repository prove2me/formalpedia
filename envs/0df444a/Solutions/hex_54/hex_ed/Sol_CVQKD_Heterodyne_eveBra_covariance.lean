-- Prove2me | solution 1 for CVQKD.Heterodyne.eveBra_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:20.822062+00:00
-- url     : https://prove2.me/submissions/eb9a8a08-97c2-4d07-97b9-1c7791b14a61

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable

noncomputable section

/-! Actual optical ket insertion and retained-Eve bra in completed occupation
coordinates. The maps act on the entire Hilbert tensor representation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
variable {M E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) :
    (eveBra (E := E) (abAction n U x)).comp (eveABAction n U).toLinearIsometry.toContinuousLinearMap =
      eveBra x := by
  ext v : 1
  apply ext_inner_left ℂ
  intro e
  rw [ContinuousLinearMap.comp_apply, eveBra, ContinuousLinearMap.adjoint_inner_right,
    eveKet_apply, eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← eveABAction_product]
  exact (eveABAction (E := E) n U).inner_map_map _ _
