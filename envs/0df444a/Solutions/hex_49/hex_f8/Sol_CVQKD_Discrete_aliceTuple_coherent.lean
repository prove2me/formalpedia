-- Prove2me | solution 1 for CVQKD.Discrete.aliceTuple_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:14.193708+00:00
-- url     : https://prove2.me/submissions/8c30d68b-72b1-464b-b5a8-92b0e05df0ef

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_92.hex_6e.Thm_CVQKD_Components_opticalCoeff_record_product

noncomputable section

/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}

theorem solution (x : Outcome n) :
    aliceTuple n (tupleCoherent (WithLp.ofLp x)) = opticalCoherent x := by
  apply lp.ext
  funext k
  rw [opticalCoherent_apply, opticalCoeff_record_product]
  change finiteOccupationProduct n (fun i => oneModeCoherent (x i))
    (outcomeOccupationCopies n k) = _
  rw [finiteOccupationProduct_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact opticalCoherent_apply (recordCopy n x i) _
