-- Prove2me | solution 1 for CVQKD.Discrete.packRows_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:40.018026+00:00
-- url     : https://prove2.me/submissions/52c3e5c7-5966-45ed-ada0-10151d4ef7dc

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_49.hex_f8.Thm_CVQKD_Discrete_aliceTuple_coherent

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

theorem solution (y x : Outcome n) :
    packRows y (tupleCoherent (WithLp.ofLp x)) = opticalCoherent (recordAmplitude n x y) := by
  apply lp.ext
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := (finiteCopyOccupationPair n).surjective k
  rw [packRows_apply, aliceTuple_coherent, opticalCoherent_apply, opticalCoherent_apply,
    recordAmplitude_eq_pack, opticalCoeff_packFiniteCopyAB]
