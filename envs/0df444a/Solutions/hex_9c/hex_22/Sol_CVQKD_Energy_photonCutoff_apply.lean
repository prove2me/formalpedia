-- Prove2me | solution 1 for CVQKD.Energy.photonCutoff_apply
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:29.130015+00:00
-- url     : https://prove2.me/submissions/c018a13f-d91a-4fbe-8ba5-cc7dc87c7a3a

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section

/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
omit [Nonempty M] [Fintype M] [DecidableEq M]

theorem solution (K : ℕ) (v : Space M) (d : Occupation M) :
    photonCutoff M K v d = if d.degree ≤ K then v d else 0 := by
  simp only [CVQKD.Purification.photonCutoff, occupationProjection_apply]
