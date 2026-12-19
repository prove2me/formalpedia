-- Prove2me | solution 1 for CVQKD.Resolution.ballMap_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:11.60646+00:00
-- url     : https://prove2.me/submissions/464c1d70-9aa3-4c2c-ba35-0677c5002b29

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_3a.hex_fe.Thm_CVQKD_Resolution_ballMap_involution

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Set.InjOn (ballMap A) matrixBall := by
  intro Z hZ W hW he
  have h := congrArg (ballMap A) he
  rwa [ballMap_involution A Z hA hZ, ballMap_involution A W hA hW] at h
